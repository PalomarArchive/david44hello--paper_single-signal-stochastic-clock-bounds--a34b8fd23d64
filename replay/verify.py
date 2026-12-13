#!/usr/bin/env python3
"""CPU replay. Run the interval option with python-flint 0.9.0."""
# version 1.00 · 20261213__10::58 ET · Full finalist rescore, examples, half-window integrals and negative controls.
import argparse
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import time
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
import clock_search
import controls
import evaluator
from export_tables import export

ROOT = Path(__file__).resolve().parent
REF = ROOT/'reference'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def center(field):
    return float(str(field).lstrip('[').split()[0])


def match(first,second,rtol=2e-9):
    np.testing.assert_allclose(first,second,rtol=rtol,atol=2e-11)


def integrity():
    for row in (ROOT/'SHA256SUMS').read_text().splitlines():
        expected,rel = row.split('  ',1)
        assert digest(ROOT/rel)==expected,rel
    with TemporaryDirectory() as temp:
        export(Path(temp))
        archived = sorted(path.name for path in (ROOT/'tables').glob('*.csv'))
        assert len(archived)==8
        for name in archived:
            assert digest(ROOT/'tables'/name)==digest(Path(temp)/name),name
    print('Checksums and all 8 tables match.')


def check_frontier(original,certified):
    assert original['ok'] and len(original['search'])==len(certified['finalists'])==32
    assert sum(rec['count'] for rec in original['search'])==1048576
    passed = sum(row['valid'] for rec in original['search'] for row in rec['history'])
    assert passed==1048546
    largest = -np.inf
    largest_gap = 0.
    for row,cert in zip(original['search'],certified['finalists']):
        actual = evaluator.evaluate(row['proposal'])
        assert row['family']==cert['family'] and row['cost']==float(cert['cost'])
        for key,obs in zip(['score','peak','sigma'],actual):
            match(obs,center(cert[key]))
        gap = abs(actual[0]-row['score'])
        assert gap < 1e-9
        largest_gap = max(largest_gap,gap)
        largest = max(largest,actual[0])
        assert actual[0]<0.5
    match(evaluator.score(evaluator.seed()),0.4918451787070695)
    print(f'32 finalists. Largest intercept {largest:.12f}. Largest binary64 rescore difference {largest_gap:.2g}.')


def check_models(original,certified):
    for label,series,count in [('diffusion',clock_search.diffusion(False),36),
                               ('hexamer',clock_search.hexamer(False),15)]:
        calculated = list(series)
        assert len(calculated)==len(original[label])==len(certified[label])==count
        for estimate,reference,interval in zip(calculated,original[label],certified[label]):
            for key,value in estimate.items():
                match(value,reference[key])
            for key,field in [('sigma','sigma'),('short','short'),('spectrum','power')]:
                match(estimate[key],center(interval[field]))
        print(label,count,'checks passed.')


def check_clocks(certified):
    for data in certified['rings']:
        obs = controls.square_and_cosine(data['size'],data['quality'])
        for key,name in [('sigma','cost'),('square','binary'),('cosine','cosine')]:
            match(obs[key],center(data[name]))
    for data in certified['silent']:
        obs = controls.dormant_test(1/data['reciprocal'])
        match(obs['normalized'],center(data['ratio']))
    newton = controls.newton_32()
    for key in ('gamma','omega','ratio'):
        match(newton[key],center(certified['newton'][key]))
    print('Ring, intermittent and 32-state examples match.')


def half_check(quality):
    half = np.pi
    corr = lambda lag: np.exp(-lag/quality)*np.cos(lag)
    eta = 1+corr(half)
    tau = eta*(2-eta)
    lower = -2*eta/half**2
    for lag in [0.,half/2]:
        raw = lambda phase: (2/half)*quad(lambda time:phase(time)*corr(time+lag),0,half)[0]
        first = raw(np.cos)
        second = -raw(np.sin)+(corr(half+lag)+corr(lag))/half
        lower += first**2+second**2
    return np.pi**2*half/(32*quality*tau)*max(0.,lower)**2


def check_windows(certified):
    for record in certified['windows']:
        quality = record['quality']
        if quality<=10000:
            match(half_check(quality),center(record['half']))
        for key in ('clipped','simple','improved','half'):
            assert 0 <= center(record[key]) < 1
    print('Moderate-quality two-lag projections match independent quadrature.')


def field_constant():
    angle = brentq(lambda angle:np.tan(angle)-2/(np.pi+2*angle),0.,1.)
    maximum = 2*np.cos(angle)*(1+2*angle/np.pi)
    assert maximum <= 1+np.sqrt(1+8/np.pi**2)<2.346
    print(f'Field majorant maximum {maximum:.12f} at {angle:.12f} radians.')


def trap_errors():
    eq = controls.measure(np.array([[-.5,.5],[.5,-.5]]),np.array([.5,.5]),np.array([1.,-1.]),1)
    match(eq,[0.,1.,.5])
    assert 2*eq[1]/2 > 0.5
    for key,bad in [('p',[0,1,2,3]),('f',[1,2,3,4]),('edges',[]),('cycles',[])]:
        proposal = evaluator.seed()
        proposal[key] = bad
        assert evaluator.score(proposal)==-1e6
    print('Reversible two-state control, factor-of-two trap and malformed networks checked.')


def compare_intervals(past,fresh):
    from flint import arb
    if isinstance(past,dict):
        assert past.keys()==fresh.keys()
        for key in past:
            compare_intervals(past[key],fresh[key])
    elif isinstance(past,list):
        assert len(past)==len(fresh)
        for left,right in zip(past,fresh):
            compare_intervals(left,right)
    elif isinstance(past,str) and past.startswith('['):
        assert arb(past).overlaps(arb(fresh)),(past,fresh)
    else:
        assert past==fresh


def check_intervals(certified,workers):
    import certify
    from flint import arb
    fresh = certify.run_all(REF/'results.json',workers)
    compare_intervals(certified,fresh)
    assert all(arb(row['score'])<arb('0.5') for row in fresh['finalists'])
    lower,upper = arb(0),arb(1)
    for iteration in range(152):
        trial = (lower+upper)/2
        test = trial.tan()-2/(arb.pi()+2*trial)
        if test<0:
            lower = trial
        else:
            assert test>0
            upper = trial
    root = (upper+lower)/2 + arb(0,(upper-lower)/2)
    bound = 2*root.cos()*(1+2*root/arb.pi())
    assert bound < arb('2.346')
    print('All rigorous enclosures reproduced. Field maximum',bound.str(25))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--arb',action='store_true')
    parser.add_argument('--workers',type=int,default=2)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('Do not disable Python assertions.')
    started = time.monotonic()
    integrity()
    results = json.loads((REF/'results.json').read_text())
    certified = json.loads((REF/'certificates.json').read_text())
    assert digest(REF/'results.json')==certified['sha256']
    trap_errors()
    check_frontier(results,certified)
    check_models(results,certified)
    check_clocks(certified)
    check_windows(certified)
    field_constant()
    if args.arb:
        check_intervals(certified,args.workers)
    print('ALL PASS',round(time.monotonic()-started,3),'seconds')


if __name__=='__main__':
    main()
