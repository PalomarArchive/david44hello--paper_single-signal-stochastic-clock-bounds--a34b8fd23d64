#!/usr/bin/env python3
"""Verified enclosures for stationary clocks using python-flint 0.9.0."""
# version 1.30 · 20261213__10::54 ET · Solve the cyclic system directly to avoid transfer-matrix interval growth.
import argparse
from concurrent.futures import ProcessPoolExecutor
import hashlib
import json
from pathlib import Path
from flint import acb, acb_mat, arb, ctx

BITS = 384
ctx.prec = BITS
PI = arb.pi()
IUNIT = acb(0,1)


def show(value):
    if not value.is_finite() or not value.rad()<arb('1e-65'):
        raise ArithmeticError(str(value))
    return value.str(32)


def positive(value):
    if value>0:
        return value
    if value<0:
        return arb(0)
    raise ArithmeticError('ambiguous interval sign')


def encloses_zero(value):
    if not value.contains(0) or not abs(value)<arb('1e-65'):
        raise ArithmeticError(str(value))


def window(quality):
    # Unit frequency. Each output is divided by the sharp leading 2 V Q.
    rate = arb(1)/quality
    period = 2*PI
    eta = 1-(-period*rate).exp()
    tau = eta*(2-eta)
    pole = -rate+2*IUNIT
    plain = acb(-rate)
    integral = lambda root, time: ((root*time).exp()-1)/root
    triangle = lambda root: (integral(root,period)-period)/root
    delta = 1-2*(triangle(plain).real+triangle(pole).real)/period**2
    endpoint = -2*integral(pole,period).imag/period
    overshoot = (15*PI*delta/(32*arb(2).sqrt()))**(arb(2)/5)
    raw = period*(1-delta-2*eta)-2*eta.sqrt()
    refined = period*(1-delta-tau)+endpoint-arb(2).sqrt()*tau
    factor = rate/(period*eta)
    clipped = positive(raw-period*overshoot-eta)**2*factor
    simple = positive(raw)**2*factor*PI**2/16
    improved = positive(refined)**2*rate*PI**2/(8*period*tau)
    half = half_window(rate,integral,plain,pole)
    assert max(half,clipped,simple,improved)<1
    return dict(quality=quality,clipped=show(clipped),simple=show(simple),
                improved=show(improved),half=show(half))


def half_window(rate, integral, plain, pole):
    minus_eta = 1-(-rate*PI).exp()
    minus_tau = minus_eta*(2-minus_eta)
    zero = integral(plain,PI)
    twice = integral(pole,PI)
    lower = -2*minus_eta/PI**2
    for lag in (arb(0),PI/2):
        phase = ((IUNIT-rate)*lag).exp()
        cos_part = (phase*(zero+twice)).real/PI
        sin_part = (IUNIT*phase*(twice-zero)).real/PI + phase.real*minus_eta/PI
        lower += cos_part**2+sin_part**2
    return PI**3*rate*positive(lower)**2/(32*minus_tau)


def square_spectrum(size,plus,minus,extra=0):
    # Anti-periodicity reduces a binary square wave to a constant on half the ring.
    # Solve the tridiagonal recurrence by its two roots and sum geometric series.
    block = size//2
    shift = acb(extra,1)
    middle = shift+plus+minus
    discriminant = (middle**2-4*plus*minus).sqrt()
    roots = [(middle+sign*discriminant)/(2*plus) for sign in (-1,1)]
    system = acb_mat([[1,1],[1/root for root in roots]])
    rhs = acb_mat([[-2/shift],[-2/shift]])
    weights = system.solve(rhs)
    mean = 1/shift
    for idx,root in enumerate(roots):
        power = root**block
        mean += weights[idx,0]*(1-power)/(1+power)/(1-root)/block
    return 2*mean.real


def pair(size,gamma):
    step = 2*PI/size
    total = gamma/(1-step.cos())
    drift = 1/step.sin()
    assert total>drift
    return (total+drift)/2,(total-drift)/2


def entropy(plus,minus):
    return (plus-minus)*(plus/minus).log()


def sharp(size,quality):
    gamma = arb(1)/quality
    plus,minus = pair(size,gamma)
    cost = entropy(plus,minus)
    power = square_spectrum(size,plus,minus)
    cosine = (quality+gamma/(4+gamma**2))/2
    assert power/2 -4*cost/PI**2 < arb('0.5')
    return dict(size=size,quality=quality,cost=show(cost),binary=show(power),
                cosine=show(cosine),ratio=show(cost/power))


def mixture(quality,cost):
    size = quality**2
    plus,minus = pair(size,arb(1)/quality)
    expense = entropy(plus,minus)
    weight = arb(cost)/expense
    leak = 1/expense**2
    relaxation = 1+leak*weight
    background = (1-weight)*relaxation/(1+relaxation**2)
    power = square_spectrum(size,plus,minus,leak*(1-weight))
    return show(background+weight*power/2-4*arb(cost)/PI**2)


def silent(reciprocal):
    weight = arb(1)/reciprocal
    gamma = arb(1)/12
    leave = gamma/1000
    plus,minus = pair(256,gamma-leave)
    shift = PI/128
    decay = (plus+minus)*(1-shift.cos())+leave
    frequency = (plus-minus)*shift.sin()
    encloses_zero(decay-gamma)
    encloses_zero(frequency-1)
    encloses_zero(weight*leave-(1-weight)*weight*leave/(1-weight))
    cost = weight*entropy(plus,minus)
    return dict(reciprocal=reciprocal,cost=show(cost),ratio=show(cost*gamma/weight),
                power=show(weight*(1/gamma+gamma/(4+gamma**2))/2))


def newton():
    # Independent quadratic root formula for the coupled two-ring model.
    delta = arb(71)/200
    change = arb(131)/1000
    base = arb(107)/20
    losses = []
    principal = None
    for kk in range(1,9):
        angle = PI*kk/8
        lap = 2*(1-angle.cos())
        aa = -lap-change + IUNIT*2*delta*angle.sin()
        bb = -base*lap-change
        disc = ((aa-bb)**2+4*change**2).sqrt()
        fast = (aa+bb-disc)/2
        slow = (aa+bb+disc)/2
        losses.append(-fast.real)
        if kk != 1:
            losses.append(-slow.real)
        else:
            principal = slow
            encloses_zero((slow-aa)*(slow-bb)-change**2)
    gamma,omega = -principal.real,principal.imag
    assert omega>gamma and gamma<2*change and all(gamma<other for other in losses)
    cost = delta*((1+delta)/(1-delta)).log()
    ratio = cost*gamma/omega**2
    assert ratio < arb(497)/500
    return dict(gamma=show(gamma),omega=show(omega),sigma=show(cost),ratio=show(ratio))


def network(proposal):
    # JSON decimal strings denote exact base-10 values, not rounded machine inputs.
    prob = list(map(arb,proposal['p']))
    total = sum(prob)
    prob = [value/total for value in prob]
    signal = list(map(arb,proposal['f']))
    size = len(prob)
    assert len(signal)==size and min(prob)>0 and all(abs(value)<=1 for value in signal)
    flow = [[arb(0) for col in range(size)] for row in range(size)]
    for edge in proposal['edges']+proposal['cycles']:
        nodes = edge[1:]
        assert len(nodes)>=2 and len(nodes)==len(set(nodes)) and arb(edge[0])>0
        for left,right in zip(nodes,nodes[1:]+nodes[:1]):
            flow[left][right] += arb(edge[0])
    reachable = {0}
    for step in range(size):
        reachable |= {col for row in reachable for col in range(size) if flow[row][col]>0}
    assert len(reachable)==size
    return prob,signal,flow


def rescore(proposal):
    prob,signal,flow = network(proposal)
    size = len(prob)
    matrix = acb_mat(size,size)
    sigma = arb(0)
    for row in range(size):
        encloses_zero(sum(flow[row])-sum(line[row] for line in flow))
        matrix[row,row] = IUNIT+sum(flow[row])/prob[row]
        for col in range(size):
            if flow[row][col]>0:
                assert flow[col][row]>0
                matrix[row,col] = -flow[row][col]/prob[row]
                sigma += flow[row][col]*(flow[row][col]/flow[col][row]).log()
    response = matrix.solve(acb_mat([[value] for value in signal]))
    peak = sum(prob[idx]*signal[idx]*response[idx,0].real for idx in range(size))
    check = sum(flow[row][col]*abs(response[row,0]-response[col,0])**2
                for row in range(size) for col in range(size))/2
    encloses_zero(peak-check)
    score = peak-4*sigma/PI**2
    return score,peak,sigma


def finalist(record):
    score,peak,sigma = rescore(record['proposal'])
    error = abs(score-arb(record['score']))
    assert error < arb('1e-8') and abs(sigma-arb(record['cost']))<arb('1e-8')
    return dict(family=record['family'],cost=record['cost'],score=show(score),
                peak=show(peak),sigma=show(sigma),error=show(error))


def diffusion(record):
    size = record['grid']
    quality = record['nominal_quality']
    step = 2*PI/size
    base = 1/(quality*step**2)
    plus,minus = base+1/(2*step),base-1/(2*step)
    power = square_spectrum(size,plus,minus)
    cost = entropy(plus,minus)
    short = 4*size/(PI**2*quality)
    for name,value in [('short',short),('spectrum',power),('sigma',cost)]:
        assert abs(value-arb(record[name])) < arb('2e-9')*(1+value)
    return dict(size=size,quality=quality,short=show(short),power=show(power),sigma=show(cost))


def hexamer(record):
    stages = record['stages']
    size = 14*stages
    bias = arb(record['bias'])
    signal = [arb(level)/3-1 for level in (*range(7),*range(6,-1,-1)) for step in range(stages)]
    total = 1/(bias*(2*PI/size).sin())
    plus,minus = total*(1+bias)/2,total*(1-bias)/2
    cost = entropy(plus,minus)
    shifts = [signal[idx]-signal[idx-1] for idx in range(size)]
    short = total*sum(shift*shift for shift in shifts)/size
    # Dense cyclic solve keeps interval dependency under control on long rings.
    generator = acb_mat(size,size)
    for idx in range(size):
        generator[idx,idx] = IUNIT+total
        generator[idx,(idx+1)%size] = -plus
        generator[idx,(idx-1)%size] = -minus
    response = generator.solve(acb_mat([[value] for value in signal]))
    power = 2*sum(value*response[idx,0].real for idx,value in enumerate(signal))/size
    for name,value in [('short',short),('spectrum',power),('sigma',cost)]:
        assert abs(value-arb(record[name])) < arb('1e-9')*(1+value), (name,record,str(value))
    return dict(stages=stages,bias=record['bias'],power=show(power),sigma=show(cost),short=show(short))


def run_all(source,workers):
    binary = source.read_bytes()
    results = json.loads(binary,parse_float=str)
    assert results['ok'] and len(results['search'])==32
    sizes = [64,128,256,512,2048,8192,65536,262144,1048576]
    qualities = [2,4,8,16,24,64,256,512,1024]
    answer = dict(bits=BITS,sha256=hashlib.sha256(binary).hexdigest(),newton=newton(),
                  rings=[sharp(size,qual) for size,qual in zip(sizes,qualities)],
                  silent=[silent(idx) for idx in (2,100,10000,1000000)],
                  mixture={ss:[mixture(qual,ss) for qual in (16,64,256,1024)] for ss in ('0.01','1','10')},
                  windows=[window(qual) for qual in (2,3,4,5,8,10,12,15,20,25,30,40,50,100,1000,10000,10**6,10**10)])
    with ProcessPoolExecutor(workers) as pool:
        answer['finalists'] = list(pool.map(finalist,results['search']))
        answer['diffusion'] = list(pool.map(diffusion,results['diffusion']))
        answer['hexamer'] = list(pool.map(hexamer,results['hexamer']))
    return answer


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--test',action='store_true')
    parser.add_argument('--workers',type=int,required=True)
    parser.add_argument('--source',type=Path,required=True)
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--proposal',action='store_true')
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('validation requires assertions')
    if args.out.exists():
        if json.loads(args.out.read_text()).get('sha256')==hashlib.sha256(args.source.read_bytes()).hexdigest():
            print('Completed result exists')
            return
        raise FileExistsError(str(args.out))
    if args.proposal:
        scores = rescore(json.loads(args.source.read_text(),parse_float=str))
        results = dict(zip(['score','peak','sigma'],map(show,scores)))
        results['sha256'] = hashlib.sha256(args.source.read_bytes()).hexdigest()
    elif args.test:
        results = run_all(args.source,args.workers)
    else:
        raise ValueError('choose --test or --proposal')
    temp = args.out.with_suffix('.tmp')
    temp.write_text(json.dumps(results,indent=2,allow_nan=False)+'\n')
    temp.replace(args.out)
    print('PASS',args.out)


if __name__=='__main__':
    main()
