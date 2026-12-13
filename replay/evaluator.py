#!/usr/bin/env python3
"""Finite-intercept evaluator for a hidden stationary clock."""
# version 0.10 · Fixed NumPy score with independent energy guard and a four-state working seed.
import numpy as np

def number(value):
    if type(value) not in (float, int) or not -1e6 <= value <= 1e6:
        raise ValueError("bad number")
    return float(value)

def inputs(candidate):
    if type(candidate) is not dict or set(candidate) != {"p","f","edges","cycles"}:
        raise ValueError("bad keys")
    if any(type(values) is not list for values in candidate.values()):
        raise ValueError("list expected")
    size = len(candidate["p"])
    if not 3 <= size <= 64 or len(candidate["f"]) != size:
        raise ValueError("bad size")
    prob = np.array([number(value) for value in candidate["p"]])
    signal = np.array([number(value) for value in candidate["f"]])
    if prob.min() <= 0 or np.max(abs(signal)) > 1:
        raise ValueError("range")
    prob /= prob.sum()
    if prob.min() < 1e-8:
        raise ValueError("tiny weight")
    flow = np.zeros((size,size))
    for key in ("edges","cycles"):
        if len(candidate[key]) > 2048:
            raise ValueError("too many rows")
        for row in candidate[key]:
            if type(row) is not list or not 3 <= len(row) <= size+1:
                raise ValueError("bad row")
            amount, nodes = number(row[0]), row[1:]
            if amount <= 0 or (len(nodes)==2) != (key=="edges"):
                raise ValueError("bad flow")
            if any(type(node) is not int or not 0 <= node < size for node in nodes):
                raise ValueError("bad node")
            if len(set(nodes)) != len(nodes):
                raise ValueError("repeated node")
            flow[nodes, nodes[1:]+nodes[:1]] += amount
    return prob, signal, flow

def evaluate(candidate):
    prob, signal, flow = inputs(candidate)
    adjacent = flow > 0
    if np.any(adjacent != adjacent.T):
        raise ValueError("missing reverse")
    reached = adjacent[0].copy()
    reached[0] = True
    for step in range(len(prob)):
        reached |= np.any(adjacent[reached],axis=0)
    if not reached.all():
        raise ValueError("disconnected")
    matrix = flow/prob[:,None]
    np.fill_diagonal(matrix,-matrix.sum(axis=1))
    if -matrix.diagonal().min() > 1e6 or np.max(abs(prob @ matrix)) > 1e-9:
        raise ValueError("rates")
    fwd, rev = flow[np.triu(adjacent,1)], flow.T[np.triu(adjacent,1)]
    sigma = float((fwd-rev) @ (np.log(fwd)-np.log(rev)))
    if not 0.001 <= sigma <= 1000:
        raise ValueError("entropy window")
    system = 1j*np.eye(len(prob)) - matrix
    if np.linalg.cond(system) > 1e9:
        raise ValueError("conditioning")
    response = np.linalg.solve(system,signal)
    peak = float((prob*signal) @ response.real)
    energy = float(0.5*np.sum(flow * abs(response[:,None]-response[None,:])**2))
    if abs(peak-energy) > 1e-8 or np.max(abs(system @ response-signal)) > 1e-8:
        raise ValueError("accuracy")
    return peak - 4*sigma/np.pi**2, peak, sigma

def score(candidate):
    try:
        return float(evaluate(candidate)[0])
    except (ValueError, TypeError, ArithmeticError, np.linalg.LinAlgError):
        return -1e6

def seed():
    return {"p":[1,1,1,1],"f":[1,1,-1,-1],
            "edges":[[0.11,0,1],[0.11,1,2],[0.11,2,3],[0.11,3,0]],
            "cycles":[[0.03,0,1,2,3]]}

if __name__ == "__main__":
    import json
    import sys
    if sys.argv[1:] == ["--test"]:
        from copy import deepcopy
        base = seed()
        observed, peak, cost = evaluate(base)
        assert abs(cost - 0.12*np.log(14/11)) < 1e-13
        assert abs(peak - 0.5*(1/(1+0.88**2)+1/(1+1.12**2))) < 1e-13
        for key, bad in (("p",[0,1,2,3]),("f",[1,2,3,4]),("edges",[]),("cycles",[])):
            test = deepcopy(base)
            test[key] = bad
            assert score(test) == -1e6
        print(json.dumps({"seed_score":observed, "peak":peak, "sigma":cost}))
    else:
        print(score(json.load(sys.stdin)))
