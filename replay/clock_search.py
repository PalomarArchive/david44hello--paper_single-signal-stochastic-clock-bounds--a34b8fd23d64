#!/usr/bin/env python3
"""Numerical checks for the stationary clock bounds, 20261213__10::49 ET."""
# version 1.00 · Fixed entropy search over four stationary flow families, two ring controls and model checks.
import argparse
import json
import os
from pathlib import Path
import time
import traceback
import numpy as np

SEED = 1400512
FAMILIES = ('ring8','chord10','ladder12','counter16')
COSTS = (0.0015,0.01,0.1,1.,3.,10.,30.,100.)
DIMS = (8,10,12,16)
COST_FACTOR = 4 / np.pi**2


def structure(family):
    size = DIMS[FAMILIES.index(family)]
    width = size if size <= 10 else size//2
    cycles = [list(range(width))]
    if size==10:
        cycles.extend([[start,(start+1)%10,(start+4)%10] for start in (0,3,6)])
    if size>10:
        orientation = 1 if size==12 else -1
        cycles.append(list(range(width,size))[::orientation])
    symmetric = {tuple(sorted(pair)) for cycle in cycles
                 for pair in zip(cycle,cycle[1:]+cycle[:1])}
    if size>10:
        symmetric.update((idx,idx+width) for idx in range(width))
    paths = [list(edge) for edge in sorted(symmetric)] + cycles
    basis = np.zeros((len(paths),size,size))
    for index,nodes in enumerate(paths):
        basis[index,nodes,nodes[1:]+nodes[:1]] = 1.
    return size,paths,basis


def decode(params, basis, cost):
    size = basis.shape[1]
    prob = np.exp(params[:,:size])
    prob /= prob.sum(axis=1,keepdims=True)
    amounts = np.exp(params[:,size:])
    flow = (amounts @ basis.reshape(len(basis),-1)).reshape(-1,size,size)
    rows,cols = np.triu_indices(size,1)
    left,right = flow[:,rows,cols],flow[:,cols,rows]
    active = left[0]>0
    left,right = left[:,active],right[:,active]
    sigma = ((left-right)*(np.log(left)-np.log(right))).sum(axis=1)
    factor = cost/sigma
    amounts *= factor[:,None]
    flow *= factor[:,None,None]
    generator = flow/prob[:,:,None]
    np.einsum('bii->bi',generator)[:] = -generator.sum(axis=2)
    return prob, amounts, flow, generator


def inverters(systems, gpu):
    if not gpu:
        return np.linalg.inv(systems)
    import torch
    tensor = torch.as_tensor(systems,dtype=torch.complex128,device='cuda')
    result, info = torch.linalg.inv_ex(tensor)
    if torch.any(info!=0).item():
        raise ArithmeticError('GPU inverse failed')
    return result.cpu().numpy()


def optimize_signal(inverse,prob,signal):
    kernel = inverse.real * prob[:,:,None]
    kernel = 0.5*(kernel+kernel.transpose(0,2,1))
    for step in range(5):
        image = np.einsum('bij,bj->bi',kernel,signal)
        signal = np.where(image>=0,1.,-1.)
    return signal


def assess(inputs, signal, cost, gpu):
    prob, amounts, flow, generator = inputs
    size = prob.shape[1]
    systems = 1j*np.eye(size)-generator
    inverse = inverters(systems,gpu)
    signal = optimize_signal(inverse,prob,signal)
    response = np.einsum('bij,bj->bi',inverse,signal)
    residual = abs(np.einsum('bij,bj->bi',systems,response)-signal).max(axis=1)
    peak = (prob*signal*response.real).sum(axis=1)
    energy = 0.5*(flow*abs(response[:,:,None]-response[:,None,:])**2).sum(axis=(1,2))
    norm = lambda arr: abs(arr).sum(axis=2).max(axis=1)
    cond = norm(systems)*norm(inverse)
    stationary = abs(np.einsum('bi,bij->bj',prob,generator)).max(axis=1)
    valid = (cond < 1e7) & (residual<1e-9) & (abs(peak-energy)<1e-9)
    valid &= (stationary<1e-10) & (norm(generator)<1.9e6) & (amounts.max(axis=1)<1e6)
    valid &= (prob.min(axis=1)>1e-8)
    score = np.where(valid,peak-COST_FACTOR*cost,-np.inf)
    return signal,score,cond,residual,valid


def pack(inputs, signal, index, paths):
    prob,amounts,_,_ = inputs
    rows = [[float(value)]+nodes for value,nodes in zip(amounts[index],paths)]
    return dict(p=prob[index].tolist(), f=signal[index].tolist(),
                edges=[row for row in rows if len(row)==3],
                cycles=[row for row in rows if len(row)>3])


def optimize(family, cost, count, seed, gpu):
    size,paths,basis = structure(family)
    rng = np.random.default_rng(seed)
    params = rng.uniform(-2,2,(count,size+len(paths)))
    signal = rng.choice([-1.,1.],size=(count,size))
    signal[:count//4] = np.sign(np.cos(2*np.pi*(np.arange(size)+0.25)/size))
    history, winner = [], None
    for scale in (1.,0.6,0.25,0.08):
        inputs = decode(params,basis,cost)
        signal,score,cond,res,valid = assess(inputs,signal,cost,gpu)
        ranking = np.argsort(-score,kind='stable')
        index = int(ranking[0])
        if not valid[index]:
            raise ArithmeticError('empty feasible pool')
        history.append(dict(valid=int(valid.sum()),best=float(score[index]),
                            residual=float(res[valid].max()),cond=float(cond[valid].max())))
        if winner is None or winner['score']<score[index]:
            winner = dict(score=float(score[index]),proposal=pack(inputs,signal,index,paths),
                          cond=float(cond[index]),generation=len(history),row=index)
        elite = ranking[:max(1,min(count//16,int(valid.sum())))]
        chosen = rng.choice(elite,count)
        params = np.clip(params[chosen]+rng.normal(0,scale,params.shape),-4.5,4.5)
        signal = signal[chosen]*np.where(rng.random(signal.shape)<scale*0.08,-1,1)
    return dict(family=family,cost=cost,seed=seed,count=4*count,history=history,**winner)


def power_grid(signal,plus,minus,gpu):
    size = len(signal)
    if gpu:
        import torch
        grid = torch.as_tensor(signal,dtype=torch.float64,device='cuda')
        power = (torch.fft.fft(grid,norm='forward').abs()**2).cpu().numpy()
    else:
        power = abs(np.fft.fft(signal)/size)**2
    power[0] = 0.
    phase = 2*np.pi*np.fft.fftfreq(size)
    decay = 2*(plus+minus)*np.sin(phase/2)**2
    shift = (plus-minus)*np.sin(phase)
    spectrum = 2*np.sum(power*decay/(decay**2+(1-shift)**2))
    entropy = (plus-minus)*np.log(plus/minus)
    return dict(spectrum=float(spectrum),sigma=float(entropy),variance=float(power.sum()),
                short=float(2*(power @ decay)),quality=float(shift[1]/decay[1]))


def diffusion(gpu):
    # Centered periodic finite-volume discretization of unit drift and diffusion 1/Q.
    for quality in (2,5,10,25,50,100):
        for size in (512,2048,8192,32768,131072,524288):
            step = 2*np.pi/size
            diffusion_rate = 1/(quality*step**2)
            drift_rate = 0.5/step
            assert diffusion_rate > drift_rate
            signal = np.sign(np.cos((np.arange(size)+0.5)*step))
            result = power_grid(signal,diffusion_rate+drift_rate,diffusion_rate-drift_rate,gpu)
            np.testing.assert_allclose(result['short'],4*size/(np.pi**2*quality),rtol=1e-10)
            yield dict(grid=size,nominal_quality=quality,**result)


def hexamer(gpu):
    # Dimensionless two-branch toy ring with a six-unit occupancy readout.
    for phases in (1,2,4,8,16):
        signal = np.repeat(np.r_[0:7,6:-1:-1],phases)/3.-1
        angle = 2*np.pi/len(signal)
        for bias in (0.2,0.6,0.95):
            total = 1/(bias*np.sin(angle))
            result = power_grid(signal,total*(1+bias)/2,total*(1-bias)/2,gpu)
            yield dict(stages=phases,bias=bias,**result)


def save(folder,report):
    partial = folder/'results.tmp'
    partial.write_text(json.dumps(report,allow_nan=False)+'\n')
    partial.replace(folder/'results.json')


def batch(folder,gpu,full):
    report = dict(ok=False,gpu=gpu,seed=SEED,numpy=np.__version__,search=[],start=time.time())
    try:
        if gpu:
            import torch
            report.update(device=torch.cuda.get_device_name(),torch=str(torch.__version__))
        report['diffusion'] = list(diffusion(gpu))
        report['hexamer'] = list(hexamer(gpu))
        save(folder,report)
        for family in FAMILIES:
            for cost in COSTS:
                seed = SEED+len(report['search'])
                result = optimize(family,cost,8192 if full else 64,seed,gpu)
                report['search'].append(result)
                print(family,cost,result['score'],flush=True)
            save(folder,report)
        report['ok'] = True
    except Exception:
        report['exception'] = traceback.format_exc()
        print(report['exception'],flush=True)
    report['duration'] = time.time()-report['start']
    save(folder,report)
    print('BATCH',report['ok'],report['duration'],flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--test',action='store_true')
    parser.add_argument('--full-cpu',action='store_true')
    parser.add_argument('--folder',type=Path)
    args = parser.parse_args()
    gpu = not (args.test or args.full_cpu)
    folder = Path(os.environ['COLAB_OUTPUT_DIR']) if gpu else args.folder
    if (folder/'results.json').exists() and json.loads((folder/'results.json').read_text())['ok']:
        print('Completed result exists')
        return
    folder.mkdir(exist_ok=True)
    batch(folder,gpu,not args.test)
    if not gpu and not json.loads((folder/'results.json').read_text())['ok']:
        raise RuntimeError('test failed')


if __name__=='__main__':
    main()
