#!/usr/bin/env python3
"""Matrix and frequency-domain checks of the example clocks."""
# version 1.00 · 20261213__10::56 ET · Float64 controls for the interval tables.
import argparse
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path
import numpy as np
from scipy.linalg import expm
from scipy.integrate import quad


def generator(rates):
    return rates - np.diag(rates.sum(axis=1))


def directed_ring(size, plus, minus):
    rates = np.roll(np.eye(size), 1, axis=1)
    return plus * rates + minus * rates.T


def measure(matrix, weights, signal, freq):
    """Use natural units, all unordered edges once and two-sided PSD."""
    assert np.max(abs(signal)) <= 1 + 1e-12 and np.min(weights) > 0
    flow = weights[:, None] * matrix
    assert abs(weights.sum() - 1) < 1e-12
    assert np.max(abs(flow.sum(axis=0))) < 1e-10
    rows, cols = np.where(np.triu(flow, 1) > 0)
    forth, back = flow[rows, cols], flow[cols, rows]
    assert np.all(back > 0)
    entropy = (forth - back) @ np.log(forth / back)
    vector = np.linalg.solve(1j * freq * np.eye(signal.size) - matrix, signal)
    power = 2 * ((weights * signal) @ vector.real)
    energy = (forth + back) @ abs(vector[rows] - vector[cols])**2
    np.testing.assert_allclose(power, energy, atol=1e-10, rtol=2e-9)
    intercept = freq * power / 2 - (4 / np.pi**2) * entropy / freq
    assert intercept < 2.346
    return float(entropy), float(power), float(intercept)


def rate_pair(size, gamma):
    angle = np.pi / size
    total = gamma / (2 * np.sin(angle)**2)
    diff = 1 / np.sin(2 * angle)
    assert total > diff
    return (total + diff) / 2, (total - diff) / 2


def square_and_cosine(size, quality):
    """DFT including negative frequencies, with angular frequency set to one."""
    plus, minus = rate_pair(size, 1 / quality)
    entropy = (plus-minus) * np.log(plus/minus)
    angles = 2 * np.pi * np.fft.fftfreq(size)
    decay = 2 * (plus+minus) * np.sin(angles/2)**2
    offset = 1 - np.sin(angles) * (plus-minus)
    multiplier = 2 * decay / (decay**2 + offset**2)
    cosine = np.cos(angles + np.pi/size)
    fields = [cosine, np.sign(cosine)]
    powers = [float(multiplier @ abs(np.fft.fft(field)/size)**2) for field in fields]
    error = None
    if size <= 512:
        matrix = generator(directed_ring(size, plus, minus))
        direct = [measure(matrix, np.full(size, 1/size), field, 1) for field in fields]
        np.testing.assert_allclose([obs[0] for obs in direct], entropy, rtol=1e-11)
        error = max(abs(1-obs[1]/power) for obs, power in zip(direct, powers))
        assert error < 1e-9
    return dict(size=size, quality=quality, sigma=float(entropy), cosine=powers[0],
                square=powers[1], sigma_over_square=float(entropy/powers[1]),
                relative_error=error, intercept=float(powers[1]/2-4*entropy/np.pi**2))


def dormant_test(active):
    size, quality = 256, 12
    gamma = 1/quality
    leak = gamma/1000
    plus, minus = rate_pair(size, gamma-leak)
    rates = np.zeros((size+1, size+1))
    rates[:-1, :-1] = directed_ring(size, plus, minus)
    rates[:-1, -1], rates[-1, :-1] = leak, active*leak/((1-active)*size)
    matrix = generator(rates)
    weights = np.r_[np.full(size, active/size), 1-active]
    signal = np.r_[np.cos(2*np.pi*np.arange(size)/size), 0.]
    entropy, power, _ = measure(matrix, weights, signal, 1)
    expected_power = active/2 * (quality + gamma/(gamma**2+4))
    np.testing.assert_allclose(power, expected_power, rtol=1e-9)
    errors = [abs((weights*signal) @ (expm(time*matrix) @ signal) / (active/2)
                  - np.exp(-time*gamma)*np.cos(time)) for time in [0.7, 2.3, 2*np.pi]]
    assert max(errors) < 1e-9
    return dict(active=active, max_error=float(max(errors)), cost=entropy*gamma,
                normalized=entropy*gamma/active)


def newton_32():
    """Reconstruct Table 1 and Eq 17 of Zenodo 25101246, real eigen-observable."""
    size, bias, exchange, base = 16, 71/200, 131/1000, 107/20
    cross = exchange * np.eye(size)
    matrix = generator(np.block([[directed_ring(size, 1+bias, 1-bias), cross],
                                 [cross, directed_ring(size, base, base)]]))
    roots, vectors = np.linalg.eig(matrix)
    index = np.argsort(roots.real)[-2]
    gamma, omega = -roots[index].real, abs(roots[index].imag)
    signal = vectors[:, index].real
    signal = signal/max(abs(signal))
    weights = np.full(2*size, 1/(2*size))
    entropy, power, _ = measure(matrix, weights, signal, omega)
    variance = np.var(signal)
    ratio = entropy*gamma/omega**2
    np.testing.assert_allclose([gamma, omega, ratio], [0.2613918880,0.2632959548,0.9936085038],
                               rtol=0, atol=1e-10)
    errors = [abs(signal @ (expm(time*matrix) @ signal) / (signal @ signal)
                  - np.exp(-time*gamma)*np.cos(time*omega)) for time in np.linspace(0,26,27)]
    assert max(errors) < 1e-10
    return dict(gamma=float(gamma), omega=float(omega), ratio=float(ratio), power=power,
                twice_variance=float(2*variance), max_error=float(max(errors)))
