# One Real Signal Reveals the Sharp Thermodynamic Cost of Stochastic Clocks

**Author:** Dave Goel (ORCID: 0009-0008-7568-1943)  
**Version:** `v1.04` (December 13, 2026)

## Abstract

We establish sharp asymptotic dissipation coefficients and finite-cost bounds for stationary continuous-time Markov processes on standard Borel spaces with strongly continuous $L^2(\mu)$ semigroups, all-even state variables, and endpoint reversal divergence rate bounded by $\sigma$, inferred solely from a single bounded real readout $f(X_t)\in[-1,1]$. First, without subtracting short-time diffusivity $-2C'(0^+)$, we prove $\omega S(\omega)/2 \le (4/\pi^2)(\sigma/\omega) + C_0$ with $C_0 = \max_{0\le u\le\pi/2} 2(1+2u/\pi)\cos u \approx 2.316921$, yielding the optimal law $\sigma \ge (\pi^2/8 - o(1))\omega^2 S(\omega)$ across all fixed variances $V\in(0,1]$ even on continuous-diffusion binary switches where $-2C'(0^+)=+\infty$. Second, from one period $T=2\pi/\omega$ of $C(t)$ alone, four witnesses recover up to $(2-o(1))V\omega^2/\gamma$ for clean damped cosines uniformly as $V\to 0$ and remain positive down to low quality factors. Third, we prove concavity and an equilibrium slope contrast ($1/4$ local vs. $4/\pi^2$ global) for the frontier, bracketing the optimal intercept in $[1/2, 2.316922]$. Finally, three equilibrium examples delimit the scope under inertia or quantum coherence.

## Files

- `clock_bounds_S014_v1.04_09fe0f89.pdf` — Preprint PDF (`18` pages, `v1.04`)
- `clock_bounds_S014_v1.04.tex` — Self-contained LaTeX source (`v1.04`)
- `clock-bounds-replay-v1.tar.gz` (`clock-bounds-replay-v1.tar.gz.sha256`) — Self-contained 384-bit interval-arithmetic and numerical replay archive (`18` checksummed files, SHA-256 `8c4b389fc855be84bd8ae0b46cab1a8d375387705352d0af65ec21b388518a69`)
- `replay/` — Unpacked copy of `clock-bounds-replay-v1` (`verify.py`, `certify.py`, `clock_search.py`, `controls.py`, `evaluator.py`, `export_tables.py`, `SHA256SUMS`, `reference/`, and all 8 CSV tables in `tables/`)

## Reproducing the 384-Bit Interval Checks and Tables

```bash
cd replay
sha256sum -c SHA256SUMS
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 verify.py
python3 verify.py --arb --workers 2   # optional: requires python-flint 0.9.0
python3 export_tables.py --out /tmp/rebuilt
```

Both verification commands require Python 3.11+, NumPy, and SciPy (plus `python-flint 0.9.0` for `--arb`), run offline on CPU with zero network or GPU access, and end with `ALL PASS`.

## Rights

All rights reserved.
