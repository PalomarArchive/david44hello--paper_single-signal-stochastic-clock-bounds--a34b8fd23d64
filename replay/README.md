# Replaying the stationary clock calculations
## Version 1.00 · 2026-12-13 · Anonymous numerical supplement

The fastest check uses a CPU. From the unpacked folder, use Python 3.11 or newer with NumPy and SciPy. For the additional 384-bit interval checks install python-flint 0.9.0 as well. Run with assertions enabled. After dependencies are installed no network, GPU or external account is required.

```sh
sha256sum -c SHA256SUMS
OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 verify.py
OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 verify.py --arb --workers 2
python3 export_tables.py --out rebuilt
```

Both verification commands end with ALL PASS when successful. Both check every file digest and byte-compare all eight CSV files against a fresh export from the archived enclosures. They also independently recompute numerical examples. The second command regenerates the enclosures from the frozen input and checks overlap, allowing differences in printed radii. A table cell contains the center of the corresponding enclosure. Refer to reference/certificates.json for its radius. The CPU tests at binary64 precision do not certify mathematical inequalities.

## Definitions and files

Use natural entropy units, angular frequency and the two-sided spectrum S. Except for the 32-state example, the evaluation frequency is one. The peak R is S(1)/2 and the score is R−4σ/π². A finite search cannot establish a supremum. The explicit field in the proof yields the universal offset max 2(1+2u/π)cos u on [0,π/2]. The interval option brackets the unique stationary point by bisection. This offset is an upper bound on the optimal additive constant.

| Table | Calculation |
|---|---|
| rings.csv | A biased N-cycle with first harmonic −1/Q+i. Cost is σ. Binary and cosine are spectra. Ratio is σ divided by binary spectrum. The binary sequence is a half-on, half-off square with values ±1. |
| silent.csv | A 256-cycle, Q=12, exit to the silent state at rate 1/(1000 Q), and adjusted internal decay. Reciprocal is the inverse active probability. Ratio is σ/(2VQ). |
| mixture.csv | Reversible telegraph mixed with a binary ring of N=Q². The ring mass is cost divided by the internal ring entropy rate M. Block exit rates are M⁻² times the opposite mass, with the destination uniformly distributed in that block. |
| newton.csv | The 32-state two-ring example of [Newton, Table 1](https://zenodo.org/records/25101246). Ratio is σγ/ω². The interval calculation checks dominance across all Fourier blocks and the CPU comparison uses the full matrix. |
| windows.csv | Exact normalized covariance exp(−t/Q) cos t. The entries divide the four lower estimates by 2VQ. The last uses lags 0 and π/2. The other three use the clipped rotation, plain rotation and endpoint-corrected rotation respectively. |
| finalists.csv | The best surviving proposal by family and nominal cost from the archived numerical run. Sigma uses the actual decimal data. Error measures absolute difference from the original score. |
| diffusion.csv | Periodic centered finite-volume approximation of drift one and diffusion coefficient 1/Q, grid step h=2π/N, rates 1/(Qh²) ± 1/(2h), and a binary sign readout. Short is −2C′(0+) on the grid. These entries certify finite grids. The divergence in the continuum follows separately from the harmonic series. |
| hexamer.csv | Illustrative two-branch ring with levels 0 through 6 and 6 through 0. Each level lasts the specified number of sequential stages on each branch. The readout is level/3−1. For N=14 times stages and bias b, rates are (1±b)/(2b sin(2π/N)). The [two-branch six-unit abstraction](https://pubmed.ncbi.nlm.nih.gov/17460047/) motivates the topology. All rates are synthetic and dimensionless. No experimental clock data were fitted. |

The interval solver uses periodic difference equations for binary signals. For the complex resolvent z on the positive half of a square wave, write z_j=1/λ+A r₁^j+B r₂^j, with λ=i plus any inter-block exit rate. The roots solve k₊ r²−(λ+k₊+k₋)r+k₋=0. Antiperiodicity over m=N/2 sites gives z_m=−z₀ and z_{m−1}=−z_{−1}. Solve for A(1+r₁^m), B(1+r₂^m) and sum the geometric terms. This avoids cancellation in 1−cos(2π/N) at large N. In the CPU Fourier comparison the stable formula is 2 sin²(π/N). The interval solver for a general network uses direct complex linear solves and a separate Dirichlet-energy check. Powers reported for the six-unit model use a direct cyclic solve.

## Search and controls

The archived reference/results.json is the unmodified measurement file. It includes the seeds, solver diagnostics, winning proposals and model sweeps. The original search used NumPy 2.4.6, PyTorch 2.14.1+cu130 and an NVIDIA L4 for batched complex128 inverses and float64 FFTs. Parameter generation, selection, acceptance checks and sign updates ran on the host. Each of four graph families used eight nominal entropy rates, four generations and 8,192 candidates per generation. This counts 1,048,576 evaluations including related proposals. A total of 1,048,546 met the screening criteria. Checks cover the infinity-norm condition estimate, solve residual, energy identity, stationarity, rates and probabilities. The 32 saved winners are rechecked from scratch. The rejected and losing proposals are not interval-certified.

Each positive symmetric flow row gives an amount followed by two vertices. A directed cycle row gives an amount and three or more vertices, closing to the first. Add flows on coincident edges and divide outgoing flows by normalized stationary weights to recover rates. For each realized graph the search iterates the sign of the symmetric real quadratic kernel five times. It selects high-scoring parents and perturbs log weights and readout signs between generations. No claim is made that the signals or topologies are optimal.

To repeat the stochastic search from its seeds, choose a new destination. The CPU version needs no PyTorch. The short test uses a smaller population. Different numerical libraries can change rankings, so compare the archived proposals directly for exact replay.

```sh
OPENBLAS_NUM_THREADS=1 python3 clock_search.py --test --folder small
OPENBLAS_NUM_THREADS=1 python3 clock_search.py --full-cpu --folder full
COLAB_OUTPUT_DIR=gpu python3 clock_search.py
```

For a new GPU run, check that the output JSON field ok is true. A diagnostic exception can be saved even when that field is false. For a standalone candidate encoded like a proposal in reference/results.json, evaluate the fixed score or produce a directed enclosure as follows.

```sh
python3 evaluator.py --test
python3 evaluator.py < proposal.json
python3 certify.py --proposal --workers 1 --source proposal.json --out enclosure.json
```

The interval command checks the mathematical score from decimal entries. Search admissibility and numerical screening are separate checks in evaluator.py. The analytic spectrum uses the right-hand covariance derivative and the even extension for negative lags. Doubling the spectrum a second time would violate the reversible two-state control.
