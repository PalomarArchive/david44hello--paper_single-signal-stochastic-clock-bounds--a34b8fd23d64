# From one signal to the cost of a high spectral peak

Read the [statement](RegistryChallenge.lean) and [solution](RegistrySolution.lean) of `ClockPeak.sharp_cost`. This is the finite-chain result of [Theorem 1 and Corollary 4.1](https://doi.org/10.5281/zenodo.25165965). The [public v1.04 source](https://github.com/david44hello/paper_single-signal-stochastic-clock-bounds/blob/v1.04/clock_bounds_S014_v1.04.tex) gives the setup and bound at lines 162–198 and the sharpness examples at lines 491–505.

## What enters the bound?

A finite chain has positive stationary probabilities summing to one and nonnegative transition rates with zero diagonal. Stationarity equates incoming and outgoing flow at each state. A jump is allowed precisely when its reverse is allowed. Their rates need not be equal. Irreducibility means every pair of states is connected by a directed path of positive rates. Time reversal fixes the state variables.

For an edge with stationary flows a and b, the entropy production contribution is (a−b) log(a/b). The Lean definition sums both orientations and divides by two. Absent edges have zero current and contribute zero.

Take any instantaneous real readout f in [−1,1], including a constant. Subtract its stationary mean to get g. Let Pₜ = exp(tL) be the transition matrix of the backward generator L. At angular frequency ω > 0 the theorem uses the ordinary spectrum

```text
C(t) = ⟨g,Pₜ g⟩,       S(ω) = 2 ∫₀^∞ C(t) cos(ωt) dt.
```

The inner product weights the states by their stationary probabilities. Lean proves integrability of C and nonnegativity of S. It gives both forms of the inequality with no short-time subtraction.

```text
ω S(ω)/2 ≤ (4/π²) σ/ω + C₀
σ ≥ (π²/8) ω² (S(ω) − 2C₀/ω)
C₀ = max_{0 ≤ u ≤ π/2} 2(1+2u/π) cos u
2.316921 < C₀ < 2.316922
```

The maximum defining C₀ is attained. This does not assert that C₀ is the least intercept valid for every chain.

## Why the ordinary integral converges

The supporting resolvent calculation first identifies a limit with a damping factor exp(−εt). To remove the damping inside the integral, the comparison proves absolute integrability directly. The final part of the [proof](RegistrySolution.lean) gives the steps.

1. **Paths.** For each positive-rate edge, the edge traffic times the squared difference of a function is at most four times its Dirichlet energy. In `pathCost`, joining edges bounds the squared difference between any pair by a finite multiple of that energy.
2. **Poincaré estimate.** Average the path bounds over two independent samples from the stationary law. This gives a constant K > 0 with ‖u‖² ≤ K D(u) for every centered u. K may depend on the chain.
3. **Decay.** The derivative of ‖Pₜ g‖² is −2 D(Pₜ g). The mean stays zero, so multiplying by exp(2t/K) gives a nonincreasing quantity. Cauchy–Schwarz now bounds |C(t)| by Var(f) exp(−t/K).
4. **Identification.** Mathlib's dominated convergence theorem gives the ordinary cosine integral as the damping vanishes. Uniqueness of the limit identifies it with the resolvent expression. No decay constant or resolvent solution is supplied by the caller.

## Why the coefficient is sharp

The upper estimate uses a polar vector field on the two real coordinates of the resolvent. Its pointwise bound supplies C₀. The integrated edge estimate controls changes of the field by an energy term, a potential difference and entropy production. Stationarity cancels the potential differences. The resulting spectral estimate is independent of K and the number of states.

Fix ω > 0 and a variance 0 < V ≤ 1. A biased cycle with a balanced binary readout has variance one. For V < 1 the proof puts stationary mass V on the cycle and attaches one state with zero readout by reversible exchange. This gives the prescribed variance exactly. The resonant Fourier mode and the entropy calculation give arbitrarily high spectral values with cost ratio at most π²/8 + ε/2.

The universal inequality also bounds the shortfall of σ/(ω² S) from π²/8 by π² C₀/(4ω S). For any ε > 0 and any real threshold B, choosing S above both B and π² C₀/(4ω ε) makes the absolute error strictly less than ε. This proves sharpness of the leading coefficient at each fixed variance.

## Relation to the supporting library

The solution has only Mathlib imports. It adapts the [chain definitions](ClockBounds/Defs/Core.lean), [finite resolvent proof](ClockBounds/Foundations/MarkovBasic.lean), [constant](ClockBounds/PSD/ConstantC0.lean), [polar field](ClockBounds/PSD/PolarField.lean), [universal estimate](ClockBounds/PSD/Theorem1.lean) and [cycle constructions](ClockBounds/Frontier/RingsAndFrontier.lean) inside the comparison. The ordinary-integral argument and strict two-sided error estimate connect those results.

The [map](CLAIM_MAP.tsv) lists 19 supporting declarations separately. Their [statements](ClockBounds/Paper/Statements.lean) include further estimates for C₀, finite-window witnesses, frontier geometry, a process example, a general-process extension, diffusion series and oscillator and qubit calculations. The finite-window clause of Theorem 3 assumes the corresponding bounds eventually hold for the Poissonized approximants. The analytic work on prescribed covariances does not derive all physical model interpretations.

The comparison excludes the radical estimate, extra decimal digits, unique maximizer and tangent equation for C₀, general state spaces, finite-window witnesses, physical zero-dissipation identifications and numerical replay archives.

## Checking the result

See [How to verify](README.md) and [PrintAxioms](PrintAxioms.lean). The permitted axioms are propositional extensionality, classical choice and quotient soundness. The independent statement module has one deliberate placeholder and is excluded from proof replay. For the extended comparison use `lake comparator --paranoid`.

With ripgrep, GNU time and the checkers installed, `bash scripts/kernel_replay.sh` performs native replay and checks the declaration export. The inventory covers the public, server and private parts of the modules. The 13 proof modules yielded 1,334 requests for 1,332 distinct safe names. All were present and none were skipped.

The six export runs use `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import`, `con-leche`, `con-ron` and bundled NanoDa. The script gives each of `con-leche` and `con-ron` the export file alone. Both report their default mode as `--verified`.

For a seventh run, pass `ClockBounds_export.ndjson.nanoda.json` from the new run directory under `.lake/kernel_replay/` to standalone NanoDa 0.4.32. In the separate batch procedure with the default single batch, the corresponding file is `batches/all/export.ndjson.nanoda.json` relative to the run directory. The two NanoDa runs use different versions of the same checker. Check NanoDa's type-checking result separately from its pretty-printer diagnostics. The Lean probes list the axioms directly.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
