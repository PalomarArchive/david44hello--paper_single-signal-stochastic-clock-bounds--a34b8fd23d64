# Sharp thermodynamic cost of an ordinary spectral peak in a finite Markov chain

The [sole comparison](RegistryChallenge.lean) covers the finite-chain result of [Theorem 1 and Corollary 4.1](https://doi.org/10.5281/zenodo.25165965). For a finite irreducible stationary jump chain with even state variables, symmetric rate support and readout in [−1,1], the centered autocovariance is integrable. Its ordinary two-sided spectrum at ω > 0 obeys ω S(ω)/2 ≤ (4/π²) σ/ω + C₀, where σ is entropy production and C₀ is the maximum of 2(1+2u/π) cos u on [0,π/2], with 2.316921 < C₀ < 2.316922.

For each fixed variance in (0,1], arbitrarily high peaks achieve σ/(ω² S(ω)) arbitrarily close to π²/8. The best additive intercept remains open. The [solution](RegistrySolution.lean) imports only Mathlib. The [guide](WHAT_TO_READ.md) describes the ordinary integral, sharpness and the [19 supporting declarations](CLAIM_MAP.tsv), including a conditional finite-window passage. General state spaces, physical interpretations and numerical replay are outside the comparison.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate placeholder. The solution and supporting library have none. The command checks axiom dependencies for 20 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` here to compare the proof against the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
