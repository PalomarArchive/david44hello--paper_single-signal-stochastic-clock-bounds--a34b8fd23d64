# Sharp thermodynamic cost of an ordinary spectral peak in a finite Markov chain

How much entropy production is required by a peak in the spectrum of one bounded real signal? [Theorem 1 and Corollary 4.1](https://doi.org/10.5281/zenodo.25165965) give a finite-cost inequality and a sharp answer for high peaks.

Consider a finite irreducible stationary continuous-time jump chain. States are even under time reversal. Opposite jumps have the same support, but their rates may differ. For a readout f in [−1,1], let C be its centered stationary autocovariance and σ the entropy production rate. Lean proves that C is integrable on the positive half-line. For every angular frequency ω > 0, the ordinary two-sided spectrum satisfies

```text
S(ω) = 2 ∫₀^∞ C(t) cos(ωt) dt ≥ 0,
ω S(ω)/2 ≤ (4/π²) σ/ω + C₀,
C₀ = max_{0 ≤ u ≤ π/2} 2(1+2u/π) cos u,    2.316921 < C₀ < 2.316922.
```

No short-time diffusivity is subtracted. At each fixed variance V in (0,1] and each fixed positive frequency, finite chains realize arbitrarily large spectra with σ/(ω² S(ω)) arbitrarily close to **π²/8**. This proves sharpness of the leading coefficient. The optimal additive intercept remains open.

[Statement](lean/RegistryChallenge.lean) · [Proof](lean/RegistrySolution.lean) · [Guide](lean/WHAT_TO_READ.md) · [How to verify](lean/README.md)

The comparison covers the finite-chain result alone. The [19 supporting declarations](lean/CLAIM_MAP.tsv) include a conditional finite-window passage for general processes. The comparison excludes general state spaces, physical-model interpretations and numerical replay.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
