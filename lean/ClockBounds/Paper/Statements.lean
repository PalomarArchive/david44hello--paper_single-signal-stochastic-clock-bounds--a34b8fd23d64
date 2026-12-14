/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ClockBounds.Defs.Core
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Order.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import ClockBounds.Foundations.MarkovBasic
import ClockBounds.PSD.ConstantC0
import ClockBounds.PSD.PolarField
import ClockBounds.PSD.Theorem1
import ClockBounds.OnePeriod.Witnesses
import ClockBounds.Frontier.RingsAndFrontier
import ClockBounds.Borel.PoissonExtension
import ClockBounds.Borel.CircleDiffusion
import ClockBounds.Scope.Theorem4

/-!
# Supporting Statements for Stochastic Clock Thermodynamic Bounds

The claim map lists all 19 supporting declarations. The independently
compared sharp spectral bound appears in RegistrySolution.lean.
-/

@[expose] public section

namespace ClockBounds

open scoped BigOperators Matrix
open MeasureTheory Filter

/-! ### Section 2.1: Markov Chain Foundations -/

/-- Exact Dirichlet-generator identity, quadratic lower bound on entropy production,
skew pairing and Cauchy--Schwarz inequality (`eq:skew`), existence and uniqueness of
the resolvent `(iω - L)^{-1} f` for all `ω > 0`, shift invariance of the spectral peak,
and Abel-Laplace resolvent identity (`eq:psd_def`). -/
theorem markov_basic_identities
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : FiniteMarkovChain ι) :
    (∀ u : ι → ℝ, dirichlet M u = -innerPi M u (gen M u) ∧ 0 ≤ dirichlet M u) ∧
    (0 ≤ entropyProd M ∧
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
        (if traffic M i j = 0 then 0 else 2 * (current M i j) ^ 2 / traffic M i j)
        ≤ entropyProd M) ∧
    (∀ (q z : ι → ℝ × ℝ),
      (∑ i : ι, M.pi i * dot2 (q i)
          (genSkew M (fun j => (z j).1) i, genSkew M (fun j => (z j).2) i)) =
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, current M i j *
          dot2 ((1 / 2 : ℝ) • (q i + q j)) (z j - z i) ∧
      |∑ i : ι, M.pi i * dot2 (q i)
          (genSkew M (fun j => (z j).1) i, genSkew M (fun j => (z j).2) i)| ≤
        Real.sqrt (entropyProd M) *
          Real.sqrt ((1 / 4 : ℝ) * ∑ i : ι, ∑ j : ι, traffic M i j *
            normSq2 ((1 / 2 : ℝ) • (q i + q j)) * normSq2 (z j - z i))) ∧
    (∀ (ω : ℝ) (f : ι → ℝ), 0 < ω →
      (∃! z : ι → ℝ × ℝ, IsResolvent M ω f z) ∧
      (∀ zf zg : ι → ℝ × ℝ, IsResolvent M ω f zf → IsResolvent M ω (centered M f) zg →
        spectralPeakOf M ω (centered M f) zg = spectralPeakOf M ω f zf ∧
        spectralPeakOf M ω (centered M f) zg = ω * dirichletPair M zg ∧
        Tendsto (fun ε : ℝ => 2 * ∫ t in Set.Ioi (0 : ℝ),
            Real.exp (-ε * t) * autocov M f t * Real.cos (ω * t))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (psdOf M (centered M f) zg)))) :=
  markov_basic_identities_proof M

/-! ### Section 2.2: Constant `C_0`, Polar Field, and Theorem 1 -/

/-- Exact characterization and certified numerical enclosure of `C_0`:
attainment at the unique `u_* ∈ (0, π/2)` solving `tan u_* = 2 / (π + 2 u_*)`,
closed-form bound `C_0 ≤ 1 + √(1 + 8/π²) < 2.346`, and tight enclosure
`2.316921 < C_0 < 2.316922`. -/
theorem constant_C0_properties :
    (∀ u ∈ Set.Icc (0 : ℝ) (Real.pi / 2), c0Func u ≤ C0) ∧
    (∃! u : ℝ, u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) ∧
      c0Func u = C0 ∧ Real.tan u = 2 / (Real.pi + 2 * u)) ∧
    (C0 ≤ 1 + Real.sqrt (1 + 8 / Real.pi ^ 2) ∧
      1 + Real.sqrt (1 + 8 / Real.pi ^ 2) < 2.346) ∧
    (2.316921 < C0 ∧ C0 < 2.316922) :=
  constant_C0_properties_proof

/-- Explicit polar vector field `(Φ, H, q)` inequalities of Theorem 1 Step 2:
pointwise bound `|2x + H_x(z)| - H(z) · J z ≤ C_0` (`eq:field_pointwise`) and
integrated directional edge inequality (`eq:edge_ibp`--`eq:log_id`) valid for every
pair of endpoints `ζ_0, ζ_1 ∈ ℝ^2` and positive flows `a, b > 0` (including along
and across the vertical seams `x = 0`). -/
theorem polar_field_inequalities :
    (∀ z : ℝ × ℝ, |2 * z.1 + (polarH z).1| - dot2 (polarH z) (rotJ z) ≤ C0) ∧
    (∀ (ζ0 ζ1 : ℝ × ℝ) (a b : ℝ), 0 < a → 0 < b →
      dot2 (a • polarH ζ0 - b • polarH ζ1) (ζ1 - ζ0) ≤
        (a - b) * (polarPhi ζ1 - polarPhi ζ0) +
        ((a + b) / 2) * normSq2 (ζ1 - ζ0) +
        cConst ^ 2 * (a - b) * Real.log (a / b)) ∧
    (∀ (ζ0 ζ1 : ℝ × ℝ),
      dot2 (polarH ζ0 - polarH ζ1) (ζ1 - ζ0) ≤ normSq2 (ζ1 - ζ0)) :=
  polar_field_inequalities_proof

/-- Theorem 1 (Sharp universal spectral peak bound without high-frequency subtraction):
uniformly over all finite stationary all-even Markov jump chains, all readouts
`f ∈ [-1, 1]`, and all `ω > 0`, `R = ω S(ω) / 2 ≤ (4 / π²) (σ / ω) + C_0`,
equivalently `σ ≥ (π² / 8) ω² (S(ω) - 2 C_0 / ω)`. -/
theorem thm_1_universal_psd_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : FiniteMarkovChain ι)
    (f : ι → ℝ) (hf : ∀ i, |f i| ≤ 1) (ω : ℝ) (hω : 0 < ω)
    (z : ι → ℝ × ℝ) (hz : IsResolvent M ω (centered M f) z) :
    spectralPeakOf M ω (centered M f) z ≤ (4 / Real.pi ^ 2) * (entropyProd M / ω) + C0 ∧
    (Real.pi ^ 2 / 8) * ω ^ 2 * (psdOf M (centered M f) z - 2 * C0 / ω) ≤ entropyProd M :=
  thm_1_universal_psd_bound_proof M f hf ω hω z hz

/-! ### Section 3: Theorem 2 (Three Full-Period Witnesses) and Proposition 3.1 (Half-Window) -/

/-- Theorem 2 (Three full-period clean-clock witnesses): nonnegativity of `η` and `δ`,
and simultaneous validity of the clipped (`eq:clipped`), simple unclipped (`eq:simple`),
and sharpened endpoint-signed unclipped (`eq:improved`) lower bounds for `0 < η < 1`. -/
theorem thm_2_one_period_witnesses
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : FiniteMarkovChain ι)
    (f : ι → ℝ) (hf : ∀ i, |f i| ≤ 1) (ω : ℝ) (hω : 0 < ω)
    (hV : 0 < variance M f) :
    let V := variance M f
    let C := autocov M f
    let T := 2 * Real.pi / ω
    let η := onePeriodEta C V T
    let δ := onePeriodDelta C V ω T
    (0 ≤ η ∧ 0 ≤ δ) ∧
    (0 < η → η < 1 →
      clippedWitnessRHS C V ω ≤ entropyProd M ∧
      simpleWitnessRHS C V ω ≤ entropyProd M ∧
      improvedWitnessRHS C V ω ≤ entropyProd M) :=
  thm_2_one_period_witnesses_proof M f hf ω hω hV

/-- Theorem 2 asymptotic clean-clock exactness (`eq:clean_asymp`): for clean damped
cosines `C(t) = V e^{-γ t} cos(ω t)` on `[0, T]`, the clipped one-period witness
recovers `(2 - o(1)) V ω² / γ` uniformly in `V ∈ (0, 1/2]` as `Q = ω / γ → ∞`. -/
theorem thm_2_clean_cosine_asymptotics :
    ∀ ε : ℝ, 0 < ε → ∃ Q0 : ℝ, 0 < Q0 ∧
      ∀ (ω γ V : ℝ), 0 < ω → 0 < γ → Q0 ≤ ω / γ → 0 < V → V ≤ 1 / 2 →
        (2 - ε) * V * ω ^ 2 / γ ≤ clippedWitnessRHS (dampedCosine V ω γ) V ω :=
  thm_2_clean_cosine_asymptotics_proof

/-- Proposition 3.1 (Half-window past-lag projection witness): for any finite list of
past lags `λ_1, ..., λ_m ∈ [0, U]` (`U = π / ω`) and `0 < η_- < 2`, the affine
variational witness holds for all `u_1, u_2 ∈ ℝ^m`, and optimal vectors solving the
normal equations `Γ u_1^* = m`, `Γ u_2^* = n` exist and maximize `W(u_1, u_2)`. -/
theorem prop_3_1_half_window_witness
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : FiniteMarkovChain ι)
    (f : ι → ℝ) (hf : ∀ i, |f i| ≤ 1) (ω : ℝ) (hω : 0 < ω)
    (hV : 0 < variance M f)
    {m : ℕ} (lags : Fin m → ℝ) (hlags : ∀ r, lags r ∈ Set.Icc (0 : ℝ) (Real.pi / ω))
    (hηm : 0 < halfWindowEtaMinus (autocov M f) (variance M f) (Real.pi / ω) ∧
           halfWindowEtaMinus (autocov M f) (variance M f) (Real.pi / ω) < 2) :
    let V := variance M f
    let C := autocov M f
    let U := Real.pi / ω
    (∀ u1 u2 : Fin m → ℝ, halfWindowWitnessRHS C V ω lags u1 u2 ≤ entropyProd M) ∧
    (∃ u1Star u2Star : Fin m → ℝ,
      (∀ r, ∑ s, halfWindowGamma C V lags r s * u1Star s = halfWindowM C V ω U (lags r)) ∧
      (∀ r, ∑ s, halfWindowGamma C V lags r s * u2Star s = halfWindowN C V ω U (lags r)) ∧
      (∀ u1 u2 : Fin m → ℝ,
        halfWindowW C V ω lags u1 u2 ≤ halfWindowW C V ω lags u1Star u2Star)) :=
  prop_3_1_half_window_witness_proof M f hf ω hω hV lags hlags hηm

/-- Section 4.1(4) (Variance ceiling for clean sinusoids): explicit finite-`Q` variance
ceiling `V ≤ 1 / (2 (1 - δ_tot - β_clip)²)` forcing `V ≤ 1/2 + o(1)` as `δ, η → 0`. -/
theorem clean_sinusoid_variance_ceiling
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : FiniteMarkovChain ι)
    (f : ι → ℝ) (hf : ∀ i, |f i| ≤ 1) (ω : ℝ) (hω : 0 < ω)
    (hV : 0 < variance M f) :
    let V := variance M f
    let C := autocov M f
    let T := 2 * Real.pi / ω
    let η := onePeriodEta C V T
    let δ := onePeriodDelta C V ω T
    let α := 1 - (δ + 2 * η) - betaClip δ
    0 < α → V ≤ 1 / (2 * α ^ 2) :=
  clean_sinusoid_variance_ceiling_proof M f hf ω hω hV

/-! ### Section 4: Sharp Saturation Families, Corollary 4.1, and Propositions 4.1--4.3 -/

/-- Theorem 1 asymptotic sharpness and Corollary 4.1 (Fixed-variance sharpness of `π² / 8`):
for every `ω > 0`, every prescribed stationary variance `V ∈ (0, 1]`, and arbitrarily
large peak `M_peak` and tolerance `ε > 0`, there exist finite irreducible stationary
all-even chains (constructed via biased binary sign rings, with reversible silent-state
coupling for `V < 1`) achieving `Var_π(f) = V`, `S(ω) ≥ M_peak`, and
`σ / (ω² S(ω)) ≤ π² / 8 + ε`. -/
theorem thm_1_sharpness_and_cor_4_1_fixed_variance :
    ∀ (ω V ε M_peak : ℝ), 0 < ω → 0 < V → V ≤ 1 → 0 < ε →
      ∃ (N : ℕ) (M : FiniteMarkovChain (Fin N)) (f : Fin N → ℝ) (z : Fin N → ℝ × ℝ),
        IsIrreducible M ∧
        (∀ i, |f i| ≤ 1) ∧
        variance M f = V ∧
        IsResolvent M ω (centered M f) z ∧
        M_peak ≤ psdOf M (centered M f) z ∧
        entropyProd M / (ω ^ 2 * psdOf M (centered M f) z) ≤ Real.pi ^ 2 / 8 + ε :=
  thm_1_sharpness_and_cor_4_1_fixed_variance_proof

/-- Section 4.1(3),(5) (Partly occupied cosine clock saturation of Theorem 2 and
reflection time-reversibility of observed scalar trajectories): for every `ω > 0`,
`V ∈ (0, 1/2]`, `ε > 0`, and `Q0 > 0`, there exists a finite irreducible chain with
`Q = ω/γ ≥ Q0`, exact autocovariance `C(t) = V e^{-γ t} cos(ω t)` for all `t ≥ 0`,
`|σ / (2 V ω² / γ) - 1| ≤ ε`, `σ > 0`, and an involutive spatial reflection `ρ`
fixing `π` and `f` while conjugating `P_t` to its adjoint. -/
theorem thm_2_saturation_intermittent_cosine_and_reversibility :
    ∀ (ω V ε Q0 : ℝ), 0 < ω → 0 < V → V ≤ 1 / 2 → 0 < ε → 0 < Q0 →
      ∃ (γ : ℝ) (N : ℕ) (M : FiniteMarkovChain (Fin N)) (f : Fin N → ℝ)
        (ρ : Fin N → Fin N),
        IsIrreducible M ∧
        0 < γ ∧ Q0 ≤ ω / γ ∧
        (∀ i, |f i| ≤ 1) ∧
        (∀ t : ℝ, 0 ≤ t → autocov M f t = dampedCosine V ω γ t) ∧
        0 < entropyProd M ∧
        |entropyProd M / (2 * V * ω ^ 2 / γ) - 1| ≤ ε ∧
        (∀ i, ρ (ρ i) = i) ∧
        (∀ i, M.pi (ρ i) = M.pi i) ∧
        (∀ i, f (ρ i) = f i) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ i j,
          M.pi i * semigroup M t i j = M.pi (ρ j) * semigroup M t (ρ j) (ρ i)) :=
  thm_2_saturation_intermittent_cosine_and_reversibility_proof

/-- Section 4.2 equilibrium bound and Proposition 4.1 (Local regular-perturbation
ceiling `≤ 1/4`): (1) every reversible chain satisfies `R ≤ V / 2 ≤ 1 / 2`, with
equality `1/2` attained by an irreducible 2-state symmetric telegraph; (2) every
reversible extremizer achieving `R(0) = 1/2` at `ω = 1` satisfies `f ∈ {-1, +1}`,
`𝔼[f] = 0`, `B f = f`; (3) under any fixed-support linear skew perturbation
`L_ε = -B + ε A` preserving `π`, the quadratic spectral coefficient `c_2` and
quadratic entropy production coefficient `σ_2` satisfy `c_2 ≤ (1/4) σ_2` with
`(R_ε - 1/2)/ε² → c_2` and `σ_ε/ε² → σ_2`. -/
theorem equilibrium_bound_and_prop_4_1_local_slope :
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (M : FiniteMarkovChain ι)
        (f : ι → ℝ) (ω : ℝ) (z : ι → ℝ × ℝ),
        IsReversible M → (∀ i, |f i| ≤ 1) → 0 < ω →
        IsResolvent M ω (centered M f) z →
        spectralPeakOf M ω (centered M f) z ≤ variance M f / 2 ∧
        variance M f / 2 ≤ 1 / 2) ∧
    (∃ (M : FiniteMarkovChain (Fin 2)) (f : Fin 2 → ℝ) (z : Fin 2 → ℝ × ℝ),
        IsIrreducible M ∧ IsReversible M ∧ (∀ i, |f i| ≤ 1) ∧
        IsResolvent M 1 (centered M f) z ∧
        spectralPeakOf M 1 (centered M f) z = 1 / 2) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (M0 : FiniteMarkovChain ι)
        (f : ι → ℝ) (z0 : ι → ℝ × ℝ),
        IsReversible M0 → (∀ i, |f i| ≤ 1) →
        IsResolvent M0 1 (centered M0 f) z0 →
        spectralPeakOf M0 1 (centered M0 f) z0 = 1 / 2 →
        ((∀ i, f i = 1 ∨ f i = -1) ∧ expPi M0 f = 0 ∧ (∀ i, -gen M0 f i = f i)) ∧
        (∀ (aSkew : ι → ι → ℝ),
          (∀ i, aSkew i i = 0) →
          (∀ i j, M0.pi i * aSkew i j = -(M0.pi j * aSkew j i)) →
          (∀ i, ∑ j, aSkew i j = 0) →
          (∀ i j, aSkew i j ≠ 0 → 0 < M0.k i j) →
          ∃ (c2 σ2 : ℝ), 0 ≤ σ2 ∧ c2 ≤ (1 / 4 : ℝ) * σ2 ∧
            ∀ (ε0 : ℝ), 0 < ε0 →
              ∀ (Mε : ℝ → FiniteMarkovChain ι) (zε : ℝ → ι → ℝ × ℝ),
                (∀ ε, |ε| < ε0 → (Mε ε).pi = M0.pi ∧
                  (∀ i j, (Mε ε).k i j = M0.k i j + ε * aSkew i j) ∧
                  IsResolvent (Mε ε) 1 (centered (Mε ε) f) (zε ε)) →
                Tendsto (fun ε : ℝ =>
                    (spectralPeakOf (Mε ε) 1 (centered (Mε ε) f) (zε ε) - 1 / 2) / ε ^ 2)
                  (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds c2) ∧
                Tendsto (fun ε : ℝ => entropyProd (Mε ε) / ε ^ 2)
                  (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds σ2))) :=
  equilibrium_bound_and_prop_4_1_local_slope_proof

/-- Proposition 4.2 (Global lower line via singular rare-ring mixtures):
for every fixed normalized cost `s = σ / ω > 0`, `F(s) ≥ 1/2 + (4 / π²) s`. -/
theorem prop_4_2_global_lower_line :
    ∀ s : ℝ, 0 < s → 1 / 2 + (4 / Real.pi ^ 2) * s ≤ frontier s :=
  prop_4_2_global_lower_line_proof

/-- Proposition 4.3 (Global concavity of `F(s)`) and Eq. (28) (Analytic intercept window):
`F(s)` (over finite irreducible chains) is concave on `[0, ∞)`, and the optimal
additive intercept satisfies `1/2 ≤ C_* ≤ C_0 < 2.316922`. -/
theorem prop_4_3_frontier_concavity_and_intercept_window :
    (∀ s1 s2 θ : ℝ, 0 ≤ s1 → 0 ≤ s2 → 0 < θ → θ < 1 →
      θ * frontier s1 + (1 - θ) * frontier s2 ≤ frontier (θ * s1 + (1 - θ) * s2)) ∧
    (1 / 2 ≤ optimalIntercept ∧ optimalIntercept ≤ C0 ∧ C0 < 2.316922) :=
  prop_4_3_frontier_concavity_and_intercept_window_proof

/-! ### Section 5: Theorem 3 (General Borel Extension) and Binary-Ring Separation -/

/-- Non-vacuity witness inhabiting `BorelMarkovProcess (Fin 2)` via the 2-state
symmetric telegraph chain with counting-weighted probability measure. -/
theorem nv_borel_markov_process :
    Nonempty (BorelMarkovProcess (Fin 2)) :=
  nv_borel_markov_process_proof

/-- Theorem 3 (General stationary Markov extension via Poissonization):
(1) pointwise log-sum monotonicity under symmetric refreshment;
(2) verbatim extension of Theorem 1 to any `BorelMarkovProcess` via `L_{h,ε}` and
    the Abel upper limit `limsup_{ε ↓ 0}` (coinciding with the ordinary PSD when
    `C ∈ L¹(0, ∞)`);
(3) finite-window bounded-convergence passage from Poissonized autocovariances
    `C_{h_n, ε}` to `C` for Theorem 2(1)--(3) and Proposition 3.1 (via fixed-vector
    variational certificates `W(u_1, u_2)`). -/
theorem thm_3_borel_poisson_extension :
    (∀ a b c : ℝ, 0 < a → 0 < b → 0 ≤ c →
      (a - b) * Real.log ((a + c) / (b + c)) ≤ (a - b) * Real.log (a / b)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (B : BorelMarkovProcess Ω) (ω : ℝ), 0 < ω →
      (∀ (n : ℕ) (ε : ℝ), 0 < ε →
        ω * ∫ t in Set.Ioi (0 : ℝ),
            poissonizedAutocov (borelAutocov B) (B.hSeq n) ε t * Real.cos (ω * t) ≤
          (4 / Real.pi ^ 2) * (B.σ / ω) + C0) ∧
      (∀ ε : ℝ, 0 < ε →
        ω * ∫ t in Set.Ioi (0 : ℝ),
            Real.exp (-ε * t) * borelAutocov B t * Real.cos (ω * t) ≤
          (4 / Real.pi ^ 2) * (B.σ / ω) + C0) ∧
      (Filter.limsup
          (fun ε : ℝ => ω * ∫ t in Set.Ioi (0 : ℝ),
            Real.exp (-ε * t) * borelAutocov B t * Real.cos (ω * t))
          (nhdsWithin 0 (Set.Ioi 0)) ≤
        (4 / Real.pi ^ 2) * (B.σ / ω) + C0) ∧
      (IntegrableOn (borelAutocov B) (Set.Ioi (0 : ℝ)) volume →
        ω * ∫ t in Set.Ioi (0 : ℝ), borelAutocov B t * Real.cos (ω * t) ≤
          (4 / Real.pi ^ 2) * (B.σ / ω) + C0)) ∧
    (∀ (C : ℝ → ℝ) (V ω σ : ℝ) (hSeq : ℕ → ℝ),
      0 < V → 0 < ω → 0 ≤ σ →
      ContinuousOn C (Set.Ici (0 : ℝ)) →
      (∀ t ≥ 0, |C t| ≤ V) → C 0 = V →
      (∀ n, 0 < hSeq n) → Tendsto hSeq atTop (nhds 0) →
      (0 < onePeriodEta C V (2 * Real.pi / ω) →
       onePeriodEta C V (2 * Real.pi / ω) < 1 →
       (∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε0, ∃ N0 : ℕ, ∀ n ≥ N0,
         clippedWitnessRHS (poissonizedAutocov C (hSeq n) ε) V ω ≤ σ ∧
         simpleWitnessRHS (poissonizedAutocov C (hSeq n) ε) V ω ≤ σ ∧
         improvedWitnessRHS (poissonizedAutocov C (hSeq n) ε) V ω ≤ σ) →
       clippedWitnessRHS C V ω ≤ σ ∧
       simpleWitnessRHS C V ω ≤ σ ∧
       improvedWitnessRHS C V ω ≤ σ) ∧
      (∀ {m : ℕ} (lags : Fin m → ℝ),
        (∀ r, lags r ∈ Set.Icc (0 : ℝ) (Real.pi / ω)) →
        0 < halfWindowEtaMinus C V (Real.pi / ω) →
        halfWindowEtaMinus C V (Real.pi / ω) < 2 →
        (∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε0, ∃ N0 : ℕ, ∀ n ≥ N0,
          ∀ u1 u2 : Fin m → ℝ,
            halfWindowWitnessRHS (poissonizedAutocov C (hSeq n) ε) V ω lags u1 u2 ≤ σ) →
        ∀ u1 u2 : Fin m → ℝ, halfWindowWitnessRHS C V ω lags u1 u2 ≤ σ)) :=
  thm_3_borel_poisson_extension_proof

/-- Section 5 & Section 7.3 (Continuum binary circle diffusion separation):
exact odd-harmonic series `circleDiffusionPSD` achieves `S(ω) ≥ 8 / (π² γ)`
(matching Theorem 1 asymptotically since `σ = ω²/γ`) while both `-C'(0^+) = +∞`
and `liminf_{ν → ∞} ν² S(ν) = +∞`, plus the certified §7.3 tail bound at `|k| ≥ 50001`. -/
theorem continuum_binary_circle_diffusion_separation :
    (∀ ω γ : ℝ, 0 < ω → 0 < γ →
      8 / (Real.pi ^ 2 * γ) ≤ circleDiffusionPSD ω γ ω ∧
      (∀ M : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (0 : ℝ) δ,
        M < (circleDiffusionAutocov ω γ 0 - circleDiffusionAutocov ω γ t) / t) ∧
      (∀ M : ℝ, ∃ ν0 : ℝ, ∀ ν ≥ ν0, M < ν ^ 2 * circleDiffusionPSD ω γ ν)) ∧
    (∀ Q : ℝ, 0 < Q →
      (∑' n : ℤ,
        if (50001 : ℤ) ≤ |2 * n + 1| then
          8 * Q / (Real.pi ^ 2 *
            (((2 * n + 1 : ℤ) : ℝ) ^ 4 + Q ^ 2 * (((2 * n + 1 : ℤ) : ℝ) - 1) ^ 2))
        else 0) ≤
      16 * Q / (3 * Real.pi ^ 2 * (49999 : ℝ) ^ 3)) :=
  continuum_binary_circle_diffusion_separation_proof

/-! ### Section 6: Theorem 4 (Three Zero-Dissipation Equilibrium Scope Examples) -/

/-- Theorem 4(1) (Thermally reset classical harmonic oscillator): isotropic polar
average `(1/2) cos(ω t)`, exact resonant PSD `≥ 1 / (2γ)`, and divergence to `+∞`
of both `S(ω)` and the Theorem 2(1) clipped bound as `γ ↓ 0`. -/
theorem thm_4_scope_reset_harmonic_oscillator (ω : ℝ) (hω : 0 < ω) :
    (∀ t : ℝ, (1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.cos (θ - ω * t) =
      (1 / 2 : ℝ) * Real.cos (ω * t)) ∧
    (∀ γ : ℝ, 0 < γ →
      2 * ∫ t in Set.Ioi (0 : ℝ), resetOscAutocov ω γ t * Real.cos (ω * t) =
        (1 / 2 : ℝ) * (1 / γ + γ / (γ ^ 2 + 4 * ω ^ 2)) ∧
      1 / (2 * γ) ≤ 2 * ∫ t in Set.Ioi (0 : ℝ), resetOscAutocov ω γ t * Real.cos (ω * t)) ∧
    Tendsto (fun γ : ℝ => 2 * ∫ t in Set.Ioi (0 : ℝ), resetOscAutocov ω γ t * Real.cos (ω * t))
      (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
    Tendsto (fun γ : ℝ => clippedWitnessRHS (resetOscAutocov ω γ) (1 / 2) ω)
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
  thm_4_scope_reset_harmonic_oscillator_proof ω hω

/-- Theorem 4(2) (Continuous inertial underdamped Langevin oscillator): exact
fundamental PSD `1/γ + 3γ/(γ² + 4ω²) ≥ 1/γ`, nonnegative PSD of every odd power
`r_in(t)^{2m+1}`, `S(ω) ≥ e^{-κ_0²} κ_0² / γ`, and divergence to `+∞` of both `S(ω)`
and the Theorem 2(1) clipped bound with `κ_0² = √(γ/ω)` as `γ ↓ 0`. -/
theorem thm_4_scope_inertial_langevin_oscillator (ω : ℝ) (hω : 0 < ω) :
    (∀ γ : ℝ, 0 < γ →
      2 * ∫ t in Set.Ioi (0 : ℝ), inertialCorr ω γ t * Real.cos (ω * t) =
        1 / γ + 3 * γ / (γ ^ 2 + 4 * ω ^ 2) ∧
      1 / γ ≤ 2 * ∫ t in Set.Ioi (0 : ℝ), inertialCorr ω γ t * Real.cos (ω * t)) ∧
    (∀ γ : ℝ, 0 < γ → ∀ m : ℕ,
      0 ≤ 2 * ∫ t in Set.Ioi (0 : ℝ), (inertialCorr ω γ t) ^ (2 * m + 1) * Real.cos (ω * t)) ∧
    (∀ γ κ0 : ℝ, 0 < γ → 0 < κ0 →
      Real.exp (-(κ0 ^ 2)) * κ0 ^ 2 / γ ≤
        2 * ∫ t in Set.Ioi (0 : ℝ), inertialAutocov ω γ κ0 t * Real.cos (ω * t)) ∧
    Tendsto (fun γ : ℝ =>
        2 * ∫ t in Set.Ioi (0 : ℝ),
          inertialAutocov ω γ ((γ / ω) ^ ((1 : ℝ) / 4)) t * Real.cos (ω * t))
      (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
    Tendsto (fun γ : ℝ =>
        let κ0 := (γ / ω) ^ ((1 : ℝ) / 4)
        clippedWitnessRHS (inertialAutocov ω γ κ0) (inertialAutocov ω γ κ0 0) ω)
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
  thm_4_scope_inertial_langevin_oscillator_proof ω hω

/-- Theorem 4(3) (Equilibrium thermal-reset quantum qubit): stationarity `ℒ(τ_th) = 0`,
commutation `[H, τ_th] = 0`, exact Heisenberg evolution of Pauli `X`, exact
symmetrized correlation `C(t) = e^{-γ t} cos(ω t)` with `V = 1 > 1/2`, exact PSD
`1/γ + γ/(γ² + 4ω²) ≥ 1/γ`, and divergence to `+∞` of both `S(ω)` and the
Theorem 2(1) clipped bound as `γ ↓ 0`. -/
theorem thm_4_scope_thermal_reset_qubit
    (ω p0 p1 : ℝ) (hω : 0 < ω) (hp0 : 0 < p0) (hp1 : 0 < p1) (hp : p0 + p1 = 1) :
    (∀ γ : ℝ, 0 < γ →
      qubitGKLS ω γ p0 p1 (qubitThermal p0 p1) = 0 ∧
      (((ω / 2 : ℝ) : ℂ) • pauliZ) * qubitThermal p0 p1 =
        qubitThermal p0 p1 * (((ω / 2 : ℝ) : ℂ) • pauliZ) ∧
      qubitPauliXEvol ω γ 0 = pauliX ∧
      (∀ t : ℝ, HasDerivAt (qubitPauliXEvol ω γ)
        (qubitGKLSAdj ω γ p0 p1 (qubitPauliXEvol ω γ t)) t) ∧
      (∀ t : ℝ, qubitSymCorr p0 p1 (qubitPauliXEvol ω γ t) =
        Real.exp (-γ * t) * Real.cos (ω * t)) ∧
      2 * ∫ t in Set.Ioi (0 : ℝ),
          (Real.exp (-γ * t) * Real.cos (ω * t)) * Real.cos (ω * t) =
        1 / γ + γ / (γ ^ 2 + 4 * ω ^ 2) ∧
      1 / γ ≤ 2 * ∫ t in Set.Ioi (0 : ℝ),
          (Real.exp (-γ * t) * Real.cos (ω * t)) * Real.cos (ω * t)) ∧
    Tendsto (fun γ : ℝ =>
        2 * ∫ t in Set.Ioi (0 : ℝ),
          (Real.exp (-γ * t) * Real.cos (ω * t)) * Real.cos (ω * t))
      (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
    Tendsto (fun γ : ℝ =>
        clippedWitnessRHS (fun t => Real.exp (-γ * t) * Real.cos (ω * t)) 1 ω)
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
  thm_4_scope_thermal_reset_qubit_proof ω p0 p1 hω hp0 hp1 hp

end ClockBounds
