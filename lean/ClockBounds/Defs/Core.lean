/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Core Definitions for Stochastic Clock Thermodynamic Bounds

Pure Mathlib definitions matching Sections 2--6 of
*One Real Signal Reveals the Sharp Thermodynamic Cost of Stochastic Clocks*
- Finite stationary all-even continuous-time Markov jump chains (`FiniteMarkovChain`),
  flows, traffic, net current, entropy production rate `σ`, symmetric/skew generator parts,
  Dirichlet energy, resolvent, transition semigroup `P_t = exp(t L)`, and autocovariance `C(t)`.
- The universal constant `C_0` and explicit polar vector field `(Φ, H, q)` of Theorem 1.
- The four one-period and half-window witness functionals of Theorem 2 and Proposition 3.1.
- The finite-cost Pareto frontier `F(s)` and optimal additive intercept `C_*` of Section 4.
- General Borel-space stationary Markov processes and continuum binary circle diffusion series
  of Section 5 (Theorem 3).
- The three zero-dissipation equilibrium scope systems of Section 6 (Theorem 4).
-/

@[expose] public section

namespace ClockBounds

open scoped BigOperators Matrix
open MeasureTheory

/-! ### Section 2.1: Finite Stationary All-Even Markov Jump Chains -/

/-- A finite stationary continuous-time Markov jump chain with all-even state variables,
strictly positive stationary distribution `π`, nonnegative off-diagonal jump rates `k`,
symmetric support `k i j > 0 ↔ k j i > 0`, and global stationarity `∑_j π_i k_{ij} = ∑_j π_j k_{ji}`. -/
structure FiniteMarkovChain (ι : Type*) [Fintype ι] [DecidableEq ι] where
  pi : ι → ℝ
  hpi_pos : ∀ i, 0 < pi i
  hpi_sum : ∑ i, pi i = 1
  k : ι → ι → ℝ
  hk_nonneg : ∀ i j, 0 ≤ k i j
  hk_diag : ∀ i, k i i = 0
  hk_rev_supp : ∀ i j, 0 < k i j ↔ 0 < k j i
  hstat : ∀ i, ∑ j, pi i * k i j = ∑ j, pi j * k j i

section FiniteChainDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Stationary probability flow `a_{ij} = π_i k_{ij}`. -/
def flow (M : FiniteMarkovChain ι) (i j : ι) : ℝ :=
  M.pi i * M.k i j

/-- Unordered-edge traffic `b_{ij} = a_{ij} + a_{ji}`. -/
def traffic (M : FiniteMarkovChain ι) (i j : ι) : ℝ :=
  flow M i j + flow M j i

/-- Oriented net probability current `j_{ij} = a_{ij} - a_{ji}`. -/
def current (M : FiniteMarkovChain ι) (i j : ι) : ℝ :=
  flow M i j - flow M j i

/-- Stationary entropy production rate `σ = ∑_e j_e ln(a_{ij} / a_{ji})`. -/
noncomputable def entropyProd (M : FiniteMarkovChain ι) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, current M i j * Real.log (flow M i j / flow M j i)

/-- Backward Markov generator `(L u)_i = ∑_j k_{ij} (u_j - u_i)`. -/
def gen (M : FiniteMarkovChain ι) (u : ι → ℝ) (i : ι) : ℝ :=
  ∑ j : ι, M.k i j * (u j - u i)

/-- Symmetric part `L_s = (L + L^*)/2` in `L^2(π)`. -/
noncomputable def genSym (M : FiniteMarkovChain ι) (u : ι → ℝ) (i : ι) : ℝ :=
  (1 / (2 * M.pi i)) * ∑ j : ι, traffic M i j * (u j - u i)

/-- Skew-adjoint part `A = (L - L^*)/2` in `L^2(π)`. -/
noncomputable def genSkew (M : FiniteMarkovChain ι) (u : ι → ℝ) (i : ι) : ℝ :=
  (1 / (2 * M.pi i)) * ∑ j : ι, current M i j * (u j - u i)

/-- Stationary expectation `𝔼_π[u]`. -/
def expPi (M : FiniteMarkovChain ι) (u : ι → ℝ) : ℝ :=
  ∑ i : ι, M.pi i * u i

/-- Stationary `L^2(π)` inner product `⟨u, v⟩_π = ∑_i π_i u_i v_i`. -/
def innerPi (M : FiniteMarkovChain ι) (u v : ι → ℝ) : ℝ :=
  ∑ i : ι, M.pi i * u i * v i

/-- Squared `L^2(π)` norm `‖u‖_π^2`. -/
def normSqPi (M : FiniteMarkovChain ι) (u : ι → ℝ) : ℝ :=
  innerPi M u u

/-- Centered observable `g = f - 𝔼_π[f]`. -/
def centered (M : FiniteMarkovChain ι) (f : ι → ℝ) (i : ι) : ℝ :=
  f i - expPi M f

/-- Stationary variance `V = Var_π(f) = ‖f - 𝔼_π[f]‖_π^2`. -/
def variance (M : FiniteMarkovChain ι) (f : ι → ℝ) : ℝ :=
  normSqPi M (centered M f)

/-- Dirichlet energy `D(u) = ∑_e (b_e / 2) (u_j - u_i)^2` of a real function. -/
noncomputable def dirichlet (M : FiniteMarkovChain ι) (u : ι → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ i : ι, ∑ j : ι, traffic M i j * (u j - u i) ^ 2

/-- Dirichlet energy `D(z) = D(x) + D(y)` of a `ℂ ≅ ℝ^2`-valued function. -/
noncomputable def dirichletPair (M : FiniteMarkovChain ι) (z : ι → ℝ × ℝ) : ℝ :=
  dirichlet M (fun i => (z i).1) + dirichlet M (fun i => (z i).2)

/-- Generator matrix representation `L_{ij}`. -/
def genMatrix (M : FiniteMarkovChain ι) : Matrix ι ι ℝ :=
  fun i j => if i = j then -(∑ r : ι, M.k i r) else M.k i j

/-- Transition semigroup matrix `P_t = exp(t L)`. -/
noncomputable def semigroup (M : FiniteMarkovChain ι) (t : ℝ) : Matrix ι ι ℝ :=
  NormedSpace.exp (t • genMatrix M)

/-- Action of the transition semigroup `P_t` on a state function `u`. -/
noncomputable def semigroupApply (M : FiniteMarkovChain ι) (t : ℝ) (u : ι → ℝ) : ι → ℝ :=
  (semigroup M t).mulVec u

/-- Two-point stationary autocovariance `C(t) = ⟨g, P_t g⟩_π`. -/
noncomputable def autocov (M : FiniteMarkovChain ι) (f : ι → ℝ) (t : ℝ) : ℝ :=
  innerPi M (centered M f) (semigroupApply M t (centered M f))

/-- Counterclockwise `π/2` rotation `J(x, y) = (-y, x)` on `ℝ^2`. -/
def rotJ (z : ℝ × ℝ) : ℝ × ℝ :=
  (-z.2, z.1)

/-- Euclidean dot product on `ℝ^2`. -/
def dot2 (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.1 + u.2 * v.2

/-- Squared Euclidean norm on `ℝ^2`. -/
def normSq2 (u : ℝ × ℝ) : ℝ :=
  u.1 ^ 2 + u.2 ^ 2

/-- Resolvent relation `(iω - L) z = f`, i.e., `L z = ω J z - (f, 0)`. -/
def IsResolvent (M : FiniteMarkovChain ι) (ω : ℝ) (f : ι → ℝ) (z : ι → ℝ × ℝ) : Prop :=
  (∀ i, gen M (fun j => (z j).1) i = -ω * (z i).2 - f i) ∧
  (∀ i, gen M (fun j => (z j).2) i = ω * (z i).1)

/-- Two-sided PSD `S(ω) = 2 Re⟨g, (iω - L)^{-1} g⟩` evaluated from a resolvent solution `z`. -/
def psdOf (M : FiniteMarkovChain ι) (g : ι → ℝ) (z : ι → ℝ × ℝ) : ℝ :=
  2 * ∑ i : ι, M.pi i * (z i).1 * g i

/-- Dimensionless spectral peak `R = ω S(ω) / 2 = ω Re⟨g, (iω - L)^{-1} g⟩`. -/
def spectralPeakOf (M : FiniteMarkovChain ι) (ω : ℝ) (g : ι → ℝ) (z : ι → ℝ × ℝ) : ℝ :=
  ω * ∑ i : ι, M.pi i * (z i).1 * g i

end FiniteChainDefs

/-! ### Section 2.2: Constant `C_0` and Explicit Polar Vector Field `(Φ, H, q)` -/

/-- The constant `c = 2 / π`. -/
noncomputable def cConst : ℝ :=
  2 / Real.pi

/-- Objective function `u ↦ 2 (1 + 2u/π) cos u` defining `C_0` on `[0, π/2]`. -/
noncomputable def c0Func (u : ℝ) : ℝ :=
  2 * (1 + 2 * u / Real.pi) * Real.cos u

/-- Universal additive intercept constant `C_0 = max_{0 ≤ u ≤ π/2} 2(1 + 2u/π) cos u`. -/
noncomputable def C0 : ℝ :=
  sSup (c0Func '' Set.Icc 0 (Real.pi / 2))

/-- Smooth radial helper `ρ(r) = √(2 + r^2)`. -/
noncomputable def polarRho (r : ℝ) : ℝ :=
  Real.sqrt (2 + r ^ 2)

/-- Smooth radial helper `ψ(r) = 1 + √(2 + r^2)`. -/
noncomputable def polarPsi (r : ℝ) : ℝ :=
  1 + polarRho r

/-- Smooth radial helper `α(r) = r / ψ(r)`. -/
noncomputable def polarAlpha (r : ℝ) : ℝ :=
  r / polarPsi r

/-- Smooth radial helper `β(r) = (1 + 2 / ρ(r)) / ψ(r)`. -/
noncomputable def polarBeta (r : ℝ) : ℝ :=
  (1 + 2 / polarRho r) / polarPsi r

/-- Angular primitive `G(θ)` expressed directly in Cartesian coordinates `(x, y)` without branch cuts. -/
noncomputable def polarG (x y : ℝ) : ℝ :=
  if x = 0 then 0
  else (if 0 < x then (1 : ℝ) else -1) * y / Real.sqrt (x ^ 2 + y ^ 2) - cConst * Real.arctan (y / x)

/-- Angular profile `p(θ) = |cos θ|` in Cartesian coordinates `(x, y)`. -/
noncomputable def polarP (x y : ℝ) : ℝ :=
  if x = 0 then 0 else |x| / Real.sqrt (x ^ 2 + y ^ 2)

/-- Scalar potential `Φ(z) = 2 r α(r) G(θ) = (2 r^2 / ψ(r)) G(x, y)`. -/
noncomputable def polarPhi (z : ℝ × ℝ) : ℝ :=
  (2 * (z.1 ^ 2 + z.2 ^ 2) / polarPsi (Real.sqrt (z.1 ^ 2 + z.2 ^ 2))) * polarG z.1 z.2

/-- Globally Lipschitz polar vector field `H(z) = 2 α(r) (G e_r + p e_θ)`. -/
noncomputable def polarH (z : ℝ × ℝ) : ℝ × ℝ :=
  let r := Real.sqrt (z.1 ^ 2 + z.2 ^ 2)
  let s := 2 / polarPsi r
  let g := polarG z.1 z.2
  let p := polarP z.1 z.2
  (s * (g * z.1 - p * z.2), s * (g * z.2 + p * z.1))

/-- Residual field `q(z) = H(z) - ∇Φ(z) = 2 α(r) (-β(r) G e_r + c e_θ)`. -/
noncomputable def polarQ (z : ℝ × ℝ) : ℝ × ℝ :=
  let r := Real.sqrt (z.1 ^ 2 + z.2 ^ 2)
  let s := 2 / polarPsi r
  let b := polarBeta r
  let g := polarG z.1 z.2
  (s * (-b * g * z.1 - cConst * z.2), s * (-b * g * z.2 + cConst * z.1))

/-! ### Section 3: One-Period and Half-Window Witness Functionals -/

/-- Relative one-period return loss `η = 1 - C(T) / V`. -/
noncomputable def onePeriodEta (C : ℝ → ℝ) (V T : ℝ) : ℝ :=
  1 - C T / V

/-- Quadratic return-loss parameter `τ = 2η - η^2`. -/
def onePeriodTau (η : ℝ) : ℝ :=
  2 * η - η ^ 2

/-- Relative first-harmonic projection residual `δ`. -/
noncomputable def onePeriodDelta (C : ℝ → ℝ) (V ω T : ℝ) : ℝ :=
  1 - (2 / (V * T ^ 2)) *
    (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, Real.cos (ω * (t - s)) * C |t - s|)

/-- Endpoint sine integral `K_0 = -(4 / (V T)) ∫_0^T sin(ω t) C(t) dt`. -/
noncomputable def onePeriodK0 (C : ℝ → ℝ) (V ω T : ℝ) : ℝ :=
  -(4 / (V * T)) * (∫ t in (0 : ℝ)..T, Real.sin (ω * t) * C t)

/-- Overshoot penalty `β_clip = (15 π δ / (32 √2))^{2/5}`. -/
noncomputable def betaClip (δ : ℝ) : ℝ :=
  ((15 * Real.pi * δ) / (32 * Real.sqrt 2)) ^ ((2 : ℝ) / 5)

/-- Theorem 2(1): asymptotically exact clipped one-period witness right-hand side. -/
noncomputable def clippedWitnessRHS (C : ℝ → ℝ) (V ω : ℝ) : ℝ :=
  let T := 2 * Real.pi / ω
  let η := onePeriodEta C V T
  let δ := onePeriodDelta C V ω T
  let δ_tot := δ + 2 * η
  (2 * V / (T * η)) *
    (max 0 (ω * T * (1 - δ_tot - betaClip δ) - 2 * Real.sqrt η - η)) ^ 2

/-- Theorem 2(2): simple unclipped one-period witness right-hand side. -/
noncomputable def simpleWitnessRHS (C : ℝ → ℝ) (V ω : ℝ) : ℝ :=
  let T := 2 * Real.pi / ω
  let η := onePeriodEta C V T
  let δ := onePeriodDelta C V ω T
  let δ_tot := δ + 2 * η
  (Real.pi ^ 2 / 16) * (2 * V / (T * η)) *
    (max 0 (ω * T * (1 - δ_tot) - 2 * Real.sqrt η)) ^ 2

/-- Theorem 2(3): sharpened endpoint-signed unclipped one-period witness right-hand side. -/
noncomputable def improvedWitnessRHS (C : ℝ → ℝ) (V ω : ℝ) : ℝ :=
  let T := 2 * Real.pi / ω
  let η := onePeriodEta C V T
  let τ := onePeriodTau η
  let δ := onePeriodDelta C V ω T
  let K0 := onePeriodK0 C V ω T
  (Real.pi ^ 2 / 16) * (4 * V / (T * τ)) *
    (max 0 (ω * T * (1 - δ - τ) + K0 - Real.sqrt 2 * τ)) ^ 2

/-- Half-period return-loss parameter `η_- = 1 + C(U) / V`. -/
noncomputable def halfWindowEtaMinus (C : ℝ → ℝ) (V U : ℝ) : ℝ :=
  1 + C U / V

/-- Normalized correlation Gram matrix `Γ_{rs} = C(|λ_r - λ_s|) / V`. -/
noncomputable def halfWindowGamma (C : ℝ → ℝ) (V : ℝ) {m : ℕ} (lags : Fin m → ℝ)
    (r s : Fin m) : ℝ :=
  C |lags r - lags s| / V

/-- Half-window cosine projection entry `m_λ`. -/
noncomputable def halfWindowM (C : ℝ → ℝ) (V ω U : ℝ) (lam : ℝ) : ℝ :=
  (2 / (U * V)) * (∫ t in (0 : ℝ)..U, Real.cos (ω * t) * C (t + lam))

/-- Half-window sine-plus-endpoint projection entry `n_λ`. -/
noncomputable def halfWindowN (C : ℝ → ℝ) (V ω U : ℝ) (lam : ℝ) : ℝ :=
  -(2 / (U * V)) * (∫ t in (0 : ℝ)..U, Real.sin (ω * t) * C (t + lam)) +
    (1 / (ω * U)) * ((C (U + lam) + C lam) / V)

/-- Affine variational certificate `W(u_1, u_2)` of Proposition 3.1. -/
noncomputable def halfWindowW (C : ℝ → ℝ) (V ω : ℝ) {m : ℕ} (lags : Fin m → ℝ)
    (u1 u2 : Fin m → ℝ) : ℝ :=
  let U := Real.pi / ω
  let κU := 1 / (ω * U)
  let ηm := halfWindowEtaMinus C V U
  let Γ := halfWindowGamma C V lags
  let mv := fun r => halfWindowM C V ω U (lags r)
  let nv := fun r => halfWindowN C V ω U (lags r)
  2 * (∑ r, u1 r * mv r) - (∑ r, ∑ s, u1 r * Γ r s * u1 s) +
  2 * (∑ r, u2 r * nv r) - (∑ r, ∑ s, u2 r * Γ r s * u2 s) -
  2 * κU ^ 2 * ηm

/-- Proposition 3.1 half-window lower-bound expression for fixed vectors `(u_1, u_2)`. -/
noncomputable def halfWindowWitnessRHS (C : ℝ → ℝ) (V ω : ℝ) {m : ℕ} (lags : Fin m → ℝ)
    (u1 u2 : Fin m → ℝ) : ℝ :=
  let U := Real.pi / ω
  let ηm := halfWindowEtaMinus C V U
  let τm := onePeriodTau ηm
  (Real.pi ^ 2 / 16) * (ω ^ 2 * V * U / τm) * (max 0 (halfWindowW C V ω lags u1 u2)) ^ 2

/-- Pure damped cosine autocovariance `C(t) = V e^{-γ t} cos(ω t)`. -/
noncomputable def dampedCosine (V ω γ t : ℝ) : ℝ :=
  V * Real.exp (-γ * t) * Real.cos (ω * t)

/-! ### Section 4: Finite-Cost Pareto Frontier `F(s)` and Optimal Intercept `C_*` -/

/-- Irreducibility of a finite Markov jump chain: every pair of states communicates
via a finite path of strictly positive jump rates. -/
def IsIrreducible {ι : Type*} [Fintype ι] [DecidableEq ι] (M : FiniteMarkovChain ι) : Prop :=
  ∀ i j : ι, Relation.ReflTransGen (fun a b => 0 < M.k a b) i j

/-- Achievable spectral peaks `R = ω S(ω) / 2` over finite irreducible stationary
all-even Markov jump chains at normalized dissipation `σ / ω = s`. -/
def frontierSet (s : ℝ) : Set ℝ :=
  { R : ℝ | ∃ (N : ℕ) (M : FiniteMarkovChain (Fin N)) (f : Fin N → ℝ) (ω : ℝ)
      (z : Fin N → ℝ × ℝ),
      IsIrreducible M ∧ 0 < ω ∧ (∀ i, |f i| ≤ 1) ∧ entropyProd M / ω = s ∧
      IsResolvent M ω (centered M f) z ∧ R = spectralPeakOf M ω (centered M f) z }

/-- Finite-cost Pareto frontier `F(s) = sup_{σ/ω = s} ω S(ω) / 2`. -/
noncomputable def frontier (s : ℝ) : ℝ :=
  sSup (frontierSet s)

/-- Set of excess intercepts `R - (4 / π^2) (σ / ω)` over all finite irreducible chains,
readouts `f ∈ [-1, 1]`, and `ω > 0`. -/
def interceptSet : Set ℝ :=
  { c : ℝ | ∃ (N : ℕ) (M : FiniteMarkovChain (Fin N)) (f : Fin N → ℝ) (ω : ℝ)
      (z : Fin N → ℝ × ℝ),
      IsIrreducible M ∧ 0 < ω ∧ (∀ i, |f i| ≤ 1) ∧
      IsResolvent M ω (centered M f) z ∧
      c = spectralPeakOf M ω (centered M f) z - (4 / Real.pi ^ 2) * (entropyProd M / ω) }

/-- Optimal universal additive intercept `C_* = sup (ω S(ω) / 2 - (4 / π^2)(σ / ω))`. -/
noncomputable def optimalIntercept : ℝ :=
  sSup interceptSet

/-- Reversible equilibrium chain: detailed balance `flow M i j = flow M j i`. -/
def IsReversible {ι : Type*} [Fintype ι] [DecidableEq ι] (M : FiniteMarkovChain ι) : Prop :=
  ∀ i j, flow M i j = flow M j i

/-! ### Section 5: General Borel Extension (Theorem 3) and Continuum Binary Circle Diffusion -/

/-- Endpoint-reversal dominating flow representation for a single step `P_h` of a stationary
Markov process on `(Ω, μ)` with endpoint KL bound `D_KL(μ P_h ‖ (μ P_h)^⊤) ≤ h σ`. -/
structure BorelFlowStep (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    (Ph : (Ω → ℝ) → (Ω → ℝ)) (h σ : ℝ) where
  Λ : Measure (Ω × Ω)
  hΛ_fin : IsFiniteMeasure Λ
  aPos : Ω × Ω → ℝ
  aNeg : Ω × Ω → ℝ
  haPos_meas : Measurable aPos
  haNeg_meas : Measurable aNeg
  haPos_nonneg : ∀ p, 0 ≤ aPos p
  haNeg_nonneg : ∀ p, 0 ≤ aNeg p
  ha_swap : ∀ φ : Ω × Ω → ℝ, Integrable φ Λ → ∫ p, φ (p.2, p.1) ∂Λ = ∫ p, φ p ∂Λ
  ha_neg_eq : ∀ p, aNeg p = aPos (p.2, p.1)
  ha_pos_iff : ∀ᵐ p ∂Λ, 0 < aPos p ↔ 0 < aNeg p
  h_int_aPos : Integrable aPos Λ
  h_marg_fst : ∀ φ : Ω → ℝ, Measurable φ → (∃ B, ∀ x, |φ x| ≤ B) →
    ∫ p, aPos p * φ p.1 ∂Λ = ∫ x, φ x ∂μ
  h_marg_snd : ∀ φ : Ω → ℝ, Measurable φ → (∃ B, ∀ x, |φ x| ≤ B) →
    ∫ p, aPos p * φ p.2 ∂Λ = ∫ x, φ x ∂μ
  h_action : ∀ u v : Ω → ℝ, Measurable u → Measurable v →
    (∃ B, ∀ x, |u x| ≤ B) → (∃ B, ∀ x, |v x| ≤ B) →
    ∫ x, u x * Ph v x ∂μ = ∫ p, aPos p * u p.1 * v p.2 ∂Λ
  h_kl_int : Integrable (fun p => (aPos p - aNeg p) * Real.log (aPos p / aNeg p)) Λ
  h_kl_bound : (1 / 2 : ℝ) * ∫ p, (aPos p - aNeg p) * Real.log (aPos p / aNeg p) ∂Λ ≤ h * σ

/-- Stationary Markov transition semigroup on a measurable probability space `(Ω, μ)` with
bounded measurable readout `f ∈ [-1, 1]`, continuous autocovariance `C(t)`, and endpoint KL
bound `≤ h_n σ` along a sequence `h_n ↓ 0`. -/
structure BorelMarkovProcess (Ω : Type*) [MeasurableSpace Ω] where
  μ : Measure Ω
  hμ_prob : IsProbabilityMeasure μ
  P : ℝ → (Ω → ℝ) → (Ω → ℝ)
  hP_meas : ∀ t ≥ 0, ∀ u : Ω → ℝ, Measurable u → (∃ B, ∀ x, |u x| ≤ B) → Measurable (P t u)
  hP_bound : ∀ t ≥ 0, ∀ (u : Ω → ℝ) (B : ℝ), (∀ x, |u x| ≤ B) → ∀ x, |P t u x| ≤ B
  hP_zero : ∀ u, P 0 u = u
  hP_add : ∀ s ≥ 0, ∀ t ≥ 0, ∀ u : Ω → ℝ, Measurable u → (∃ B, ∀ x, |u x| ≤ B) →
    P (s + t) u = P s (P t u)
  hP_linear_add : ∀ t ≥ 0, ∀ u v : Ω → ℝ,
    Measurable u → (∃ B, ∀ x, |u x| ≤ B) →
    Measurable v → (∃ B, ∀ x, |v x| ≤ B) →
    P t (fun x => u x + v x) = fun x => P t u x + P t v x
  hP_linear_smul : ∀ t ≥ 0, ∀ (c : ℝ) (u : Ω → ℝ),
    Measurable u → (∃ B, ∀ x, |u x| ≤ B) →
    P t (fun x => c * u x) = fun x => c * P t u x
  hP_const : ∀ t ≥ 0, ∀ c : ℝ, P t (fun _ => c) = fun _ => c
  hP_stat : ∀ t ≥ 0, ∀ u : Ω → ℝ, Measurable u → (∃ B, ∀ x, |u x| ≤ B) →
    ∫ x, P t u x ∂μ = ∫ x, u x ∂μ
  f : Ω → ℝ
  hf_meas : Measurable f
  hf_bound : ∀ x, |f x| ≤ 1
  hC_cont : ContinuousOn (fun t => ∫ x, (f x - ∫ y, f y ∂μ) * P t (fun y => f y - ∫ z, f z ∂μ) x ∂μ)
    (Set.Ici 0)
  σ : ℝ
  hσ_nonneg : 0 ≤ σ
  hSeq : ℕ → ℝ
  hh_pos : ∀ n, 0 < hSeq n
  hh_tendsto : Filter.Tendsto hSeq Filter.atTop (nhds 0)
  flowStep : ∀ n, BorelFlowStep Ω μ (P (hSeq n)) (hSeq n) σ

/-- Centered readout `g = f - ∫ f dμ` of a `BorelMarkovProcess`. -/
noncomputable def borelCentered {Ω : Type*} [MeasurableSpace Ω] (B : BorelMarkovProcess Ω)
    (x : Ω) : ℝ :=
  B.f x - ∫ y, B.f y ∂B.μ

/-- Autocovariance `C(t) = ∫ g (P_t g) dμ` of a `BorelMarkovProcess`. -/
noncomputable def borelAutocov {Ω : Type*} [MeasurableSpace Ω] (B : BorelMarkovProcess Ω)
    (t : ℝ) : ℝ :=
  ∫ x, borelCentered B x * B.P t (borelCentered B) x ∂B.μ

/-- Poissonized autocovariance `C_{h,ε}(t) = e^{-ε t} ∑_{k=0}^∞ e^{-t/h} ((t/h)^k / k!) C(k h)`. -/
noncomputable def poissonizedAutocov (C : ℝ → ℝ) (h ε t : ℝ) : ℝ :=
  Real.exp (-ε * t) * ∑' k : ℕ, Real.exp (-t / h) * ((t / h) ^ k / (k.factorial : ℝ)) * C (k * h)

/-- Single odd-harmonic term (`k = 2n + 1`) in the continuum binary circle diffusion PSD (`eq:circle_psd`). -/
noncomputable def circleDiffusionPSDTerm (ω γ ν : ℝ) (n : ℤ) : ℝ :=
  let k : ℝ := (2 * n + 1 : ℤ)
  (4 / (Real.pi ^ 2 * k ^ 2)) * (2 * γ * k ^ 2 / ((ν - k * ω) ^ 2 + γ ^ 2 * k ^ 4))

/-- Exact continuum binary circle diffusion two-sided PSD `S(ν)` (`eq:circle_psd`). -/
noncomputable def circleDiffusionPSD (ω γ ν : ℝ) : ℝ :=
  ∑' n : ℤ, circleDiffusionPSDTerm ω γ ν n

/-- Exact continuum binary circle diffusion autocovariance `C(t)` for `f(θ) = sgn(cos θ)`. -/
noncomputable def circleDiffusionAutocov (ω γ t : ℝ) : ℝ :=
  ∑' n : ℤ,
    let k : ℝ := (2 * n + 1 : ℤ)
    (4 / (Real.pi ^ 2 * k ^ 2)) * Real.exp (-γ * k ^ 2 * t) * Real.cos (k * ω * t)

/-! ### Section 6: Equilibrium Scope Examples (Theorem 4) -/

/-- Exact autocovariance `C(t) = (1/2) e^{-γ t} cos(ω t)` of the thermally reset harmonic oscillator. -/
noncomputable def resetOscAutocov (ω γ t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-γ * t) * Real.cos (ω * t)

/-- Exact standardized-position correlation `r_in(t)` of the underdamped Langevin oscillator. -/
noncomputable def inertialCorr (ω γ t : ℝ) : ℝ :=
  Real.exp (-γ * t) * (Real.cos (ω * t) + (γ / ω) * Real.sin (ω * t))

/-- Exact autocovariance `C(t) = e^{-κ_0^2} sinh(κ_0^2 r_in(t))` of `sin(κ_0 X)` in the inertial oscillator. -/
noncomputable def inertialAutocov (ω γ κ0 t : ℝ) : ℝ :=
  Real.exp (-(κ0 ^ 2)) * Real.sinh (κ0 ^ 2 * inertialCorr ω γ t)

/-- Pauli `X` matrix. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

/-- Pauli `Y` matrix. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I; Complex.I, 0]

/-- Pauli `Z` matrix. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

/-- Diagonal thermal qubit state `τ_th = diag(p_0, p_1)`. -/
def qubitThermal (p0 p1 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(p0 : ℂ), 0; 0, (p1 : ℂ)]

/-- Equilibrium thermal-reset qubit GKLS generator `ℒ(ρ) = -i [(ω/2) Z, ρ] + γ (τ_th tr(ρ) - ρ)`. -/
noncomputable def qubitGKLS (ω γ p0 p1 : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let H : Matrix (Fin 2) (Fin 2) ℂ := ((ω / 2 : ℝ) : ℂ) • pauliZ
  let τ : Matrix (Fin 2) (Fin 2) ℂ := qubitThermal p0 p1
  (-Complex.I) • (H * ρ - ρ * H) + (γ : ℂ) • (Matrix.trace ρ • τ - ρ)

/-- Adjoint Heisenberg generator `ℒ^*(A) = i [(ω/2) Z, A] + γ (tr(τ_th A) I - A)`. -/
noncomputable def qubitGKLSAdj (ω γ p0 p1 : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let H : Matrix (Fin 2) (Fin 2) ℂ := ((ω / 2 : ℝ) : ℂ) • pauliZ
  let τ : Matrix (Fin 2) (Fin 2) ℂ := qubitThermal p0 p1
  Complex.I • (H * A - A * H) + (γ : ℂ) • (Matrix.trace (τ * A) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A)

/-- Explicit Heisenberg-picture time evolution of Pauli `X`: `e^{-γ t} (cos(ω t) X - sin(ω t) Y)`. -/
noncomputable def qubitPauliXEvol (ω γ t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.exp (-γ * t) * Real.cos (ω * t) : ℝ) : ℂ) • pauliX -
  ((Real.exp (-γ * t) * Real.sin (ω * t) : ℝ) : ℂ) • pauliY

/-- Symmetrized quantum two-time correlation `(1/2) Re Tr(τ_th (X A(t) + A(t) X))`. -/
noncomputable def qubitSymCorr (p0 p1 : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (1 / 2 : ℝ) * (Matrix.trace (qubitThermal p0 p1 * (pauliX * A + A * pauliX))).re

end ClockBounds
