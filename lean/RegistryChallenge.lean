/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Sharp thermodynamic cost of a spectral peak

Theorem 1 and Corollary 4.1 for finite, stationary, irreducible
continuous-time jump chains. State variables are even under time
reversal. The spectrum is the ordinary cosine integral of the
centered covariance. No short-time derivative is subtracted.
-/

@[expose] public section
namespace ClockPeak

open scoped BigOperators Matrix
open MeasureTheory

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

/-- Oriented net probability current `j_{ij} = a_{ij} - a_{ji}`. -/
def current (M : FiniteMarkovChain ι) (i j : ι) : ℝ :=
  flow M i j - flow M j i

/-- Stationary entropy production rate `σ = ∑_e j_e ln(a_{ij} / a_{ji})`. -/
noncomputable def entropyProd (M : FiniteMarkovChain ι) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, current M i j * Real.log (flow M i j / flow M j i)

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

/-- Two-sided power spectral density at angular frequency ω. -/
noncomputable def spectrum (M : FiniteMarkovChain ι) (f : ι → ℝ) (ω : ℝ) : ℝ :=
  2 * ∫ t in Set.Ioi (0 : ℝ), autocov M f t * Real.cos (ω * t)

end FiniteChainDefs

/-- Irreducibility of a finite Markov jump chain: every pair of states communicates
via a finite path of strictly positive jump rates. -/
def IsIrreducible {ι : Type*} [Fintype ι] [DecidableEq ι] (M : FiniteMarkovChain ι) : Prop :=
  ∀ i j : ι, Relation.ReflTransGen (fun a b => 0 < M.k a b) i j

/-- Objective function `u ↦ 2 (1 + 2u/π) cos u` defining `C_0` on `[0, π/2]`. -/
noncomputable def c0Func (u : ℝ) : ℝ :=
  2 * (1 + 2 * u / Real.pi) * Real.cos u

/-- Universal additive intercept constant `C_0 = max_{0 ≤ u ≤ π/2} 2(1 + 2u/π) cos u`. -/
noncomputable def C0 : ℝ :=
  sSup (c0Func '' Set.Icc 0 (Real.pi / 2))

/-- A finite-cost bound with its explicit additive constant, and the
optimal large-peak coefficient at every prescribed positive variance.
The same normalization of the ordinary spectrum is used on both sides. -/
theorem sharp_cost (ω : ℝ) (hω : 0 < ω) :
    IsGreatest (c0Func '' Set.Icc 0 (Real.pi / 2)) C0 ∧
    2.316921 < C0 ∧ C0 < 2.316922 ∧
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (M : FiniteMarkovChain ι),
      IsIrreducible M → ∀ f : ι → ℝ, (∀ i, |f i| ≤ 1) →
        IntegrableOn (autocov M f) (Set.Ioi 0) ∧
        0 ≤ spectrum M f ω ∧
        ω * spectrum M f ω / 2 ≤ (4 / Real.pi ^ 2) * (entropyProd M / ω) + C0 ∧
        (Real.pi ^ 2 / 8) * ω ^ 2 * (spectrum M f ω - 2 * C0 / ω) ≤ entropyProd M) ∧
    ∀ V ε B : ℝ, 0 < V → V ≤ 1 → 0 < ε →
      ∃ (N : ℕ) (M : FiniteMarkovChain (Fin N)) (f : Fin N → ℝ),
        IsIrreducible M ∧ (∀ i, |f i| ≤ 1) ∧ variance M f = V ∧
        0 < spectrum M f ω ∧ B < spectrum M f ω ∧
        |entropyProd M / (ω ^ 2 * spectrum M f ω) - Real.pi ^ 2 / 8| < ε := by
  sorry

end ClockPeak
