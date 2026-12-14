/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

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

end ClockPeak
end

/-! ## Finite jump-chain estimates

The auxiliary definitions and proofs in this section are adapted
from the supporting ClockBounds library, specifically Defs.Core,
Foundations.MarkovBasic, PSD.ConstantC0, PSD.PolarField, PSD.Theorem1
and Frontier.RingsAndFrontier. The comparison has no dependency on
the modules of that library. -/
namespace ClockPeak
open scoped Matrix
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unordered-edge traffic `b_{ij} = a_{ij} + a_{ji}`. -/
def traffic (M : FiniteMarkovChain ι) (i j : ι) : ℝ :=
  flow M i j + flow M j i

/-- Backward Markov generator `(L u)_i = ∑_j k_{ij} (u_j - u_i)`. -/
def gen (M : FiniteMarkovChain ι) (u : ι → ℝ) (i : ι) : ℝ :=
  ∑ j : ι, M.k i j * (u j - u i)

/-- Symmetric part `L_s = (L + L^*)/2` in `L^2(π)`. -/
noncomputable def genSym (M : FiniteMarkovChain ι) (u : ι → ℝ) (i : ι) : ℝ :=
  (1 / (2 * M.pi i)) * ∑ j : ι, traffic M i j * (u j - u i)

/-- Skew-adjoint part `A = (L - L^*)/2` in `L^2(π)`. -/
noncomputable def genSkew (M : FiniteMarkovChain ι) (u : ι → ℝ) (i : ι) : ℝ :=
  (1 / (2 * M.pi i)) * ∑ j : ι, current M i j * (u j - u i)

/-- Dirichlet energy `D(u) = ∑_e (b_e / 2) (u_j - u_i)^2` of a real function. -/
noncomputable def dirichlet (M : FiniteMarkovChain ι) (u : ι → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ i : ι, ∑ j : ι, traffic M i j * (u j - u i) ^ 2

/-- Dirichlet energy `D(z) = D(x) + D(y)` of a `ℂ ≅ ℝ^2`-valued function. -/
noncomputable def dirichletPair (M : FiniteMarkovChain ι) (z : ι → ℝ × ℝ) : ℝ :=
  dirichlet M (fun i => (z i).1) + dirichlet M (fun i => (z i).2)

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

end

/-- The constant `c = 2 / π`. -/
noncomputable def cConst : ℝ :=
  2 / Real.pi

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


end ClockPeak

namespace ClockPeak

open scoped BigOperators Matrix
open MeasureTheory Filter

section BasicAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (M : FiniteMarkovChain ι)

lemma flow_nonneg (i j : ι) : 0 ≤ flow M i j :=
  mul_nonneg (le_of_lt (M.hpi_pos i)) (M.hk_nonneg i j)

lemma flow_pos_iff (i j : ι) : 0 < flow M i j ↔ 0 < flow M j i := by
  unfold flow
  constructor <;> intro h
  · have hk : 0 < M.k i j := pos_of_mul_pos_right h (le_of_lt (M.hpi_pos i))
    exact mul_pos (M.hpi_pos j) ((M.hk_rev_supp i j).mp hk)
  · have hk : 0 < M.k j i := pos_of_mul_pos_right h (le_of_lt (M.hpi_pos j))
    exact mul_pos (M.hpi_pos i) ((M.hk_rev_supp i j).mpr hk)

lemma traffic_nonneg (i j : ι) : 0 ≤ traffic M i j :=
  add_nonneg (flow_nonneg M i j) (flow_nonneg M j i)

lemma current_antisymm (i j : ι) : current M j i = -current M i j := by
  unfold current; ring

lemma flow_eq_zero_of_traffic_eq_zero {i j : ι} (h : traffic M i j = 0) :
    flow M i j = 0 ∧ flow M j i = 0 := by
  have h1 := flow_nonneg M i j
  have h2 := flow_nonneg M j i
  unfold traffic at h
  exact ⟨by linarith, by linarith⟩

lemma flow_pos_of_traffic_pos {i j : ι} (h : 0 < traffic M i j) :
    0 < flow M i j ∧ 0 < flow M j i := by
  unfold traffic at h
  by_cases hi : 0 < flow M i j
  · exact ⟨hi, (flow_pos_iff M i j).mp hi⟩
  · have hi0 : flow M i j = 0 := le_antisymm (not_lt.mp hi) (flow_nonneg M i j)
    have hj : 0 < flow M j i := by linarith
    exact ⟨(flow_pos_iff M i j).mpr hj, hj⟩

lemma sum_current_eq_zero (i : ι) : ∑ j : ι, current M i j = 0 := by
  simp only [current, flow, Finset.sum_sub_distrib]
  linarith [M.hstat i]

lemma sum_flow_mul_swap (g : ι → ℝ) :
    ∑ i : ι, ∑ j : ι, flow M i j * g j = ∑ i : ι, ∑ j : ι, flow M i j * g i := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  congr 1
  simpa [flow] using (M.hstat i).symm

lemma sum_pi_gen_eq_zero (u : ι → ℝ) : ∑ i : ι, M.pi i * gen M u i = 0 := by
  have h1 : ∀ i, M.pi i * gen M u i = ∑ j : ι, (flow M i j * u j - flow M i j * u i) := by
    intro i
    simp only [gen, flow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h1, Finset.sum_sub_distrib]
  linarith [sum_flow_mul_swap M u]

lemma gen_const (c : ℝ) : gen M (fun _ => c) = fun _ => 0 := by
  ext i; simp [gen]

lemma gen_add (u v : ι → ℝ) : gen M (fun i => u i + v i) = fun i => gen M u i + gen M v i := by
  ext i
  simp only [gen, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma gen_smul (c : ℝ) (u : ι → ℝ) : gen M (fun i => c * u i) = fun i => c * gen M u i := by
  ext i
  simp only [gen, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma genMatrix_mulVec (u : ι → ℝ) : (genMatrix M).mulVec u = gen M u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, genMatrix, gen]
  have hsum : ∑ j : ι, (if i = j then -(∑ r : ι, M.k i r) else M.k i j) * u j =
      -(∑ r : ι, M.k i r) * u i + ∑ j ∈ Finset.univ.erase i, M.k i j * u j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [hne]
  rw [hsum]
  have hdiag : ∑ j : ι, M.k i j * u j = ∑ j ∈ Finset.univ.erase i, M.k i j * u j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), M.hk_diag i, zero_mul, zero_add]
  have hsub : ∑ j : ι, M.k i j * (u j - u i) =
      (∑ j : ι, M.k i j * u j) - (∑ r : ι, M.k i r) * u i := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  linarith

lemma dirichlet_nonneg (u : ι → ℝ) : 0 ≤ dirichlet M u := by
  unfold dirichlet
  apply mul_nonneg (by norm_num)
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (traffic_nonneg M i j) (sq_nonneg _)

lemma dirichletPair_nonneg (z : ι → ℝ × ℝ) : 0 ≤ dirichletPair M z :=
  add_nonneg (dirichlet_nonneg M _) (dirichlet_nonneg M _)

lemma dirichlet_eq_neg_inner (u : ι → ℝ) : dirichlet M u = -innerPi M u (gen M u) := by
  have hswap : ∑ i : ι, ∑ j : ι, flow M j i * (u j - u i) ^ 2 =
      ∑ i : ι, ∑ j : ι, flow M i j * (u j - u i) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hD : dirichlet M u = (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, flow M i j * (u j - u i) ^ 2 := by
    unfold dirichlet traffic
    simp_rw [add_mul, Finset.sum_add_distrib]
    linarith [hswap]
  rw [hD]
  have hexp : ∑ i : ι, ∑ j : ι, flow M i j * (u j - u i) ^ 2 =
      (∑ i : ι, ∑ j : ι, flow M i j * (u j) ^ 2) -
      2 * (∑ i : ι, ∑ j : ι, flow M i j * u i * u j) +
      (∑ i : ι, ∑ j : ι, flow M i j * (u i) ^ 2) := by
    simp_rw [show ∀ i j, flow M i j * (u j - u i) ^ 2 =
      flow M i j * (u j) ^ 2 - 2 * (flow M i j * u i * u j) + flow M i j * (u i) ^ 2 by
      intro i j; ring]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp, sum_flow_mul_swap M (fun k => (u k) ^ 2)]
  have hinner : innerPi M u (gen M u) =
      (∑ i : ι, ∑ j : ι, flow M i j * u i * u j) -
      (∑ i : ι, ∑ j : ι, flow M i j * (u i) ^ 2) := by
    unfold innerPi gen flow
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  linarith

lemma gen_eq_zero_of_dirichlet_eq_zero {u : ι → ℝ} (h : dirichlet M u = 0) :
    gen M u = fun _ => 0 := by
  have hsum0 : ∑ i : ι, ∑ j : ι, traffic M i j * (u j - u i) ^ 2 = 0 := by
    unfold dirichlet at h; linarith
  have hterm : ∀ i j, traffic M i j * (u j - u i) ^ 2 = 0 := by
    intro i j
    have hnonneg : ∀ a ∈ (Finset.univ : Finset ι),
        0 ≤ ∑ b : ι, traffic M a b * (u b - u a) ^ 2 := fun a _ =>
      Finset.sum_nonneg fun b _ => mul_nonneg (traffic_nonneg M a b) (sq_nonneg _)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 i (Finset.mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
      mul_nonneg (traffic_nonneg M i b) (sq_nonneg _)).mp hi j (Finset.mem_univ j)
  ext i
  unfold gen
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hk : M.k i j = 0
  · simp [hk]
  · have hkpos : 0 < M.k i j := lt_of_le_of_ne (M.hk_nonneg i j) (Ne.symm hk)
    have hbpos : 0 < traffic M i j := by
      unfold traffic
      have hf1 : 0 < flow M i j := mul_pos (M.hpi_pos i) hkpos
      linarith [flow_nonneg M j i]
    have hsq : (u j - u i) ^ 2 = 0 := (mul_eq_zero.mp (hterm i j)).resolve_left (ne_of_gt hbpos)
    have hdiff : u j - u i = 0 := sq_eq_zero_iff.mp hsq
    simp [hdiff]

lemma log_ineq_quad_ge_one {t : ℝ} (ht : 1 ≤ t) :
    2 * (t - 1) ≤ (t + 1) * Real.log t := by
  let g : ℝ → ℝ := fun x => (x + 1) * Real.log x - 2 * (x - 1)
  let dg : ℝ → ℝ := fun x => Real.log x + 1 / x - 1
  have hdg_nonneg : ∀ x ∈ Set.Ici (1 : ℝ), 0 ≤ dg x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hderiv_dg : ∀ y ∈ Set.Ici (1 : ℝ), HasDerivAt dg (1 / y - 1 / y ^ 2) y := by
      intro y hy
      have hy0 : y ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hy)
      have h1 : HasDerivAt (fun z => Real.log z) y⁻¹ y := Real.hasDerivAt_log hy0
      have h2 : HasDerivAt (fun z : ℝ => 1 / z) (-(y ^ 2)⁻¹) y := by
        simpa [one_div] using (hasDerivAt_inv hy0)
      have h3 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 y := hasDerivAt_const y 1
      convert (h1.add h2).sub h3 using 1
      field_simp [hy0]; ring
    have hmono_dg : MonotoneOn dg (Set.Ici 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
      · exact fun y hy => (hderiv_dg y hy).continuousAt.continuousWithinAt
      · exact fun y hy => (hderiv_dg y (interior_subset hy)).differentiableAt.differentiableWithinAt
      · intro y hy
        have hy1 : 1 ≤ y := interior_subset hy
        have hypos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
        rw [(hderiv_dg y hy1).deriv]
        have : 1 / y - 1 / y ^ 2 = (y - 1) / y ^ 2 := by field_simp [ne_of_gt hypos]
        rw [this]
        exact div_nonneg (by linarith) (sq_nonneg y)
    have h0 : dg 1 = 0 := by simp [dg]
    linarith [hmono_dg (Set.mem_Ici.mpr le_rfl) hx hx]
  have hderiv_g : ∀ y ∈ Set.Ici (1 : ℝ), HasDerivAt g (dg y) y := by
    intro y hy
    have hy0 : y ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hy)
    have h1 : HasDerivAt (fun z : ℝ => z + 1) 1 y := (hasDerivAt_id y).add_const 1
    have h2 : HasDerivAt Real.log y⁻¹ y := Real.hasDerivAt_log hy0
    have h3 : HasDerivAt (fun z : ℝ => 2 * (z - 1)) 2 y := by
      simpa using ((hasDerivAt_id y).sub_const 1).const_mul 2
    convert (h1.mul h2).sub h3 using 1
    simp only [dg]; field_simp [hy0]; ring
  have hmono_g : MonotoneOn g (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · exact fun y hy => (hderiv_g y hy).continuousAt.continuousWithinAt
    · exact fun y hy => (hderiv_g y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy1 : 1 ≤ y := interior_subset hy
      rw [(hderiv_g y hy1).deriv]
      exact hdg_nonneg y hy1
  have hg1 : g 1 = 0 := by simp [g]
  have hgt : g 1 ≤ g t := hmono_g (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [g, hg1] at hgt
  linarith

lemma log_ineq_quad {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * (a - b) ^ 2 / (a + b) ≤ (a - b) * Real.log (a / b) := by
  wlog hba : b ≤ a generalizing a b
  · have hab : a ≤ b := le_of_not_ge hba
    have h := this hb ha hab
    have h1 : 2 * (b - a) ^ 2 / (b + a) = 2 * (a - b) ^ 2 / (a + b) := by ring
    have h2 : (b - a) * Real.log (b / a) = (a - b) * Real.log (a / b) := by
      rw [show b / a = (a / b)⁻¹ by field_simp [ne_of_gt ha, ne_of_gt hb], Real.log_inv]
      ring
    linarith
  have ht : 1 ≤ a / b := (one_le_div hb).mpr hba
  have h1 := log_ineq_quad_ge_one ht
  have hab_pos : 0 < a + b := by linarith
  have hnum : 0 ≤ (a - b) / (a + b) := div_nonneg (by linarith) (le_of_lt hab_pos)
  have h2 : (a / b + 1) * Real.log (a / b) * (b * ((a - b) / (a + b))) =
      (a - b) * Real.log (a / b) := by
    field_simp [ne_of_gt hb, ne_of_gt hab_pos]
  have h3 : 2 * (a / b - 1) * (b * ((a - b) / (a + b))) =
      2 * (a - b) ^ 2 / (a + b) := by
    field_simp [ne_of_gt hb, ne_of_gt hab_pos]
  have hmul : 2 * (a / b - 1) * (b * ((a - b) / (a + b))) ≤
      (a / b + 1) * Real.log (a / b) * (b * ((a - b) / (a + b))) :=
    mul_le_mul_of_nonneg_right h1 (mul_nonneg (le_of_lt hb) hnum)
  linarith

/-- The linear operator `T(x, y) = (-L x - ω y, -L y + ω x)` whose inverse is `(iω - L)^{-1}`. -/
def resolventOp (ω : ℝ) : (ι → ℝ × ℝ) →ₗ[ℝ] (ι → ℝ × ℝ) where
  toFun z i := (-gen M (fun j => (z j).1) i - ω * (z i).2,
                -gen M (fun j => (z j).2) i + ω * (z i).1)
  map_add' z w := by
    ext i
    · simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, gen_add]; ring
    · simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, gen_add]; ring
  map_smul' c z := by
    ext i
    · simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply,
        gen_smul]; ring
    · simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply,
        gen_smul]; ring

lemma isResolvent_iff_resolventOp (ω : ℝ) (f : ι → ℝ) (z : ι → ℝ × ℝ) :
    IsResolvent M ω f z ↔ resolventOp M ω z = fun i => (f i, 0) := by
  constructor
  · rintro ⟨h1, h2⟩
    ext i
    · simp only [resolventOp, LinearMap.coe_mk, AddHom.coe_mk, h1 i]; ring
    · simp only [resolventOp, LinearMap.coe_mk, AddHom.coe_mk, h2 i]; ring
  · intro h
    constructor
    · intro i
      have hi := congr_arg (fun w => (w i).1) h
      simp only [resolventOp, LinearMap.coe_mk, AddHom.coe_mk] at hi
      linarith
    · intro i
      have hi := congr_arg (fun w => (w i).2) h
      simp only [resolventOp, LinearMap.coe_mk, AddHom.coe_mk] at hi
      linarith

lemma resolventOp_injective {ω : ℝ} (hω : 0 < ω) :
    Function.Injective (resolventOp M ω) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have h1 : ∀ i, -gen M (fun j => (z j).1) i = ω * (z i).2 := by
    intro i
    have hi := congr_arg (fun w => (w i).1) hz
    simp only [resolventOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Prod.fst_zero] at hi
    linarith
  have h2 : ∀ i, -gen M (fun j => (z j).2) i = -ω * (z i).1 := by
    intro i
    have hi := congr_arg (fun w => (w i).2) hz
    simp only [resolventOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Prod.snd_zero] at hi
    linarith
  have hD : dirichletPair M z = 0 := by
    unfold dirichletPair
    rw [dirichlet_eq_neg_inner, dirichlet_eq_neg_inner]
    unfold innerPi
    rw [← neg_add, ← Finset.sum_add_distrib]
    have : ∑ i : ι, (M.pi i * (z i).1 * gen M (fun j => (z j).1) i +
        M.pi i * (z i).2 * gen M (fun j => (z j).2) i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi1 : gen M (fun j => (z j).1) i = -ω * (z i).2 := by linarith [h1 i]
      have hi2 : gen M (fun j => (z j).2) i = ω * (z i).1 := by linarith [h2 i]
      rw [hi1, hi2]; ring
    linarith
  have hD1 : dirichlet M (fun j => (z j).1) = 0 := by
    unfold dirichletPair at hD
    linarith [dirichlet_nonneg M (fun j => (z j).1), dirichlet_nonneg M (fun j => (z j).2)]
  have hD2 : dirichlet M (fun j => (z j).2) = 0 := by
    unfold dirichletPair at hD
    linarith [dirichlet_nonneg M (fun j => (z j).1), dirichlet_nonneg M (fun j => (z j).2)]
  have hg1 := gen_eq_zero_of_dirichlet_eq_zero M hD1
  have hg2 := gen_eq_zero_of_dirichlet_eq_zero M hD2
  ext i
  · have hi2 := h2 i
    rw [hg2] at hi2
    simp only [Pi.zero_apply, Prod.fst_zero, neg_zero] at hi2 ⊢
    nlinarith
  · have hi1 := h1 i
    rw [hg1] at hi1
    simp only [Pi.zero_apply, Prod.snd_zero, neg_zero] at hi1 ⊢
    nlinarith

lemma resolvent_exists_unique {ω : ℝ} (hω : 0 < ω) (f : ι → ℝ) :
    ∃! z : ι → ℝ × ℝ, IsResolvent M ω f z := by
  have hinj := resolventOp_injective M hω
  have hsurj : Function.Surjective (resolventOp M ω) :=
    LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨z, hz⟩ := hsurj (fun i => (f i, 0))
  refine ⟨z, (isResolvent_iff_resolventOp M ω f z).mpr hz, fun z' hz' => ?_⟩
  exact hinj (((isResolvent_iff_resolventOp M ω f z').mp hz').trans hz.symm)

lemma resolvent_shift_and_dirichlet {ω : ℝ} (hω : 0 < ω) (f : ι → ℝ)
    {zf zg : ι → ℝ × ℝ} (hzf : IsResolvent M ω f zf)
    (hzg : IsResolvent M ω (centered M f) zg) :
    (∀ i, (zg i).1 = (zf i).1) ∧
    spectralPeakOf M ω (centered M f) zg = spectralPeakOf M ω f zf ∧
    spectralPeakOf M ω (centered M f) zg = ω * dirichletPair M zg := by
  let zShift : ι → ℝ × ℝ := fun i => ((zf i).1, (zf i).2 + expPi M f / ω)
  have hShift : IsResolvent M ω (centered M f) zShift := by
    constructor
    · intro i
      simp only [zShift, centered]
      have h1 := hzf.1 i
      have hω0 : ω ≠ 0 := ne_of_gt hω
      field_simp [hω0] at h1 ⊢
      linarith
    · intro i
      simp only [zShift]
      have hadd := gen_add M (fun j => (zf j).2) (fun _ => expPi M f / ω)
      have hc := gen_const M (expPi M f / ω)
      have h2 := hzf.2 i
      have := congr_fun hadd i
      rw [hc] at this
      simpa using this.trans (by simpa using h2)
  have huniq := (resolvent_exists_unique M hω (centered M f)).unique hzg hShift
  have hx_eq : ∀ i, (zg i).1 = (zf i).1 := fun i => by rw [huniq]
  have hmean_x : ∑ i : ι, M.pi i * (zf i).1 = 0 := by
    have hsum := sum_pi_gen_eq_zero M (fun j => (zf j).2)
    have h2 : ∑ i : ι, M.pi i * gen M (fun j => (zf j).2) i =
        ω * ∑ i : ι, M.pi i * (zf i).1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hzf.2 i]; ring
    have hω0 : ω ≠ 0 := ne_of_gt hω
    nlinarith
  have hpeak_eq : spectralPeakOf M ω (centered M f) zg = spectralPeakOf M ω f zf := by
    unfold spectralPeakOf centered
    congr 1
    simp_rw [hx_eq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmean_x, zero_mul, sub_zero]
  have hD_eq : spectralPeakOf M ω (centered M f) zg = ω * dirichletPair M zg := by
    unfold dirichletPair spectralPeakOf
    rw [dirichlet_eq_neg_inner, dirichlet_eq_neg_inner]
    unfold innerPi
    have hsum : -(∑ i : ι, M.pi i * (zg i).1 * gen M (fun j => (zg j).1) i) +
        -(∑ i : ι, M.pi i * (zg i).2 * gen M (fun j => (zg j).2) i) =
        ∑ i : ι, M.pi i * (zg i).1 * centered M f i := by
      rw [← neg_add, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hzg.1 i, hzg.2 i]; ring
    rw [hsum]
  exact ⟨hx_eq, hpeak_eq, hD_eq⟩

lemma semigroup_zero : semigroup M 0 = 1 := by
  simp [semigroup, NormedSpace.exp_zero]

lemma semigroupApply_zero (u : ι → ℝ) : semigroupApply M 0 u = u := by
  simp [semigroupApply, semigroup_zero]

lemma hasDerivAt_semigroup_entry (i j : ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ => semigroup M s i j) ((genMatrix M * semigroup M t) i j) t := by
  let _ : NormedRing (Matrix ι ι ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.linftyOpNormedAlgebra
  have hmat : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • genMatrix M))
      (genMatrix M * NormedSpace.exp (t • genMatrix M)) t :=
    hasDerivAt_exp_smul_const' (genMatrix M) t
  let hclm : Matrix ι ι ℝ →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun A => A i j
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      cont := continuous_apply_apply i j }
  have hcomp := hclm.hasFDerivAt.comp_hasDerivAt t hmat
  exact hcomp

lemma hasDerivAt_semigroupApply (u : ι → ℝ) (i : ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ => semigroupApply M s u i)
      (gen M (semigroupApply M t u) i) t := by
  have h1 : ∀ s, semigroupApply M s u i = ∑ j : ι, semigroup M s i j * u j := fun _ => rfl
  simp_rw [h1]
  have hd : HasDerivAt (fun s : ℝ => ∑ j : ι, semigroup M s i j * u j)
      (∑ j : ι, (genMatrix M * semigroup M t) i j * u j) t :=
    HasDerivAt.fun_sum fun j _ => (hasDerivAt_semigroup_entry M i j t).mul_const (u j)
  convert hd using 1
  rw [← genMatrix_mulVec M (semigroupApply M t u)]
  have hmv : ((genMatrix M).mulVec ((semigroup M t).mulVec u)) i =
      ((genMatrix M * semigroup M t).mulVec u) i := by
    rw [Matrix.mulVec_mulVec]
  simpa [semigroupApply, Matrix.mulVec, dotProduct] using hmv

lemma semigroup_entry_nonneg {t : ℝ} (ht : 0 ≤ t) (i j : ι) :
    0 ≤ semigroup M t i j := by
  let _ : NormedRing (Matrix ι ι ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.linftyOpNormedAlgebra
  let c : ℝ := ∑ r : ι, ∑ s : ι, M.k r s
  have hc_ge : ∀ r : ι, ∑ s : ι, M.k r s ≤ c := fun r =>
    Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => M.hk_nonneg a b) (Finset.mem_univ r)
  let B : Matrix ι ι ℝ := genMatrix M + c • (1 : Matrix ι ι ℝ)
  have hB_nonneg : ∀ a b, 0 ≤ B a b := by
    intro a b
    simp only [B, genMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with h
    · simp only [mul_one]; linarith [hc_ge a]
    · simp only [mul_zero, add_zero]; exact M.hk_nonneg a b
  have hpow_nonneg : ∀ n : ℕ, ∀ a b, 0 ≤ ((t • B) ^ n) a b := by
    intro n
    induction n with
    | zero =>
      intro a b
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ n ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_nonneg fun r _ => ?_
      exact mul_nonneg (ih a r) (mul_nonneg ht (hB_nonneg r b))
  have hsplit : t • genMatrix M = (-(t * c)) • (1 : Matrix ι ι ℝ) + t • B := by
    simp only [B, smul_add, smul_smul]; ext a b; simp
  have hcomm : Commute ((-(t * c)) • (1 : Matrix ι ι ℝ)) (t • B) :=
    (Commute.one_left _).smul_left _ |>.smul_right _
  have hexp_eq : semigroup M t =
      Real.exp (-(t * c)) • NormedSpace.exp (t • B) := by
    unfold semigroup
    rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm]
    have hscalar : NormedSpace.exp ((-(t * c)) • (1 : Matrix ι ι ℝ)) =
        Real.exp (-(t * c)) • (1 : Matrix ι ι ℝ) := by
      have hdiag : (-(t * c)) • (1 : Matrix ι ι ℝ) = Matrix.diagonal (fun _ : ι => -(t * c)) := by
        ext a b; simp [Matrix.diagonal, Matrix.one_apply]
      rw [hdiag, Matrix.exp_diagonal]
      ext a b
      simp [Matrix.diagonal, Matrix.one_apply, Real.exp_eq_exp_ℝ]
    rw [hscalar, smul_mul_assoc, one_mul]
  rw [hexp_eq, Matrix.smul_apply, smul_eq_mul]
  apply mul_nonneg (le_of_lt (Real.exp_pos _))
  have hsum : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ • (t • B) ^ n) i j)
      ((NormedSpace.exp (t • B)) i j) := by
    have hmat := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • B)
    let hclm : Matrix ι ι ℝ →L[ℝ] ℝ :=
      { toLinearMap :=
          { toFun := fun A => A i j
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        cont := continuous_apply_apply i j }
    exact hclm.hasSum hmat
  exact hsum.nonneg fun n => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hpow_nonneg n i j)

lemma semigroupApply_const (t c : ℝ) :
    semigroupApply M t (fun _ => c) = fun _ => c := by
  ext i
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r : ℝ => semigroupApply M r (fun _ => c) i) 0 s := by
    intro s
    have h1 := hasDerivAt_semigroupApply M (fun _ => c) i s
    have hcomm : gen M (semigroupApply M s (fun _ => c)) i = 0 := by
      rw [← genMatrix_mulVec, semigroupApply, Matrix.mulVec_mulVec]
      let _ : NormedRing (Matrix ι ι ℝ) := Matrix.linftyOpNormedRing
      let _ : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.linftyOpNormedAlgebra
      have hc : Commute (genMatrix M) (semigroup M s) := by
        unfold semigroup
        exact ((Commute.refl (genMatrix M)).smul_right s).exp_right
      rw [hc.eq, ← Matrix.mulVec_mulVec, genMatrix_mulVec, gen_const]
      simp [Matrix.mulVec]
    rwa [hcomm] at h1
  have hconst := is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t 0
  simpa [semigroupApply_zero] using hconst

lemma semigroup_row_sum (t : ℝ) (i : ι) : ∑ j : ι, semigroup M t i j = 1 := by
  have h := congr_fun (semigroupApply_const M t 1) i
  simpa [semigroupApply, Matrix.mulVec, dotProduct] using h

lemma semigroupApply_bound {t : ℝ} (ht : 0 ≤ t) {u : ι → ℝ} {B : ℝ}
    (hu : ∀ j, |u j| ≤ B) (i : ι) : |semigroupApply M t u i| ≤ B := by
  have h1 : |∑ j : ι, semigroup M t i j * u j| ≤ ∑ j : ι, |semigroup M t i j * u j| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ j : ι, |semigroup M t i j * u j| ≤ ∑ j : ι, semigroup M t i j * B := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul, abs_of_nonneg (semigroup_entry_nonneg M ht i j)]
    exact mul_le_mul_of_nonneg_left (hu j) (semigroup_entry_nonneg M ht i j)
  have h3 : ∑ j : ι, semigroup M t i j * B = B := by
    rw [← Finset.sum_mul, semigroup_row_sum M t i, one_mul]
  exact le_trans h1 (h2.trans_eq h3)

lemma expPi_semigroupApply (t : ℝ) (u : ι → ℝ) :
    expPi M (semigroupApply M t u) = expPi M u := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r : ℝ => expPi M (semigroupApply M r u)) 0 s := by
    intro s
    have hd : HasDerivAt (fun r : ℝ => ∑ i : ι, M.pi i * semigroupApply M r u i)
        (∑ i : ι, M.pi i * gen M (semigroupApply M s u) i) s :=
      HasDerivAt.fun_sum fun i _ => (hasDerivAt_semigroupApply M u i s).const_mul (M.pi i)
    rwa [sum_pi_gen_eq_zero] at hd
  have hconst := is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t 0
  simpa [semigroupApply_zero] using hconst

lemma hasDerivAt_normSqPi_semigroupApply (u : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => normSqPi M (semigroupApply M s u))
      (-2 * dirichlet M (semigroupApply M t u)) t := by
  unfold normSqPi innerPi
  have hd : HasDerivAt (fun s : ℝ => ∑ i : ι, M.pi i * semigroupApply M s u i * semigroupApply M s u i)
      (∑ i : ι, (M.pi i * gen M (semigroupApply M t u) i * semigroupApply M t u i +
        M.pi i * semigroupApply M t u i * gen M (semigroupApply M t u) i)) t :=
    HasDerivAt.fun_sum fun i _ =>
      ((hasDerivAt_semigroupApply M u i t).const_mul (M.pi i)).mul
        (hasDerivAt_semigroupApply M u i t)
  convert hd using 1
  rw [dirichlet_eq_neg_inner]
  unfold innerPi
  rw [show -2 * -∑ i : ι, M.pi i * semigroupApply M t u i * gen M (semigroupApply M t u) i =
      ∑ i : ι, 2 * (M.pi i * semigroupApply M t u i * gen M (semigroupApply M t u) i) by
    rw [← Finset.mul_sum]; ring]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma continuous_semigroupApply (u : ι → ℝ) (i : ι) :
    Continuous (fun t : ℝ => semigroupApply M t u i) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_semigroupApply M u i t).continuousAt

lemma autocov_continuous (f : ι → ℝ) : Continuous (autocov M f) := by
  unfold autocov innerPi
  refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
  exact continuous_semigroupApply M (centered M f) i

/-- Abel--Laplace resolvent identity (`eq:psd_def`): for any `ω > 0`, as `ε ↓ 0`,
`2 ∫_0^∞ e^{-ε t} C(t) cos(ω t) dt → S(ω) = 2 Re⟨g, (iω - L)^{-1} g⟩`. -/
lemma abel_laplace_psd_tendsto {ω : ℝ} (hω : 0 < ω) (f : ι → ℝ)
    {zg : ι → ℝ × ℝ} (hzg : IsResolvent M ω (centered M f) zg) :
    Tendsto (fun ε : ℝ => 2 * ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-ε * t) * autocov M f t * Real.cos (ω * t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (psdOf M (centered M f) zg)) := by
  let g := centered M f
  let B : ℝ := ∑ i : ι, |g i|
  have hB_bound : ∀ i, |g i| ≤ B := fun i =>
    Finset.single_le_sum (fun j _ => abs_nonneg (g j)) (Finset.mem_univ i)
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hPt_bound : ∀ {t : ℝ}, 0 ≤ t → ∀ i, |semigroupApply M t g i| ≤ B := fun ht i =>
    semigroupApply_bound M ht hB_bound i
  have hint_cos : ∀ {ε : ℝ}, 0 < ε → ∀ i,
      IntegrableOn (fun t : ℝ => Real.exp (-ε * t) * Real.cos (ω * t) * semigroupApply M t g i)
        (Set.Ioi 0) volume := by
    intro ε hε i
    have hdom : IntegrableOn (fun t : ℝ => B * Real.exp (-ε * t)) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by linarith : -ε < 0) 0).const_mul B
    refine hdom.mono' ?_ ?_
    · exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
        (continuous_semigroupApply M g i)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |Real.cos (ω * t)| ≤ 1 := Real.abs_cos_le_one _
      have h2 : |semigroupApply M t g i| ≤ B := hPt_bound (le_of_lt ht) i
      have h3 : |Real.cos (ω * t)| * |semigroupApply M t g i| ≤ B := by
        calc |Real.cos (ω * t)| * |semigroupApply M t g i|
            ≤ 1 * B := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = B := one_mul B
      have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt (Real.exp_pos (-ε * t)))
      linarith
  have hint_sin : ∀ {ε : ℝ}, 0 < ε → ∀ i,
      IntegrableOn (fun t : ℝ => Real.exp (-ε * t) * Real.sin (ω * t) * semigroupApply M t g i)
        (Set.Ioi 0) volume := by
    intro ε hε i
    have hdom : IntegrableOn (fun t : ℝ => B * Real.exp (-ε * t)) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by linarith : -ε < 0) 0).const_mul B
    refine hdom.mono' ?_ ?_
    · exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
        (continuous_semigroupApply M g i)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |Real.sin (ω * t)| ≤ 1 := Real.abs_sin_le_one _
      have h2 : |semigroupApply M t g i| ≤ B := hPt_bound (le_of_lt ht) i
      have h3 : |Real.sin (ω * t)| * |semigroupApply M t g i| ≤ B := by
        calc |Real.sin (ω * t)| * |semigroupApply M t g i|
            ≤ 1 * B := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = B := one_mul B
      have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt (Real.exp_pos (-ε * t)))
      linarith
  let zEps : ℝ → ι → ℝ × ℝ := fun ε i =>
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-ε * t) * Real.cos (ω * t) * semigroupApply M t g i,
     -(∫ t in Set.Ioi (0 : ℝ), Real.exp (-ε * t) * Real.sin (ω * t) * semigroupApply M t g i))
  -- Verify (resolventOp M ω + ε • id) (zEps ε) = (g, 0) for every ε > 0 via IBP
  have hzEps_eq : ∀ {ε : ℝ}, 0 < ε →
      resolventOp M ω (zEps ε) + ε • zEps ε = fun i => (g i, 0) := by
    intro ε hε
    have hibp_cos : ∀ i,
        ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-ε * t) * Real.cos (ω * t) * gen M (semigroupApply M t g) i =
        -g i + ε * (zEps ε i).1 - ω * (zEps ε i).2 := by
      intro i
      let F : ℝ → ℝ := fun t => Real.exp (-ε * t) * Real.cos (ω * t) * semigroupApply M t g i
      let dF : ℝ → ℝ := fun t =>
        Real.exp (-ε * t) * Real.cos (ω * t) * gen M (semigroupApply M t g) i +
        (-ε) * (Real.exp (-ε * t) * Real.cos (ω * t) * semigroupApply M t g i) +
        (-ω) * (Real.exp (-ε * t) * Real.sin (ω * t) * semigroupApply M t g i)
      have hF_deriv : ∀ t, HasDerivAt F (dF t) t := by
        intro t
        have h1 : HasDerivAt (fun s => Real.exp (-ε * s)) (-ε * Real.exp (-ε * t)) t := by
          convert ((hasDerivAt_id' t).const_mul (-ε)).exp using 1; ring
        have h2 : HasDerivAt (fun s => Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t := by
          convert ((hasDerivAt_id' t).const_mul ω).cos using 1; ring
        have h3 := hasDerivAt_semigroupApply M g i t
        have h12 : HasDerivAt (fun s => Real.exp (-ε * s) * Real.cos (ω * s))
            ((-ε * Real.exp (-ε * t)) * Real.cos (ω * t) + Real.exp (-ε * t) * (-ω * Real.sin (ω * t))) t :=
          h1.mul h2
        convert h12.mul h3 using 1
        simp only [dF]; ring
      have hgen_int : IntegrableOn
          (fun t => Real.exp (-ε * t) * Real.cos (ω * t) * gen M (semigroupApply M t g) i)
          (Set.Ioi 0) volume := by
        have : (fun t => Real.exp (-ε * t) * Real.cos (ω * t) * gen M (semigroupApply M t g) i) =
            fun t => ∑ j : ι, M.k i j *
              (Real.exp (-ε * t) * Real.cos (ω * t) * semigroupApply M t g j -
               Real.exp (-ε * t) * Real.cos (ω * t) * semigroupApply M t g i) := by
          ext t; unfold gen; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [this]
        exact integrable_finsetSum _ fun j _ =>
          ((hint_cos hε j).sub (hint_cos hε i)).const_mul _
      have hdF_int : IntegrableOn dF (Set.Ioi 0) volume :=
        (hgen_int.add ((hint_cos hε i).const_mul _)).add ((hint_sin hε i).const_mul _)
      have hF_tendsto : Tendsto F atTop (nhds 0) := by
        refine squeeze_zero_norm' ?_ (by
          simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
            (tendsto_id.const_mul_atTop hε)).const_mul B)
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [Real.norm_eq_abs]
        simp only [F, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h1 := Real.abs_cos_le_one (ω * t)
        have h2 := hPt_bound ht i
        have h3 : |Real.cos (ω * t)| * |semigroupApply M t g i| ≤ B := by
          calc |Real.cos (ω * t)| * |semigroupApply M t g i|
              ≤ 1 * B := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
            _ = B := one_mul B
        have heq : -ε * t = -(ε * t) := by ring
        rw [heq]
        have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt (Real.exp_pos (-(ε * t))))
        linarith
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun t _ => hF_deriv t) hdF_int hF_tendsto
      have hF0 : F 0 = g i := by simp [F, semigroupApply_zero]
      rw [hF0] at hftc
      have hsplit : ∫ t in Set.Ioi (0 : ℝ), dF t =
          (∫ t in Set.Ioi (0 : ℝ),
            Real.exp (-ε * t) * Real.cos (ω * t) * gen M (semigroupApply M t g) i) +
          (-ε) * (∫ t in Set.Ioi (0 : ℝ),
            Real.exp (-ε * t) * Real.cos (ω * t) * semigroupApply M t g i) +
          (-ω) * (∫ t in Set.Ioi (0 : ℝ),
            Real.exp (-ε * t) * Real.sin (ω * t) * semigroupApply M t g i) := by
        have hA : ∫ t in Set.Ioi (0 : ℝ), dF t =
            (∫ t in Set.Ioi (0 : ℝ),
              (Real.exp (-ε * t) * Real.cos (ω * t) * gen M (semigroupApply M t g) i +
               (-ε) * (Real.exp (-ε * t) * Real.cos (ω * t) * semigroupApply M t g i))) +
            (∫ t in Set.Ioi (0 : ℝ),
              (-ω) * (Real.exp (-ε * t) * Real.sin (ω * t) * semigroupApply M t g i)) :=
          integral_add (hgen_int.add ((hint_cos hε i).const_mul (-ε))) ((hint_sin hε i).const_mul (-ω))
        have hB : ∫ t in Set.Ioi (0 : ℝ),
              (Real.exp (-ε * t) * Real.cos (ω * t) * gen M (semigroupApply M t g) i +
               (-ε) * (Real.exp (-ε * t) * Real.cos (ω * t) * semigroupApply M t g i)) =
            (∫ t in Set.Ioi (0 : ℝ),
              Real.exp (-ε * t) * Real.cos (ω * t) * gen M (semigroupApply M t g) i) +
            (∫ t in Set.Ioi (0 : ℝ),
              (-ε) * (Real.exp (-ε * t) * Real.cos (ω * t) * semigroupApply M t g i)) :=
          integral_add hgen_int ((hint_cos hε i).const_mul (-ε))
        rw [hA, hB, integral_const_mul, integral_const_mul]
      simp only [zEps]
      linarith
    have hibp_sin : ∀ i,
        ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-ε * t) * Real.sin (ω * t) * gen M (semigroupApply M t g) i =
        -ε * (zEps ε i).2 - ω * (zEps ε i).1 := by
      intro i
      let F : ℝ → ℝ := fun t => Real.exp (-ε * t) * Real.sin (ω * t) * semigroupApply M t g i
      let dF : ℝ → ℝ := fun t =>
        Real.exp (-ε * t) * Real.sin (ω * t) * gen M (semigroupApply M t g) i +
        (-ε) * (Real.exp (-ε * t) * Real.sin (ω * t) * semigroupApply M t g i) +
        ω * (Real.exp (-ε * t) * Real.cos (ω * t) * semigroupApply M t g i)
      have hF_deriv : ∀ t, HasDerivAt F (dF t) t := by
        intro t
        have h1 : HasDerivAt (fun s => Real.exp (-ε * s)) (-ε * Real.exp (-ε * t)) t := by
          convert ((hasDerivAt_id' t).const_mul (-ε)).exp using 1; ring
        have h2 : HasDerivAt (fun s => Real.sin (ω * s)) (ω * Real.cos (ω * t)) t := by
          convert ((hasDerivAt_id' t).const_mul ω).sin using 1; ring
        have h3 := hasDerivAt_semigroupApply M g i t
        have h12 : HasDerivAt (fun s => Real.exp (-ε * s) * Real.sin (ω * s))
            ((-ε * Real.exp (-ε * t)) * Real.sin (ω * t) + Real.exp (-ε * t) * (ω * Real.cos (ω * t))) t :=
          h1.mul h2
        convert h12.mul h3 using 1
        simp only [dF]; ring
      have hgen_int : IntegrableOn
          (fun t => Real.exp (-ε * t) * Real.sin (ω * t) * gen M (semigroupApply M t g) i)
          (Set.Ioi 0) volume := by
        have : (fun t => Real.exp (-ε * t) * Real.sin (ω * t) * gen M (semigroupApply M t g) i) =
            fun t => ∑ j : ι, M.k i j *
              (Real.exp (-ε * t) * Real.sin (ω * t) * semigroupApply M t g j -
               Real.exp (-ε * t) * Real.sin (ω * t) * semigroupApply M t g i) := by
          ext t; unfold gen; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [this]
        exact integrable_finsetSum _ fun j _ =>
          ((hint_sin hε j).sub (hint_sin hε i)).const_mul _
      have hdF_int : IntegrableOn dF (Set.Ioi 0) volume :=
        (hgen_int.add ((hint_sin hε i).const_mul _)).add ((hint_cos hε i).const_mul _)
      have hF_tendsto : Tendsto F atTop (nhds 0) := by
        refine squeeze_zero_norm' ?_ (by
          simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
            (tendsto_id.const_mul_atTop hε)).const_mul B)
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [Real.norm_eq_abs]
        simp only [F, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h1 := Real.abs_sin_le_one (ω * t)
        have h2 := hPt_bound ht i
        have h3 : |Real.sin (ω * t)| * |semigroupApply M t g i| ≤ B := by
          calc |Real.sin (ω * t)| * |semigroupApply M t g i|
              ≤ 1 * B := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
            _ = B := one_mul B
        have heq : -ε * t = -(ε * t) := by ring
        rw [heq]
        have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt (Real.exp_pos (-(ε * t))))
        linarith
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun t _ => hF_deriv t) hdF_int hF_tendsto
      have hF0 : F 0 = 0 := by simp [F]
      rw [hF0] at hftc
      have hsplit : ∫ t in Set.Ioi (0 : ℝ), dF t =
          (∫ t in Set.Ioi (0 : ℝ),
            Real.exp (-ε * t) * Real.sin (ω * t) * gen M (semigroupApply M t g) i) +
          (-ε) * (∫ t in Set.Ioi (0 : ℝ),
            Real.exp (-ε * t) * Real.sin (ω * t) * semigroupApply M t g i) +
          ω * (∫ t in Set.Ioi (0 : ℝ),
            Real.exp (-ε * t) * Real.cos (ω * t) * semigroupApply M t g i) := by
        have hA : ∫ t in Set.Ioi (0 : ℝ), dF t =
            (∫ t in Set.Ioi (0 : ℝ),
              (Real.exp (-ε * t) * Real.sin (ω * t) * gen M (semigroupApply M t g) i +
               (-ε) * (Real.exp (-ε * t) * Real.sin (ω * t) * semigroupApply M t g i))) +
            (∫ t in Set.Ioi (0 : ℝ),
              ω * (Real.exp (-ε * t) * Real.cos (ω * t) * semigroupApply M t g i)) :=
          integral_add (hgen_int.add ((hint_sin hε i).const_mul (-ε))) ((hint_cos hε i).const_mul ω)
        have hB : ∫ t in Set.Ioi (0 : ℝ),
              (Real.exp (-ε * t) * Real.sin (ω * t) * gen M (semigroupApply M t g) i +
               (-ε) * (Real.exp (-ε * t) * Real.sin (ω * t) * semigroupApply M t g i)) =
            (∫ t in Set.Ioi (0 : ℝ),
              Real.exp (-ε * t) * Real.sin (ω * t) * gen M (semigroupApply M t g) i) +
            (∫ t in Set.Ioi (0 : ℝ),
              (-ε) * (Real.exp (-ε * t) * Real.sin (ω * t) * semigroupApply M t g i)) :=
          integral_add hgen_int ((hint_sin hε i).const_mul (-ε))
        rw [hA, hB, integral_const_mul, integral_const_mul]
      simp only [zEps]
      linarith
    have hgen_cos : ∀ i, gen M (fun j => (zEps ε j).1) i =
        ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-ε * t) * Real.cos (ω * t) * gen M (semigroupApply M t g) i := by
      intro i
      have : (fun t => Real.exp (-ε * t) * Real.cos (ω * t) * gen M (semigroupApply M t g) i) =
          fun t => ∑ j : ι, M.k i j *
            (Real.exp (-ε * t) * Real.cos (ω * t) * semigroupApply M t g j -
             Real.exp (-ε * t) * Real.cos (ω * t) * semigroupApply M t g i) := by
        ext t; unfold gen; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hint_j : ∀ j ∈ (Finset.univ : Finset ι), IntegrableOn (fun t => M.k i j *
            (Real.exp (-ε * t) * Real.cos (ω * t) * semigroupApply M t g j -
             Real.exp (-ε * t) * Real.cos (ω * t) * semigroupApply M t g i)) (Set.Ioi 0) volume :=
        fun j _ => ((hint_cos hε j).sub (hint_cos hε i)).const_mul _
      rw [this, integral_finsetSum _ hint_j]
      unfold gen
      refine Finset.sum_congr rfl fun j _ => ?_
      symm
      rw [integral_const_mul]
      congr 1
      exact integral_sub (hint_cos hε j) (hint_cos hε i)
    have hgen_sin : ∀ i, gen M (fun j => (zEps ε j).2) i =
        -(∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-ε * t) * Real.sin (ω * t) * gen M (semigroupApply M t g) i) := by
      intro i
      have : (fun t => Real.exp (-ε * t) * Real.sin (ω * t) * gen M (semigroupApply M t g) i) =
          fun t => ∑ j : ι, M.k i j *
            (Real.exp (-ε * t) * Real.sin (ω * t) * semigroupApply M t g j -
             Real.exp (-ε * t) * Real.sin (ω * t) * semigroupApply M t g i) := by
        ext t; unfold gen; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hint_j : ∀ j ∈ (Finset.univ : Finset ι), IntegrableOn (fun t => M.k i j *
            (Real.exp (-ε * t) * Real.sin (ω * t) * semigroupApply M t g j -
             Real.exp (-ε * t) * Real.sin (ω * t) * semigroupApply M t g i)) (Set.Ioi 0) volume :=
        fun j _ => ((hint_sin hε j).sub (hint_sin hε i)).const_mul _
      rw [this, integral_finsetSum _ hint_j]
      unfold gen
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmul : ∫ t in Set.Ioi (0 : ℝ), M.k i j *
            (Real.exp (-ε * t) * Real.sin (ω * t) * semigroupApply M t g j -
             Real.exp (-ε * t) * Real.sin (ω * t) * semigroupApply M t g i) =
          M.k i j * ((∫ t in Set.Ioi (0 : ℝ), Real.exp (-ε * t) * Real.sin (ω * t) * semigroupApply M t g j) -
            (∫ t in Set.Ioi (0 : ℝ), Real.exp (-ε * t) * Real.sin (ω * t) * semigroupApply M t g i)) := by
        rw [integral_const_mul, integral_sub (hint_sin hε j) (hint_sin hε i)]
      rw [hmul]
      simp only [zEps]
      ring
    ext i
    · simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
        resolventOp, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hgen_cos i, hibp_cos i]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
        resolventOp, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hgen_sin i, hibp_sin i]; ring
  -- Now use invertibility of resolventOp M ω on finite-dimensional (ι → ℝ × ℝ)
  have hbij : Function.Bijective (resolventOp M ω) :=
    ⟨resolventOp_injective M hω, LinearMap.injective_iff_surjective.mp (resolventOp_injective M hω)⟩
  let Tinv : (ι → ℝ × ℝ) →L[ℝ] (ι → ℝ × ℝ) :=
    (LinearEquiv.ofBijective (resolventOp M ω) hbij).symm.toLinearMap.toContinuousLinearMap
  have hTinv_left : ∀ v, Tinv (resolventOp M ω v) = v := fun v =>
    (LinearEquiv.ofBijective (resolventOp M ω) hbij).symm_apply_apply v
  obtain ⟨C, hC_pos, hC_bound⟩ := Tinv.bound
  -- For 0 < ε ≤ 1 / (2 * C), ‖zEps ε - zg‖ ≤ 2 * C^2 * ‖(g, 0)‖ * ε → 0
  have hzEps_tendsto : Tendsto zEps (nhdsWithin 0 (Set.Ioi 0)) (nhds zg) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro δ hδ
    let M0 : ℝ := ‖(fun i => (g i, (0 : ℝ)))‖
    refine ⟨min (1 / (2 * C)) (δ / (2 * C ^ 2 * (M0 + 1))), ?_, ?_⟩
    · exact lt_min (by positivity) (by positivity)
    · intro ε hε_pos hε_lt
      have hε_gt : 0 < ε := hε_pos
      have hε_abs : |ε| < min (1 / (2 * C)) (δ / (2 * C ^ 2 * (M0 + 1))) := by
        simpa [Real.dist_eq] using hε_lt
      have hε1 : ε < 1 / (2 * C) := by
        have := lt_of_lt_of_le hε_abs (min_le_left _ _)
        rwa [abs_of_pos hε_gt] at this
      have hε2 : ε < δ / (2 * C ^ 2 * (M0 + 1)) := by
        have := lt_of_lt_of_le hε_abs (min_le_right _ _)
        rwa [abs_of_pos hε_gt] at this
      have heq := hzEps_eq hε_gt
      have hzg_op : resolventOp M ω zg = fun i => (g i, 0) :=
        (isResolvent_iff_resolventOp M ω g zg).mp hzg
      have hnorm_z : ‖zEps ε‖ ≤ C * (M0 + ε * ‖zEps ε‖) := by
        have hTz : resolventOp M ω (zEps ε) = (fun i => (g i, 0)) - ε • zEps ε :=
          eq_sub_of_add_eq heq
        have h1 : ‖zEps ε‖ = ‖Tinv (resolventOp M ω (zEps ε))‖ := by rw [hTinv_left]
        calc ‖zEps ε‖ = ‖Tinv ((fun i => (g i, 0)) - ε • zEps ε)‖ := by rw [h1, hTz]
          _ ≤ C * ‖(fun i => (g i, 0)) - ε • zEps ε‖ := hC_bound _
          _ ≤ C * (M0 + ε * ‖zEps ε‖) := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hC_pos)
              refine le_trans (norm_sub_le _ _) ?_
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_gt]
      have hCε : C * ε < 1 / 2 := by
        have h1 := mul_lt_mul_of_pos_left hε1 hC_pos
        have h2 : C * (1 / (2 * C)) = 1 / 2 := by field_simp [ne_of_gt hC_pos]
        linarith
      have hnorm_bound : ‖zEps ε‖ ≤ 2 * C * M0 := by nlinarith [norm_nonneg (zEps ε)]
      have hdiff_op : resolventOp M ω (zEps ε - zg) = -(ε • zEps ε) := by
        rw [map_sub, hzg_op]
        have hTz : resolventOp M ω (zEps ε) = (fun i => (g i, 0)) - ε • zEps ε :=
          eq_sub_of_add_eq heq
        rw [hTz]; abel
      have hdist : dist (zEps ε) zg ≤ 2 * C ^ 2 * M0 * ε := by
        rw [dist_eq_norm, ← hTinv_left (zEps ε - zg), hdiff_op, map_neg, norm_neg]
        refine le_trans (hC_bound _) ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_gt]
        have hmul := mul_le_mul_of_nonneg_left hnorm_bound (mul_nonneg (le_of_lt hC_pos) (le_of_lt hε_gt))
        have heq1 : C * ε * ‖zEps ε‖ = C * (ε * ‖zEps ε‖) := by ring
        have heq2 : C * ε * (2 * C * M0) = 2 * C ^ 2 * M0 * ε := by ring
        linarith
      have hM0_nn : 0 ≤ M0 := norm_nonneg _
      have hbound_lt : 2 * C ^ 2 * (M0 + 1) * ε < δ := by
        have := mul_lt_mul_of_pos_left hε2 (show 0 < 2 * C ^ 2 * (M0 + 1) by positivity)
        rwa [mul_div_cancel₀ _ (by positivity)] at this
      have hstrict : 2 * C ^ 2 * M0 * ε < 2 * C ^ 2 * (M0 + 1) * ε := by
        have : 0 < 2 * C ^ 2 * ε := by positivity
        linarith
      exact lt_of_le_of_lt hdist (lt_trans hstrict hbound_lt)
  -- Relate the scalar integral to ∑ i, π_i * (zEps ε i).1 * g i
  have hscalar_eq : ∀ {ε : ℝ}, 0 < ε →
      2 * (∫ t in Set.Ioi (0 : ℝ), Real.exp (-ε * t) * autocov M f t * Real.cos (ω * t)) =
      psdOf M g (zEps ε) := by
    intro ε hε
    have hfun : (fun t : ℝ => Real.exp (-ε * t) * autocov M f t * Real.cos (ω * t)) =
        fun t : ℝ => ∑ i : ι, (M.pi i * g i) *
          (Real.exp (-ε * t) * Real.cos (ω * t) * semigroupApply M t g i) := by
      ext t
      unfold autocov innerPi
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfun, integral_finsetSum _ fun i _ => (hint_cos hε i).const_mul _]
    unfold psdOf
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    simp only [zEps]; ring
  have hcont_psd : Continuous (fun z : ι → ℝ × ℝ => psdOf M g z) := by
    unfold psdOf
    refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
    exact (continuous_const.mul (continuous_fst.comp (continuous_apply i))).mul continuous_const
  have htend := (hcont_psd.tendsto zg).comp hzEps_tendsto
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (hscalar_eq hε).symm

end BasicAlgebra

end ClockPeak

namespace ClockPeak

/-- Derivative-sign auxiliary `d(u) = 2 cos u - (π + 2 u) sin u`, so
`c0Func' u = (2 / π) d(u)`. -/
private noncomputable def c0Aux (u : ℝ) : ℝ :=
  2 * Real.cos u - (Real.pi + 2 * u) * Real.sin u

private lemma hasDerivAt_c0Func (u : ℝ) :
    HasDerivAt c0Func ((2 / Real.pi) * c0Aux u) u := by
  unfold c0Func c0Aux
  have h1 : HasDerivAt (fun x : ℝ => 2 * (1 + 2 * x / Real.pi)) (4 / Real.pi) u := by
    have hlin : HasDerivAt (fun x : ℝ => 1 + 2 * x / Real.pi) (2 / Real.pi) u := by
      have : HasDerivAt (fun x : ℝ => 2 * x / Real.pi) (2 / Real.pi) u := by
        convert ((hasDerivAt_id' u).const_mul (2 : ℝ)).div_const Real.pi using 1; ring
      simpa using this.const_add 1
    convert hlin.const_mul 2 using 1; ring
  have h2 : HasDerivAt Real.cos (-Real.sin u) u := Real.hasDerivAt_cos u
  convert h1.mul h2 using 1
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]; ring

private lemma hasDerivAt_c0Aux (u : ℝ) :
    HasDerivAt c0Aux (-4 * Real.sin u - (Real.pi + 2 * u) * Real.cos u) u := by
  unfold c0Aux
  have h1 : HasDerivAt (fun x : ℝ => 2 * Real.cos x) (2 * (-Real.sin u)) u :=
    (Real.hasDerivAt_cos u).const_mul 2
  have h2 : HasDerivAt (fun x : ℝ => Real.pi + 2 * x) 2 u := by
    simpa using ((hasDerivAt_id u).const_mul 2).const_add Real.pi
  have h3 : HasDerivAt Real.sin (Real.cos u) u := Real.hasDerivAt_sin u
  convert h1.sub (h2.mul h3) using 1; ring

private lemma c0Aux_strictAntiOn : StrictAntiOn c0Aux (Set.Icc 0 (Real.pi / 2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.pi / 2))
  · exact (fun u => (hasDerivAt_c0Aux u).continuousAt) |> continuous_iff_continuousAt.mpr
      |>.continuousOn
  · intro u hu
    rw [interior_Icc] at hu
    rw [(hasDerivAt_c0Aux u).deriv]
    have hsin : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
    have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
    have hpi : 0 < Real.pi + 2 * u := by linarith [hu.1, Real.pi_pos]
    nlinarith

private lemma c0Func_continuous : Continuous c0Func :=
  continuous_iff_continuousAt.mpr fun u => (hasDerivAt_c0Func u).continuousAt

private lemma c0Func_bddAbove : BddAbove (c0Func '' Set.Icc 0 (Real.pi / 2)) :=
  (isCompact_Icc.image c0Func_continuous).bddAbove

lemma c0Func_le_C0 {u : ℝ} (hu : u ∈ Set.Icc 0 (Real.pi / 2)) : c0Func u ≤ C0 :=
  le_csSup c0Func_bddAbove ⟨u, hu, rfl⟩

/-- Elementary alternating Taylor bounds for `sin` and `cos` on `[0, 1]`. -/
private lemma cos_sin_taylor_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 ≤ Real.cos u ∧
     Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320) ∧
    (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 ≤ Real.sin u ∧
     Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120) := by
  have step : ∀ (f df : ℝ → ℝ), (∀ x, HasDerivAt f (df x) x) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ df x) → f 0 = 0 → ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x := by
    intro f df hdf hnn hf0 x hx
    have hmono : MonotoneOn f (Set.Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      · exact (continuous_iff_continuousAt.mpr fun y => (hdf y).continuousAt).continuousOn
      · exact fun y hy => (hdf y).differentiableAt.differentiableWithinAt
      · intro y hy; rw [(hdf y).deriv]; exact hnn y (interior_subset hy)
    linarith [hmono ⟨le_rfl, zero_le_one⟩ hx hx.1]
  have h1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 1 - Real.cos x := fun x _ => by linarith [Real.cos_le_one x]
  have h2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ x - Real.sin x :=
    step (fun x => x - Real.sin x) (fun x => 1 - Real.cos x)
      (fun x => (hasDerivAt_id' x).sub (Real.hasDerivAt_sin x)) h1 (by simp)
  have h3 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Real.cos x - (1 - x ^ 2 / 2) :=
    step (fun x => Real.cos x - (1 - x ^ 2 / 2)) (fun x => x - Real.sin x)
      (fun x => by
        convert (Real.hasDerivAt_cos x).sub
          ((hasDerivAt_const x 1).sub (((hasDerivAt_pow 2 x).div_const 2))) using 1; ring)
      h2 (by simp)
  have h4 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Real.sin x - (x - x ^ 3 / 6) :=
    step (fun x => Real.sin x - (x - x ^ 3 / 6)) (fun x => Real.cos x - (1 - x ^ 2 / 2))
      (fun x => by
        convert (Real.hasDerivAt_sin x).sub
          ((hasDerivAt_id' x).sub (((hasDerivAt_pow 3 x).div_const 6))) using 1; ring)
      h3 (by simp)
  have h5 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x :=
    step (fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x)
      (fun x => Real.sin x - (x - x ^ 3 / 6))
      (fun x => by
        convert (((hasDerivAt_const x 1).sub ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_cos x) using 1; ring)
      h4 (by simp)
  have h6 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x :=
    step (fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x)
      (fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x)
      (fun x => by
        convert (((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
          ((hasDerivAt_pow 5 x).div_const 120)).sub (Real.hasDerivAt_sin x) using 1; ring)
      h5 (by simp)
  have h7 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) :=
    step (fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
      (fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x)
      (fun x => by
        convert (Real.hasDerivAt_cos x).sub
          ((((hasDerivAt_const x 1).sub ((hasDerivAt_pow 2 x).div_const 2)).add
            ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720))
          using 1; ring)
      h6 (by simp)
  have h8 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) :=
    step (fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040))
      (fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
      (fun x => by
        convert (Real.hasDerivAt_sin x).sub
          ((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
            ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040))
          using 1; ring)
      h7 (by simp)
  have h9 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x :=
    step (fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x)
      (fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040))
      (fun x => by
        convert (((((hasDerivAt_const x 1).sub ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add
          ((hasDerivAt_pow 8 x).div_const 40320)).sub (Real.hasDerivAt_cos x) using 1; ring)
      h8 (by simp)
  exact ⟨⟨by linarith [h7 u ⟨hu0, hu1⟩], by linarith [h9 u ⟨hu0, hu1⟩]⟩,
         ⟨by linarith [h8 u ⟨hu0, hu1⟩], by linarith [h6 u ⟨hu0, hu1⟩]⟩⟩

/-- Closed-form majorant `cos u ≤ 1 / (1 + u^2 / 2)` on `[0, π/2]`. -/
lemma cos_le_inv_one_add_half_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ Real.pi / 2) :
    Real.cos u ≤ 1 / (1 + u ^ 2 / 2) := by
  have hden : 0 < 1 + u ^ 2 / 2 := by positivity
  rw [le_div_iff₀ hden]
  let p : ℝ → ℝ := fun x => (1 + x ^ 2 / 2) * Real.cos x
  let q : ℝ → ℝ := fun x => (1 + x ^ 2 / 2) * Real.sin x - x * Real.cos x
  have hq_nn : ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 2), 0 ≤ q x := by
    have hdq : ∀ x, HasDerivAt q ((x ^ 2 / 2) * Real.cos x + 2 * x * Real.sin x) x := by
      intro x
      have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2 / 2) x x := by
        convert (hasDerivAt_const x 1).add ((hasDerivAt_pow 2 x).div_const 2) using 1; ring
      have h2 := h1.mul (Real.hasDerivAt_sin x)
      have h3 := (hasDerivAt_id' x).mul (Real.hasDerivAt_cos x)
      convert h2.sub h3 using 1; ring
    have hmono : MonotoneOn q (Set.Icc 0 (Real.pi / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      · exact (continuous_iff_continuousAt.mpr fun x => (hdq x).continuousAt).continuousOn
      · exact fun x _ => (hdq x).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(hdq x).deriv]
        have hcos : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx'.1, Real.pi_pos], hx'.2⟩
        have hsin : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx'.1 (by linarith [hx'.2, Real.pi_pos])
        nlinarith [sq_nonneg x, hx'.1]
    intro x hx
    have hq0 : q 0 = 0 := by simp [q]
    linarith [hmono ⟨le_rfl, by linarith [Real.pi_pos]⟩ hx hx.1]
  have hdp : ∀ x, HasDerivAt p (-q x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2 / 2) x x := by
      convert (hasDerivAt_const x 1).add ((hasDerivAt_pow 2 x).div_const 2) using 1; ring
    convert h1.mul (Real.hasDerivAt_cos x) using 1
    simp only [q]; ring
  have hanti : AntitoneOn p (Set.Icc 0 (Real.pi / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
    · exact (continuous_iff_continuousAt.mpr fun x => (hdp x).continuousAt).continuousOn
    · exact fun x _ => (hdp x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hdp x).deriv]
      linarith [hq_nn x (interior_subset hx)]
  have hp0 : p 0 = 1 := by simp [p]
  have hpu : p u ≤ p 0 := hanti ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hu0, hu1⟩ hu0
  simp only [p, hp0] at hpu
  linarith

private lemma C0_enclosure {uStar : ℝ}
    (huStar_mem : uStar ∈ Set.Icc (0 : ℝ) (Real.pi / 2))
    (huStar_zero : c0Aux uStar = 0) (hC0_eq : C0 = c0Func uStar) :
    2.316921 < C0 ∧ C0 < 2.316922 := by
  have hpi_gt : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_lt : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  let a : ℝ := 4579 / 10000
  let b : ℝ := 4581 / 10000
  have ha_eq : a = 4579 / 10000 := rfl
  have hb_eq : b = 4581 / 10000 := rfl
  have ha_mem : a ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨by rw [ha_eq]; norm_num, by rw [ha_eq]; linarith⟩
  have hb_mem : b ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨by rw [hb_eq]; norm_num, by rw [hb_eq]; linarith⟩
  obtain ⟨⟨hcos_a_lo, hcos_a_hi⟩, ⟨hsin_a_lo, hsin_a_hi⟩⟩ :=
    cos_sin_taylor_bounds (u := a) (by rw [ha_eq]; norm_num) (by rw [ha_eq]; norm_num)
  obtain ⟨⟨_, hcos_b_hi⟩, ⟨hsin_b_lo, _⟩⟩ :=
    cos_sin_taylor_bounds (u := b) (by rw [hb_eq]; norm_num) (by rw [hb_eq]; norm_num)
  have hcos_a_lo' : (0.89698276 : ℝ) < Real.cos a := by
    have hnum : (0.89698276 : ℝ) < 1 - a ^ 2 / 2 + a ^ 4 / 24 - a ^ 6 / 720 := by rw [ha_eq]; norm_num
    linarith
  have hcos_a_hi' : Real.cos a < (0.89698282 : ℝ) := by
    have hnum : 1 - a ^ 2 / 2 + a ^ 4 / 24 - a ^ 6 / 720 + a ^ 8 / 40320 < (0.89698282 : ℝ) := by rw [ha_eq]; norm_num
    linarith
  have hsin_a_lo' : (0.4420654 : ℝ) < Real.sin a := by
    have hnum : (0.4420654 : ℝ) < a - a ^ 3 / 6 + a ^ 5 / 120 - a ^ 7 / 5040 := by rw [ha_eq]; norm_num
    linarith
  have hsin_a_hi' : Real.sin a < (0.4420663 : ℝ) := by
    have hnum : a - a ^ 3 / 6 + a ^ 5 / 120 < (0.4420663 : ℝ) := by rw [ha_eq]; norm_num
    linarith
  have hcos_b_hi' : Real.cos b < (0.8968944 : ℝ) := by
    have hnum : 1 - b ^ 2 / 2 + b ^ 4 / 24 - b ^ 6 / 720 + b ^ 8 / 40320 < (0.8968944 : ℝ) := by rw [hb_eq]; norm_num
    linarith
  have hsin_b_lo' : (0.4422447 : ℝ) < Real.sin b := by
    have hnum : (0.4422447 : ℝ) < b - b ^ 3 / 6 + b ^ 5 / 120 - b ^ 7 / 5040 := by rw [hb_eq]; norm_num
    linarith
  clear hcos_a_lo hcos_a_hi hsin_a_lo hsin_a_hi hcos_b_hi hsin_b_lo
  have hC0_lo : 2.316921 < C0 := by
    refine lt_of_lt_of_le ?_ (c0Func_le_C0 ha_mem)
    unfold c0Func
    have h2a_div : (0.29150816 : ℝ) < 2 * a / Real.pi := by
      rw [lt_div_iff₀ Real.pi_pos, ha_eq]; linarith
    have hm := mul_lt_mul h2a_div (le_of_lt hcos_a_lo') (by norm_num) (by linarith)
    nlinarith
  have haux_a_pos : 0 < c0Aux a := by
    unfold c0Aux; rw [ha_eq]; nlinarith
  have haux_a_hi : c0Aux a < 0.0004 := by
    unfold c0Aux; rw [ha_eq]; nlinarith
  have haux_b_neg : c0Aux b < 0 := by
    unfold c0Aux; rw [hb_eq]; nlinarith
  have ha_lt_uStar : a < uStar := by
    by_contra h
    have hle : uStar ≤ a := not_lt.mp h
    have : c0Aux a ≤ c0Aux uStar := c0Aux_strictAntiOn.antitoneOn huStar_mem ha_mem hle
    linarith
  have huStar_lt_b : uStar < b := by
    by_contra h
    have hle : b ≤ uStar := not_lt.mp h
    have : c0Aux uStar ≤ c0Aux b := c0Aux_strictAntiOn.antitoneOn hb_mem huStar_mem hle
    linarith
  have hC0_hi : C0 < 2.316922 := by
    rw [hC0_eq]
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope c0Func
      (fun u => (2 / Real.pi) * c0Aux u) ha_lt_uStar
      c0Func_continuous.continuousOn
      (fun u _ => hasDerivAt_c0Func u)
    have hξ_aux : c0Aux ξ ≤ c0Aux a :=
      c0Aux_strictAntiOn.antitoneOn ha_mem
        ⟨le_trans ha_mem.1 (le_of_lt hξ_mem.1), le_trans (le_of_lt hξ_mem.2) huStar_mem.2⟩
        (le_of_lt hξ_mem.1)
    have hdiff_le : c0Func uStar - c0Func a ≤ (2 / Real.pi) * c0Aux a * (b - a) := by
      have hmul : c0Func uStar - c0Func a = (2 / Real.pi) * c0Aux ξ * (uStar - a) := by
        have hne : uStar - a ≠ 0 := ne_of_gt (by linarith)
        have h1 : (2 / Real.pi) * c0Aux ξ * (uStar - a) = c0Func uStar - c0Func a := by
          rw [hξ_eq, div_mul_cancel₀ _ hne]
        linarith
      rw [hmul]
      have h1 : (2 / Real.pi) * c0Aux ξ ≤ (2 / Real.pi) * c0Aux a :=
        mul_le_mul_of_nonneg_left hξ_aux (div_nonneg two_pos.le Real.pi_pos.le)
      have h2 : (2 / Real.pi) * c0Aux ξ * (uStar - a) ≤ (2 / Real.pi) * c0Aux a * (uStar - a) :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
      have h3 : (2 / Real.pi) * c0Aux a * (uStar - a) ≤ (2 / Real.pi) * c0Aux a * (b - a) :=
        mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg (div_nonneg two_pos.le Real.pi_pos.le) (le_of_lt haux_a_pos))
      linarith
    have hca_hi : c0Func a < 2.3169216 := by
      unfold c0Func
      have h2a_div : 2 * a / Real.pi < (0.29150826 : ℝ) := by
        rw [div_lt_iff₀ Real.pi_pos, ha_eq]; linarith
      have hm := mul_lt_mul' (le_of_lt h2a_div) hcos_a_hi' (by linarith) (by norm_num)
      nlinarith
    have hstep_hi : (2 / Real.pi) * c0Aux a * (b - a) < 0.0000003 := by
      have h2pi : 2 / Real.pi < (0.637 : ℝ) := by
        rw [div_lt_iff₀ Real.pi_pos]; linarith
      have hba : b - a = 2 / 10000 := by rw [ha_eq, hb_eq]; norm_num
      have h1 : (2 / Real.pi) * c0Aux a < 0.637 * 0.0004 :=
        mul_lt_mul'' h2pi haux_a_hi (div_nonneg two_pos.le Real.pi_pos.le) (le_of_lt haux_a_pos)
      rw [hba]; linarith
    linarith
  exact ⟨hC0_lo, hC0_hi⟩


theorem constant_C0_properties_proof :
    (∀ u ∈ Set.Icc (0 : ℝ) (Real.pi / 2), c0Func u ≤ C0) ∧
    (∃! u : ℝ, u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) ∧
      c0Func u = C0 ∧ Real.tan u = 2 / (Real.pi + 2 * u)) ∧
    (C0 ≤ 1 + Real.sqrt (1 + 8 / Real.pi ^ 2) ∧
      1 + Real.sqrt (1 + 8 / Real.pi ^ 2) < 2.346) ∧
    (2.316921 < C0 ∧ C0 < 2.316922) := by
  have hpi_gt : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  -- 1. Unique root u_* of c0Aux in (0, π/2)
  have haux0 : 0 < c0Aux 0 := by simp [c0Aux]
  have haux_half : c0Aux (Real.pi / 2) < 0 := by
    simp only [c0Aux, Real.cos_pi_div_two, Real.sin_pi_div_two]
    linarith [Real.pi_pos]
  have haux_cont : ContinuousOn c0Aux (Set.Icc 0 (Real.pi / 2)) :=
    (continuous_iff_continuousAt.mpr fun u => (hasDerivAt_c0Aux u).continuousAt).continuousOn
  have hivt := intermediate_value_Icc' (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi / 2) haux_cont
  obtain ⟨uStar, huStar_mem, huStar_zero⟩ := hivt ⟨le_of_lt haux_half, le_of_lt haux0⟩
  have huStar_pos : 0 < uStar := by
    by_contra h
    have : uStar = 0 := le_antisymm (not_lt.mp h) huStar_mem.1
    rw [this] at huStar_zero; linarith
  have huStar_lt : uStar < Real.pi / 2 := by
    by_contra h
    have : uStar = Real.pi / 2 := le_antisymm huStar_mem.2 (not_lt.mp h)
    rw [this] at huStar_zero; linarith
  -- c0Func is strictly increasing on [0, uStar] and strictly decreasing on [uStar, π/2]
  have hinc : StrictMonoOn c0Func (Set.Icc 0 uStar) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 uStar) c0Func_continuous.continuousOn
    intro u hu
    rw [interior_Icc] at hu
    rw [(hasDerivAt_c0Func u).deriv]
    have haux_pos : 0 < c0Aux u := by
      rw [← huStar_zero]
      exact c0Aux_strictAntiOn ⟨le_of_lt hu.1, le_trans (le_of_lt hu.2) huStar_mem.2⟩ huStar_mem hu.2
    exact mul_pos (div_pos two_pos Real.pi_pos) haux_pos
  have hdec : StrictAntiOn c0Func (Set.Icc uStar (Real.pi / 2)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc uStar (Real.pi / 2)) c0Func_continuous.continuousOn
    intro u hu
    rw [interior_Icc] at hu
    rw [(hasDerivAt_c0Func u).deriv]
    have haux_neg : c0Aux u < 0 := by
      rw [← huStar_zero]
      exact c0Aux_strictAntiOn huStar_mem ⟨le_trans huStar_mem.1 (le_of_lt hu.1), le_of_lt hu.2⟩ hu.1
    exact mul_neg_of_pos_of_neg (div_pos two_pos Real.pi_pos) haux_neg
  have huStar_max : ∀ u ∈ Set.Icc (0 : ℝ) (Real.pi / 2), c0Func u ≤ c0Func uStar := by
    intro u hu
    rcases le_total u uStar with h | h
    · exact hinc.monotoneOn ⟨hu.1, h⟩ ⟨huStar_mem.1, le_rfl⟩ h
    · exact hdec.antitoneOn ⟨le_rfl, huStar_mem.2⟩ ⟨h, hu.2⟩ h
  have hC0_eq : C0 = c0Func uStar := by
    apply le_antisymm
    · exact csSup_le ⟨c0Func 0, ⟨0, ⟨le_rfl, by linarith [Real.pi_pos]⟩, rfl⟩⟩
        (by rintro _ ⟨u, hu, rfl⟩; exact huStar_max u hu)
    · exact c0Func_le_C0 huStar_mem
  have htan_eq : Real.tan uStar = 2 / (Real.pi + 2 * uStar) := by
    have hcos : 0 < Real.cos uStar :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [huStar_pos, Real.pi_pos], huStar_lt⟩
    have hden : 0 < Real.pi + 2 * uStar := by linarith [Real.pi_pos, huStar_pos]
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff (ne_of_gt hcos) (ne_of_gt hden)]
    unfold c0Aux at huStar_zero
    linarith
  have huniq : ∀ u, (u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) ∧ c0Func u = C0 ∧
      Real.tan u = 2 / (Real.pi + 2 * u)) → u = uStar := by
    rintro u ⟨hu, hval, _⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hinc ⟨le_of_lt hu.1, le_of_lt hlt⟩ ⟨huStar_mem.1, le_rfl⟩ hlt
      linarith
    · have := hdec ⟨le_rfl, huStar_mem.2⟩ ⟨le_of_lt hgt, le_of_lt hu.2⟩ hgt
      linarith
  -- 2. Closed-form majorant C_0 ≤ 1 + √(1 + 8/π²) < 2.346
  let M : ℝ := 1 + Real.sqrt (1 + 8 / Real.pi ^ 2)
  have hM_ge : c0Func uStar ≤ M := by
    have hcos := cos_le_inv_one_add_half_sq huStar_mem.1 huStar_mem.2
    have hlin_nn : 0 ≤ 2 * (1 + 2 * uStar / Real.pi) := by
      have : 0 ≤ 2 * uStar / Real.pi := div_nonneg (by linarith [huStar_mem.1]) (le_of_lt Real.pi_pos)
      linarith
    have hstep1 : c0Func uStar ≤ 2 * (1 + 2 * uStar / Real.pi) / (1 + uStar ^ 2 / 2) := by
      unfold c0Func
      calc 2 * (1 + 2 * uStar / Real.pi) * Real.cos uStar
          ≤ 2 * (1 + 2 * uStar / Real.pi) * (1 / (1 + uStar ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left hcos hlin_nn
        _ = 2 * (1 + 2 * uStar / Real.pi) / (1 + uStar ^ 2 / 2) := by ring
    refine le_trans hstep1 ?_
    have hden : 0 < 1 + uStar ^ 2 / 2 := by positivity
    rw [div_le_iff₀ hden]
    have hsq : (M - 1) ^ 2 = 1 + 8 / Real.pi ^ 2 := by
      simp only [M, add_sub_cancel_left]
      exact Real.sq_sqrt (by positivity)
    have hM_pos : 0 < M := by
      have : 0 ≤ Real.sqrt (1 + 8 / Real.pi ^ 2) := Real.sqrt_nonneg _
      linarith
    have hquad : 2 * M * (M * (1 + uStar ^ 2 / 2) - 2 * (1 + 2 * uStar / Real.pi)) =
        (M * uStar - 4 / Real.pi) ^ 2 := by
      have hM2 : M ^ 2 - 2 * M = 8 / Real.pi ^ 2 := by linarith
      have hring : 2 * M * (M * (1 + uStar ^ 2 / 2) - 2 * (1 + 2 * uStar / Real.pi)) -
          (M * uStar - 4 / Real.pi) ^ 2 = 2 * (M ^ 2 - 2 * M - 8 / Real.pi ^ 2) := by ring
      linarith
    have hnonneg : 0 ≤ M * (1 + uStar ^ 2 / 2) - 2 * (1 + 2 * uStar / Real.pi) :=
      nonneg_of_mul_nonneg_right (by rw [hquad]; exact sq_nonneg _) (by positivity : 0 < 2 * M)
    linarith
  have hM_lt : M < 2.346 := by
    simp only [M]
    have h8 : 8 / Real.pi ^ 2 < 8 / (3.141592 : ℝ) ^ 2 := by
      apply div_lt_div_of_pos_left (by norm_num) (by positivity)
      nlinarith
    have hrad : 1 + 8 / Real.pi ^ 2 < (1.346 : ℝ) ^ 2 := by norm_num at h8 ⊢; linarith
    have hsqrt : Real.sqrt (1 + 8 / Real.pi ^ 2) < 1.346 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.346)]
      exact Real.sqrt_lt_sqrt (by positivity) hrad
    linarith
  exact ⟨fun u hu => c0Func_le_C0 hu,
         ⟨uStar, ⟨⟨huStar_pos, huStar_lt⟩, hC0_eq.symm, htan_eq⟩, huniq⟩,
         ⟨by rw [hC0_eq]; exact hM_ge, hM_lt⟩,
         C0_enclosure huStar_mem huStar_zero hC0_eq⟩

end ClockPeak

namespace ClockPeak

open Filter

private lemma polarRho_pos (r : ℝ) : 0 < polarRho r :=
  Real.sqrt_pos.mpr (by positivity)

private lemma polarRho_ge_sqrt2 (r : ℝ) : Real.sqrt 2 ≤ polarRho r :=
  Real.sqrt_le_sqrt (by nlinarith)

private lemma polarRho_gt_abs (r : ℝ) : |r| < polarRho r := by
  have h1 : |r| ^ 2 < 2 + r ^ 2 := by rw [sq_abs]; linarith
  have h2 := Real.sqrt_lt_sqrt (sq_nonneg |r|) h1
  rwa [Real.sqrt_sq (abs_nonneg r)] at h2

lemma polarPsi_pos (r : ℝ) : 0 < polarPsi r := by
  unfold polarPsi; linarith [polarRho_pos r]

lemma polarPsi_gt_two (r : ℝ) : 2 < polarPsi r := by
  unfold polarPsi
  have h2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith [polarRho_ge_sqrt2 r]

private lemma polarAlpha_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ polarAlpha r :=
  div_nonneg hr (le_of_lt (polarPsi_pos r))

private lemma polarAlpha_lt_one {r : ℝ} (hr : 0 ≤ r) : polarAlpha r < 1 := by
  unfold polarAlpha
  rw [div_lt_one (polarPsi_pos r)]
  unfold polarPsi
  have := polarRho_gt_abs r
  rw [abs_of_nonneg hr] at this
  linarith

private lemma polar_r_one_sub_alpha_lt_one {r : ℝ} (hr : 0 ≤ r) :
    r * (1 - polarAlpha r) < 1 := by
  unfold polarAlpha polarPsi
  have hpsi : 0 < 1 + polarRho r := polarPsi_pos r
  have hrho_pos : 0 < polarRho r := polarRho_pos r
  have hrho_sq : (polarRho r) ^ 2 = 2 + r ^ 2 := Real.sq_sqrt (by positivity)
  have hrew : r * (1 - r / (1 + polarRho r)) = r * (1 + polarRho r - r) / (1 + polarRho r) := by
    field_simp [ne_of_gt hpsi]
  rw [hrew, div_lt_one hpsi]
  by_cases hr1 : r ≤ 1
  · nlinarith [polarRho_gt_abs r, abs_of_nonneg hr]
  · push Not at hr1
    have hdiff : ((r - 1) * polarRho r) ^ 2 < (r ^ 2 - r + 1) ^ 2 := by
      have : ((r - 1) * polarRho r) ^ 2 = (r - 1) ^ 2 * (2 + r ^ 2) := by
        rw [mul_pow, hrho_sq]
      rw [this]; nlinarith
    have hlt : (r - 1) * polarRho r < r ^ 2 - r + 1 := by
      nlinarith [mul_pos (by linarith : 0 < r - 1) hrho_pos]
    linarith

private lemma polarBeta_bounds (r : ℝ) : 0 < polarBeta r ∧ polarBeta r ≤ 1 := by
  unfold polarBeta polarPsi
  have hrho : Real.sqrt 2 ≤ polarRho r := polarRho_ge_sqrt2 r
  have hrho_pos : 0 < polarRho r := polarRho_pos r
  have hpsi_pos : 0 < 1 + polarRho r := by linarith
  refine ⟨div_pos (by positivity) hpsi_pos, ?_⟩
  rw [div_le_one hpsi_pos]
  have h2 : 2 / polarRho r ≤ polarRho r := by
    rw [div_le_iff₀ hrho_pos]
    have : (polarRho r) ^ 2 = 2 + r ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith [sq_nonneg r]
  linarith

private lemma polarPsi_sq_one_sub_alpha_sq (r : ℝ) :
    (polarPsi r) ^ 2 * (1 - (polarAlpha r) ^ 2) = 1 + 2 * polarPsi r := by
  unfold polarAlpha polarPsi
  have hpsi : 1 + polarRho r ≠ 0 := ne_of_gt (polarPsi_pos r)
  have hsq : (polarRho r) ^ 2 = 2 + r ^ 2 := Real.sq_sqrt (by positivity)
  field_simp [hpsi]
  nlinarith

private lemma polar_alpha_beta_lt_half {r : ℝ} (_hr : 0 ≤ r) :
    polarAlpha r * polarBeta r < 1 / 2 := by
  unfold polarAlpha polarBeta polarPsi
  have hrho_pos : 0 < polarRho r := polarRho_pos r
  have hpsi_pos : 0 < 1 + polarRho r := by linarith
  have hsq : (polarRho r) ^ 2 = 2 + r ^ 2 := Real.sq_sqrt (by positivity)
  rw [div_mul_div_comm, div_lt_iff₀ (by positivity : 0 < (1 + polarRho r) * (1 + polarRho r))]
  -- Need: 2 * r * (1 + 2 / ρ) < (1 + ρ)^2 = 3 + r^2 + 2 ρ
  -- Equivalently: 2 r ρ + 4 r < 3 ρ + r^2 ρ + 2 (2 + r^2)
  have hmul : 2 * r * (1 + 2 / polarRho r) < (1 + polarRho r) * (1 + polarRho r) := by
    have hkey : 0 < (polarRho r) * ((1 + polarRho r) ^ 2 - 2 * r * (1 + 2 / polarRho r)) := by
      have hid : (polarRho r) * ((1 + polarRho r) ^ 2 - 2 * r * (1 + 2 / polarRho r)) =
          polarRho r * (r - 1) ^ 2 + 2 * (polarRho r + r ^ 2 - 2 * r + 2) := by
        field_simp [ne_of_gt hrho_pos]
        nlinarith [hsq]
      rw [hid]
      have h1 : 0 ≤ polarRho r * (r - 1) ^ 2 := mul_nonneg (le_of_lt hrho_pos) (sq_nonneg _)
      have h2 : 0 < polarRho r + r ^ 2 - 2 * r + 2 := by nlinarith [sq_nonneg (r - 1), hrho_pos]
      linarith
    have hpos : 0 < (1 + polarRho r) ^ 2 - 2 * r * (1 + 2 / polarRho r) :=
      pos_of_mul_pos_right hkey (le_of_lt hrho_pos)
    nlinarith
  linarith

private lemma polar_psi_alpha_sq_beta_lt {r : ℝ} (_hr : 0 ≤ r) :
    polarPsi r * (polarAlpha r) ^ 2 * polarBeta r < 1.55 := by
  unfold polarAlpha polarBeta polarPsi
  have hrho_pos : 0 < polarRho r := polarRho_pos r
  have hpsi_pos : 0 < 1 + polarRho r := by linarith
  have hsq : (polarRho r) ^ 2 = 2 + r ^ 2 := Real.sq_sqrt (by positivity)
  have hrew : (1 + polarRho r) * (r / (1 + polarRho r)) ^ 2 * ((1 + 2 / polarRho r) / (1 + polarRho r)) =
      r ^ 2 * (1 + 2 / polarRho r) / (1 + polarRho r) ^ 2 := by
    field_simp [ne_of_gt hpsi_pos]
  rw [hrew]
  -- Bound r^2 / (1 + ρ)^2 ≤ 1 and 2 r^2 / (ρ (1 + ρ)^2) ≤ 2 r^2 / ρ^3 < 0.55
  have h1 : r ^ 2 / (1 + polarRho r) ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hpsi_pos)]
    nlinarith [hrho_pos, hsq]
  have h2 : 2 * r ^ 2 / (polarRho r * (1 + polarRho r) ^ 2) < 0.55 := by
    have hden_gt : polarRho r ^ 3 < polarRho r * (1 + polarRho r) ^ 2 := by
      nlinarith [sq_pos_of_pos hrho_pos, hrho_pos]
    have hcube : 2 * r ^ 2 < 0.55 * polarRho r ^ 3 := by
      -- Since r^2 = ρ^2 - 2, need 0.55 ρ^3 - 2 ρ^2 + 4 > 0 for ρ ≥ √2.
      -- Note: 0.55 ρ^3 - 2 ρ^2 + 4 = (0.55 ρ - 2/3) ... check directly:
      -- ρ^3 ≥ 6 ρ - 4√6? Better: (11/20) ρ^3 - 2 ρ^2 + 4 > 0 for ALL ρ ≥ 0!
      -- At ρ = 80/33 ≈ 2.424: (11/20)(80/33)^3 - 2(80/33)^2 + 4 = 4 - (2/3)(80/33)^2 ≈ 4 - 3.918 = +0.082 > 0!
      -- Verify via AM-GM / explicit square:
      -- 0.55 ρ^3 - 2 ρ^2 + 4 = (0.55 ρ + 0.65) (ρ - 2.4)^2 + 0.144 ρ + 0.256 > 0!
      have hpoly : (0.55 : ℝ) * (polarRho r) ^ 3 - 2 * (polarRho r) ^ 2 + 4 =
          (11 / 20 : ℝ) * (polarRho r - 80 / 33) ^ 2 * (polarRho r + 40 / 33) + 268 / 3267 := by
        ring
      have hr2 : r ^ 2 = (polarRho r) ^ 2 - 2 := by linarith
      rw [hr2]
      have hterm_nn : 0 ≤ (11 / 20 : ℝ) * (polarRho r - 80 / 33) ^ 2 * (polarRho r + 40 / 33) := by
        positivity
      linarith
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hsplit : r ^ 2 * (1 + 2 / polarRho r) / (1 + polarRho r) ^ 2 =
      r ^ 2 / (1 + polarRho r) ^ 2 + 2 * r ^ 2 / (polarRho r * (1 + polarRho r) ^ 2) := by
    field_simp [ne_of_gt hrho_pos, ne_of_gt hpsi_pos]
  linarith

private lemma cConst_bounds : (0.636 : ℝ) < cConst ∧ cConst < (0.637 : ℝ) := by
  unfold cConst
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ Real.pi_pos]; linarith
  · rw [div_lt_iff₀ Real.pi_pos]; linarith

private lemma polarG_abs_bound_on_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ Real.pi / 2) :
    0 ≤ Real.sin u - cConst * u ∧ Real.sin u - cConst * u < 0.22 := by
  -- f(u) = sin u - c u on [0, π/2]: concave, f(0) = f(π/2) = 0, max at arccos c
  let f : ℝ → ℝ := fun t => Real.sin t - cConst * t
  have hdf : ∀ t, HasDerivAt f (Real.cos t - cConst) t := fun t =>
    (Real.hasDerivAt_sin t).sub (by simpa using (hasDerivAt_id t).const_mul cConst)
  have hc_lt1 : cConst < 1 := by linarith [cConst_bounds.2]
  have hc_pos : 0 < cConst := by linarith [cConst_bounds.1]
  let u0 : ℝ := Real.arccos cConst
  have hu0_mem : u0 ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (le_of_lt hc_pos)⟩
  have hcos_u0 : Real.cos u0 = cConst := Real.cos_arccos (by linarith) (le_of_lt hc_lt1)
  have hinc : MonotoneOn f (Set.Icc 0 u0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u0)
    · exact (continuous_iff_continuousAt.mpr fun t => (hdf t).continuousAt).continuousOn
    · exact fun t _ => (hdf t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hdf t).deriv]
      have ht' := interior_subset ht
      have hcos_ge : Real.cos u0 ≤ Real.cos t :=
        Real.strictAntiOn_cos.antitoneOn ⟨ht'.1, le_trans ht'.2 (by linarith [hu0_mem.2, Real.pi_pos])⟩
          ⟨hu0_mem.1, by linarith [hu0_mem.2, Real.pi_pos]⟩ ht'.2
      linarith [hcos_u0]
  have hdec : AntitoneOn f (Set.Icc u0 (Real.pi / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc u0 (Real.pi / 2))
    · exact (continuous_iff_continuousAt.mpr fun t => (hdf t).continuousAt).continuousOn
    · exact fun t _ => (hdf t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hdf t).deriv]
      have ht' := interior_subset ht
      have hcos_le : Real.cos t ≤ Real.cos u0 :=
        Real.strictAntiOn_cos.antitoneOn ⟨hu0_mem.1, by linarith [hu0_mem.2, Real.pi_pos]⟩
          ⟨le_trans hu0_mem.1 ht'.1, by linarith [ht'.2, Real.pi_pos]⟩ ht'.1
      linarith [hcos_u0]
  have hf0 : f 0 = 0 := by simp [f]
  have hf_half : f (Real.pi / 2) = 0 := by
    simp only [f, cConst, Real.sin_pi_div_two]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi]; ring
  constructor
  · rcases le_total u u0 with h | h
    · linarith [hinc ⟨le_rfl, hu0_mem.1⟩ ⟨hu0, h⟩ hu0, hf0]
    · linarith [hdec ⟨h, hu1⟩ ⟨hu0_mem.2, le_rfl⟩ hu1, hf_half]
  · have hle_max : f u ≤ f u0 := by
      rcases le_total u u0 with h | h
      · exact hinc ⟨hu0, h⟩ ⟨hu0_mem.1, le_rfl⟩ h
      · exact hdec ⟨le_rfl, hu0_mem.2⟩ ⟨h, hu1⟩ h
    -- Bound f u0 = √(1 - c^2) - c * arccos c < 0.22
    have hsin_u0 : Real.sin u0 = Real.sqrt (1 - cConst ^ 2) :=
      Real.sin_arccos cConst
    have hsin_lt : Real.sin u0 < 0.772 := by
      rw [hsin_u0, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.772)]
      apply Real.sqrt_lt_sqrt (by nlinarith [cConst_bounds.2])
      nlinarith [cConst_bounds.1]
    have hu0_gt : (0.88 : ℝ) < u0 := by
      -- cos 0.88 > 1 - 0.88^2/2 + 0.88^4/24 - 0.88^6/720 > 0.637 > cConst = cos u0
      have hcos88 : Real.cos (0.88 : ℝ) > cConst := by
        have h1 : (1 : ℝ) - (0.88 : ℝ) ^ 2 / 2 + (0.88 : ℝ) ^ 4 / 24 - (0.88 : ℝ) ^ 6 / 720 ≤
            Real.cos 0.88 := by
          -- Reuse cos ≥ 1 - x^2/2 + x^4/24 - x^6/720 on [0, 1] via 6-step monotone?
          -- Even faster: Real.cos_gt_one_sub_sq_div_two? Wait: 1 - 0.88^2/2 = 0.6128 (too small),
          -- so prove 1 - x^2/2 + x^4/24 - x^6/720 ≤ cos x directly on [0, 1]:
          have hstep : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
              1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
            intro x hx0 hx1
            have := Real.cos_bound (show |x| ≤ 1 by rw [abs_of_nonneg hx0]; exact hx1)
            -- Real.cos_bound gives |cos x - (1 - x^2/2 + x^4/24)| ≤ |x|^6 / 720? Let's use 4-step deriv!
            -- Actually check: 1 - 0.88^2/2 + 0.88^4/24 = 0.637787..., |cos - (1-x^2/2+x^4/24)| ≤ 0.88^6/720 = 0.000645
            -- Wait: 0.637787 - 0.000645 = 0.63714 > 0.637!
            have hle : ∀ (g dg : ℝ → ℝ), (∀ t, HasDerivAt g (dg t) t) →
                (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ dg t) → g 0 = 0 → ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t := by
              intro g dg hdg hnn hg0 t ht
              have hm : MonotoneOn g (Set.Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
                (continuous_iff_continuousAt.mpr fun s => (hdg s).continuousAt).continuousOn
                (fun s _ => (hdg s).differentiableAt.differentiableWithinAt)
                (fun s hs => by rw [(hdg s).deriv]; exact hnn s (interior_subset hs))
              linarith [hm ⟨le_rfl, zero_le_one⟩ ht ht.1]
            have ha1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 1 - Real.cos t := fun t _ => by linarith [Real.cos_le_one t]
            have ha2 := hle (fun t => t - Real.sin t) _ (fun t => (hasDerivAt_id' t).sub (Real.hasDerivAt_sin t)) ha1 (by simp)
            have ha3 := hle (fun t => Real.cos t - (1 - t ^ 2 / 2)) _
              (fun t => by convert (Real.hasDerivAt_cos t).sub ((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 2)) using 1; ring)
              ha2 (by simp)
            have ha4 := hle (fun t => Real.sin t - (t - t ^ 3 / 6)) _
              (fun t => by convert (Real.hasDerivAt_sin t).sub ((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)) using 1; ring)
              ha3 (by simp)
            have ha5 := hle (fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) _
              (fun t => by convert (((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t) using 1; ring)
              ha4 (by simp)
            have ha6 := hle (fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) _
              (fun t => by convert (((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t) using 1; ring)
              ha5 (by simp)
            have ha7 := hle (fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) _
              (fun t => by convert (Real.hasDerivAt_cos t).sub ((((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)) using 1; ring)
              ha6 (by simp)
            linarith [ha7 x ⟨hx0, hx1⟩]
          exact hstep 0.88 (by norm_num) (by norm_num)
        have hnum : (0.6371 : ℝ) < 1 - (0.88 : ℝ) ^ 2 / 2 + (0.88 : ℝ) ^ 4 / 24 - (0.88 : ℝ) ^ 6 / 720 := by
          norm_num
        linarith [cConst_bounds.2]
      by_contra hle
      push Not at hle
      have hcos_le : Real.cos 0.88 ≤ Real.cos u0 :=
        Real.strictAntiOn_cos.antitoneOn ⟨hu0_mem.1, by linarith [hu0_mem.2, Real.pi_pos]⟩
          ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ hle
      linarith [hcos_u0]
    have hf_u0_lt : f u0 < 0.22 := by
      simp only [f]
      nlinarith [cConst_bounds.1]
    exact lt_of_le_of_lt hle_max hf_u0_lt

private lemma polarG_abs_lt (x y : ℝ) : |polarG x y| < 0.22 := by
  unfold polarG
  split_ifs with hx hpos
  · norm_num
  · have hr : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
    let θ := Real.arctan (y / x)
    have hθ_lt : |θ| < Real.pi / 2 := abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    have hsin : Real.sin θ = y / Real.sqrt (x ^ 2 + y ^ 2) := by
      rw [Real.sin_arctan]
      have h1 : 1 + (y / x) ^ 2 = (x ^ 2 + y ^ 2) / x ^ 2 := by field_simp [ne_of_gt hpos]
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hpos)]
      field_simp [ne_of_gt hpos, ne_of_gt hr]
    rw [one_mul, ← hsin]
    rcases le_total 0 θ with hθ0 | hθ0
    · have hb := polarG_abs_bound_on_Icc hθ0 (le_of_lt (abs_lt.mp hθ_lt).2)
      rw [abs_of_nonneg hb.1]; exact hb.2
    · have hb := polarG_abs_bound_on_Icc (neg_nonneg.mpr hθ0) (by linarith [(abs_lt.mp hθ_lt).1])
      have heq : Real.sin θ - cConst * θ = -(Real.sin (-θ) - cConst * (-θ)) := by
        rw [Real.sin_neg]; ring
      rw [heq, abs_neg, abs_of_nonneg hb.1]; exact hb.2
  · have hneg : x < 0 := lt_of_le_of_ne (not_lt.mp hpos) hx
    have hr : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
    let θ := Real.arctan (y / x)
    have hθ_lt : |θ| < Real.pi / 2 := abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    have hsin : Real.sin θ = -y / Real.sqrt (x ^ 2 + y ^ 2) := by
      rw [Real.sin_arctan]
      have h1 : 1 + (y / x) ^ 2 = (x ^ 2 + y ^ 2) / x ^ 2 := by field_simp [ne_of_lt hneg]
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs, abs_of_neg hneg]
      field_simp [ne_of_lt hneg, ne_of_gt hr]
    have hlhs : (-1 : ℝ) * y / Real.sqrt (x ^ 2 + y ^ 2) - cConst * θ = Real.sin θ - cConst * θ := by
      rw [hsin]; ring
    rw [hlhs]
    rcases le_total 0 θ with hθ0 | hθ0
    · have hb := polarG_abs_bound_on_Icc hθ0 (le_of_lt (abs_lt.mp hθ_lt).2)
      rw [abs_of_nonneg hb.1]; exact hb.2
    · have hb := polarG_abs_bound_on_Icc (neg_nonneg.mpr hθ0) (by linarith [(abs_lt.mp hθ_lt).1])
      have heq : Real.sin θ - cConst * θ = -(Real.sin (-θ) - cConst * (-θ)) := by
        rw [Real.sin_neg]; ring
      rw [heq, abs_neg, abs_of_nonneg hb.1]; exact hb.2

lemma polar_pointwise_bound (z : ℝ × ℝ) :
    |2 * z.1 + (polarH z).1| - dot2 (polarH z) (rotJ z) ≤ C0 := by
  have hC0_pos : 0 ≤ C0 := by linarith [constant_C0_properties_proof.2.2.2.1]
  rcases z with ⟨x, y⟩
  by_cases hx : x = 0
  · simp [polarH, polarG, polarP, dot2, rotJ, hx, hC0_pos]
  · set r := Real.sqrt (x ^ 2 + y ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    have hpsi_pos : 0 < polarPsi r := polarPsi_pos r
    -- Exact algebraic simplification: (polarH (x, y)).1 = -(2 / ψ) * c * x * arctan (y / x)
    have hHx : (polarH (x, y)).1 = -(2 / polarPsi r) * cConst * x * Real.arctan (y / x) := by
      unfold polarH polarG polarP
      simp only [hx, ite_false]
      split_ifs with hpos
      · rw [abs_of_pos hpos]; ring
      · have hneg : x < 0 := lt_of_le_of_ne (not_lt.mp hpos) hx
        rw [abs_of_neg hneg]; ring
    -- Exact H · J z = (2 / ψ) * |x| * r = 2 * α * |x|
    have hHJ : dot2 (polarH (x, y)) (rotJ (x, y)) = 2 * polarAlpha r * |x| := by
      unfold polarH polarP polarAlpha dot2 rotJ
      simp only [hx, ite_false]
      have h1 : 2 / polarPsi r * (polarG x y * x - |x| / r * y) * -y +
          2 / polarPsi r * (polarG x y * y + |x| / r * x) * x =
          (2 / polarPsi r) * (|x| / r) * (x ^ 2 + y ^ 2) := by ring
      change 2 / polarPsi r * (polarG x y * x - |x| / r * y) * -y +
          2 / polarPsi r * (polarG x y * y + |x| / r * x) * x = 2 * (r / polarPsi r) * |x|
      rw [h1, ← hr_sq]
      field_simp [ne_of_gt hr_pos, ne_of_gt hpsi_pos]
    set u := |Real.arctan (y / x)|
    have hu_mem : u ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
      ⟨abs_nonneg _, le_of_lt (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩)⟩
    have hcos_u : Real.cos u = |x| / r := by
      simp only [u, Real.cos_abs, Real.cos_arctan]
      have h1 : 1 + (y / x) ^ 2 = (x ^ 2 + y ^ 2) / x ^ 2 := by field_simp [hx]
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs]
      change 1 / (r / |x|) = |x| / r
      field_simp [abs_ne_zero.mpr hx, ne_of_gt hr_pos]
    have habs_Hx : |(polarH (x, y)).1| = 2 * polarAlpha r * (|x| / r) * cConst * u := by
      rw [hHx, abs_mul, abs_mul, abs_mul, abs_neg,
          abs_of_pos (div_pos two_pos hpsi_pos),
          abs_of_pos (by unfold cConst; positivity : 0 < cConst)]
      unfold polarAlpha
      field_simp [ne_of_gt hr_pos, ne_of_gt hpsi_pos]
      ring
    have htri : |2 * x + (polarH (x, y)).1| ≤ 2 * |x| + |(polarH (x, y)).1| := by
      calc |2 * x + (polarH (x, y)).1| ≤ |2 * x| + |(polarH (x, y)).1| := abs_add_le _ _
        _ = 2 * |x| + |(polarH (x, y)).1| := by rw [abs_mul, abs_of_pos two_pos]
    have hα_lt := polarAlpha_lt_one (le_of_lt hr_pos)
    have hrα_lt := polar_r_one_sub_alpha_lt_one (le_of_lt hr_pos)
    have hstep : |2 * x + (polarH (x, y)).1| - dot2 (polarH (x, y)) (rotJ (x, y)) ≤ c0Func u := by
      have hlhs : 2 * |x| + |(polarH (x, y)).1| - dot2 (polarH (x, y)) (rotJ (x, y)) =
          2 * (|x| / r) * (r * (1 - polarAlpha r) + polarAlpha r * cConst * u) := by
        rw [habs_Hx, hHJ]
        field_simp [ne_of_gt hr_pos]; ring
      have hinner : r * (1 - polarAlpha r) + polarAlpha r * cConst * u ≤ 1 + cConst * u := by
        have hc_nn : 0 ≤ cConst * u := mul_nonneg (by unfold cConst; positivity) hu_mem.1
        nlinarith
      have hc0_eq : c0Func u = 2 * (|x| / r) * (1 + cConst * u) := by
        unfold c0Func cConst; rw [hcos_u]; ring
      have hfac : 0 ≤ 2 * (|x| / r) := by positivity
      linarith [mul_le_mul_of_nonneg_left hinner hfac]
    exact le_trans hstep (c0Func_le_C0 hu_mem)

lemma polarG_abs_le_two (x y : ℝ) : |polarG x y| ≤ 2 := by
  linarith [polarG_abs_lt x y]

lemma polarP_abs_le_one (x y : ℝ) : |polarP x y| ≤ 1 := by
  unfold polarP
  split_ifs with hx
  · norm_num
  · rw [abs_div, abs_abs, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
    have : |x| = Real.sqrt (x ^ 2) := (Real.sqrt_sq_eq_abs x).symm
    rw [this]; exact Real.sqrt_le_sqrt (by nlinarith)

private lemma polarG_continuousAt_seam {y : ℝ} (hy : y ≠ 0) :
    ContinuousAt (fun z : ℝ × ℝ => polarG z.1 z.2) (0, y) := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hy_pos : 0 < |y| := abs_pos.mpr hy
  refine ⟨min (|y| / 2) (ε * |y| / 8), lt_min (by positivity) (by positivity), ?_⟩
  intro z hz
  have hz_dist : max |z.1 - 0| |z.2 - y| < min (|y| / 2) (ε * |y| / 8) := by
    simpa [Prod.dist_eq, Real.dist_eq] using hz
  have hx_lt1 : |z.1| < |y| / 2 := by
    have := lt_of_le_of_lt (le_max_left _ _) hz_dist
    simpa using lt_of_lt_of_le this (min_le_left _ _)
  have hx_lt2 : |z.1| < ε * |y| / 8 := by
    have := lt_of_le_of_lt (le_max_left _ _) hz_dist
    simpa using lt_of_lt_of_le this (min_le_right _ _)
  have hy_lt1 : |z.2 - y| < |y| / 2 :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hz_dist) (min_le_left _ _)
  have hz2_ge : |y| / 2 < |z.2| := by
    have := abs_sub_abs_le_abs_sub y z.2
    rw [abs_sub_comm] at this
    linarith
  have hz2_ne : z.2 ≠ 0 := abs_pos.mp (by linarith)
  simp only [Real.dist_eq, polarG, ite_true, sub_zero]
  by_cases hx0 : z.1 = 0
  · simpa [hx0] using hε
  · simp only [hx0, ite_false]
    -- Show |sgn(x) y / r - c arctan(y/x)| ≤ (1 + c) * |x| / |z.2| < ε
    set x := z.1
    set w := z.2
    set r := Real.sqrt (x ^ 2 + w ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr_ge : |w| ≤ r := by
      rw [← Real.sqrt_sq_eq_abs w]; exact Real.sqrt_le_sqrt (by nlinarith)
    have hpos_ratio : 0 < |w| / |x| := div_pos (abs_pos.mpr hz2_ne) (abs_pos.mpr hx0)
    have harctan_inv : Real.arctan (|w| / |x|) = Real.pi / 2 - Real.arctan (|x| / |w|) := by
      have h := Real.arctan_inv_of_pos hpos_ratio
      rw [inv_div] at h; linarith
    have harctan_bound : |Real.arctan (|x| / |w|)| ≤ |x| / |w| := by
      have hnn : 0 ≤ |x| / |w| := div_nonneg (abs_nonneg _) (abs_nonneg _)
      rw [abs_of_nonneg (Real.arctan_nonneg.mpr hnn)]
      -- arctan t ≤ t for t ≥ 0
      have hmono : MonotoneOn (fun t => t - Real.arctan t) (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact (continuous_id.sub Real.continuous_arctan).continuousOn
        · exact fun t _ => ((hasDerivAt_id' t).sub (Real.hasDerivAt_arctan t)).differentiableAt.differentiableWithinAt
        · intro t _
          have hd : HasDerivAt (fun s => s - Real.arctan s) (1 - 1 / (1 + t ^ 2)) t :=
            (hasDerivAt_id' t).sub (Real.hasDerivAt_arctan t)
          rw [hd.deriv]
          have : 1 / (1 + t ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
          linarith
      have h0 := hmono (Set.mem_Ici.mpr le_rfl) hnn hnn
      simp only [Real.arctan_zero, sub_zero] at h0
      linarith
    have h1_sub : 0 ≤ 1 - |w| / r ∧ 1 - |w| / r ≤ |x| / |w| := by
      constructor
      · rw [sub_nonneg, div_le_one hr_pos]; exact hr_ge
      · have hdiff : r - |w| ≤ |x| := by
          have : r ≤ |x| + |w| := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ |x| + |w|)]
            apply Real.sqrt_le_sqrt
            have : (|x| + |w|) ^ 2 = x ^ 2 + w ^ 2 + 2 * |x| * |w| := by
              rw [add_sq, sq_abs, sq_abs]; ring
            nlinarith [mul_nonneg (abs_nonneg x) (abs_nonneg w)]
          linarith
        calc 1 - |w| / r = (r - |w|) / r := by field_simp [ne_of_gt hr_pos]
          _ ≤ |x| / r := div_le_div_of_nonneg_right hdiff (le_of_lt hr_pos)
          _ ≤ |x| / |w| := div_le_div_of_nonneg_left (abs_nonneg x) (abs_pos.mpr hz2_ne) hr_ge
    -- Combine signs for all 4 quadrants
    have habs_val : |(if 0 < x then (1 : ℝ) else -1) * w / r - cConst * Real.arctan (w / x)| ≤
        2 * (|x| / |w|) := by
      have hc_le : cConst ≤ 1 := by linarith [cConst_bounds.2]
      have hpi : cConst * (Real.pi / 2) = 1 := by
        unfold cConst; field_simp [ne_of_gt Real.pi_pos]
      have hsign_eq : |(if 0 < x then (1 : ℝ) else -1) * w / r - cConst * Real.arctan (w / x)| =
          |(|w| / r) - cConst * Real.arctan (|w| / |x|)| := by
        rcases lt_or_gt_of_ne hx0 with hxneg | hxpos <;> rcases lt_or_gt_of_ne hz2_ne with hwneg | hwpos
        · have : ¬ (0 < x) := not_lt.mpr (le_of_lt hxneg)
          simp only [this, ite_false, abs_of_neg hxneg, abs_of_neg hwneg, neg_div_neg_eq]
          congr 1; ring
        · have : ¬ (0 < x) := not_lt.mpr (le_of_lt hxneg)
          simp only [this, ite_false, abs_of_neg hxneg, abs_of_pos hwpos]
          have hdiv : w / x = -(w / -x) := by field_simp [ne_of_lt hxneg]
          rw [hdiv, Real.arctan_neg, ← abs_neg]
          congr 1; ring
        · simp only [hxpos, ite_true, abs_of_pos hxpos, abs_of_neg hwneg]
          have hdiv : w / x = -(-w / x) := by field_simp [ne_of_gt hxpos]
          rw [hdiv, Real.arctan_neg, ← abs_neg]
          congr 1; ring
        · simp only [hxpos, ite_true, abs_of_pos hxpos, abs_of_pos hwpos]
          congr 1; ring
      rw [hsign_eq, harctan_inv, mul_sub, hpi]
      have hrew : |w| / r - (1 - cConst * Real.arctan (|x| / |w|)) =
          -(1 - |w| / r) + cConst * Real.arctan (|x| / |w|) := by ring
      rw [hrew]
      have htri := abs_add_le (-(1 - |w| / r)) (cConst * Real.arctan (|x| / |w|))
      rw [abs_neg, abs_of_nonneg h1_sub.1, abs_mul,
          abs_of_pos (by unfold cConst; positivity : 0 < cConst)] at htri
      have hc_mul : cConst * |Real.arctan (|x| / |w|)| ≤ 1 * (|x| / |w|) :=
        mul_le_mul hc_le harctan_bound (abs_nonneg _) zero_le_one
      linarith [h1_sub.2]
    have hfinal : 2 * (|x| / |w|) < ε := by
      have h1 : |x| / |w| < |x| / (|y| / 2) :=
        div_lt_div_of_pos_left (abs_pos.mpr hx0) (by positivity) hz2_ge
      have h2 : 2 * (|x| / (|y| / 2)) = 4 * |x| / |y| := by field_simp [ne_of_gt hy_pos]; ring
      have h3 : 4 * |x| / |y| < ε := by
        rw [div_lt_iff₀ hy_pos]
        have hpos_ey : 0 < ε * |y| := mul_pos hε hy_pos
        linarith [hx_lt2]
      linarith
    exact lt_of_le_of_lt habs_val hfinal

lemma polarPhi_continuous : Continuous polarPhi := by
  have hr_cont : Continuous (fun z : ℝ × ℝ => Real.sqrt (z.1 ^ 2 + z.2 ^ 2)) :=
    Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  have hpsi_cont : Continuous (fun z : ℝ × ℝ => polarPsi (Real.sqrt (z.1 ^ 2 + z.2 ^ 2))) := by
    unfold polarPsi polarRho
    exact continuous_const.add (Real.continuous_sqrt.comp (continuous_const.add (hr_cont.pow 2)))
  rw [continuous_iff_continuousAt]
  intro ⟨x, y⟩
  by_cases hx : x ≠ 0
  · have hcont_G : ContinuousAt (fun z : ℝ × ℝ => polarG z.1 z.2) (x, y) := by
      rcases lt_or_gt_of_ne hx with hxneg | hxpos
      · have h_ev : (fun z : ℝ × ℝ => polarG z.1 z.2) =ᶠ[nhds (x, y)]
            fun z => (-1 : ℝ) * z.2 / Real.sqrt (z.1 ^ 2 + z.2 ^ 2) - cConst * Real.arctan (z.2 / z.1) := by
          filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hxneg] with z hz
          simp [polarG, ne_of_lt hz, not_lt.mpr (le_of_lt hz)]
        rw [continuousAt_congr h_ev]
        have hr_ne : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        exact (((continuousAt_const.mul continuousAt_snd).div hr_cont.continuousAt hr_ne).sub
          (continuousAt_const.mul (Real.continuous_arctan.continuousAt.comp
            (continuousAt_snd.div continuousAt_fst hx))))
      · have h_ev : (fun z : ℝ × ℝ => polarG z.1 z.2) =ᶠ[nhds (x, y)]
            fun z => (1 : ℝ) * z.2 / Real.sqrt (z.1 ^ 2 + z.2 ^ 2) - cConst * Real.arctan (z.2 / z.1) := by
          filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hxpos] with z hz
          simp [polarG, ne_of_gt hz, hz]
        rw [continuousAt_congr h_ev]
        have hr_ne : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        exact (((continuousAt_const.mul continuousAt_snd).div hr_cont.continuousAt hr_ne).sub
          (continuousAt_const.mul (Real.continuous_arctan.continuousAt.comp
            (continuousAt_snd.div continuousAt_fst hx))))
    have hpref : ContinuousAt (fun z : ℝ × ℝ =>
        2 * (z.1 ^ 2 + z.2 ^ 2) / polarPsi (Real.sqrt (z.1 ^ 2 + z.2 ^ 2))) (x, y) :=
      (continuousAt_const.mul ((continuousAt_fst.pow 2).add (continuousAt_snd.pow 2))).div
        hpsi_cont.continuousAt (ne_of_gt (polarPsi_pos _))
    exact hpref.mul hcont_G
  · push Not at hx; subst hx
    by_cases hy : y = 0
    · subst hy
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min 1 (Real.sqrt (ε / 4)), lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity)), ?_⟩
      intro z hz
      have hz_dist : max |z.1| |z.2| < min 1 (Real.sqrt (ε / 4)) := by
        simpa [Prod.dist_eq, Real.dist_eq] using hz
      have h1 : |z.1| < Real.sqrt (ε / 4) := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hz_dist) (min_le_right _ _)
      have h2 : |z.2| < Real.sqrt (ε / 4) := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hz_dist) (min_le_right _ _)
      have hsq1 : z.1 ^ 2 < ε / 4 := by
        have := sq_lt_sq' (by linarith [abs_nonneg z.1]) h1
        rwa [sq_abs, Real.sq_sqrt (by positivity)] at this
      have hsq2 : z.2 ^ 2 < ε / 4 := by
        have := sq_lt_sq' (by linarith [abs_nonneg z.2]) h2
        rwa [sq_abs, Real.sq_sqrt (by positivity)] at this
      have h0 : polarPhi (0, 0) = 0 := by simp [polarPhi, polarG]
      rw [Real.dist_eq, h0, sub_zero]
      unfold polarPhi
      rw [abs_mul, abs_div]
      have hpsi_gt2 : 2 < polarPsi (Real.sqrt (z.1 ^ 2 + z.2 ^ 2)) := polarPsi_gt_two _
      have hfac : |2 * (z.1 ^ 2 + z.2 ^ 2)| / |polarPsi (Real.sqrt (z.1 ^ 2 + z.2 ^ 2))| ≤
          z.1 ^ 2 + z.2 ^ 2 := by
        rw [abs_of_nonneg (by positivity), abs_of_pos (polarPsi_pos _), div_le_iff₀ (polarPsi_pos _)]
        nlinarith [sq_nonneg z.1, sq_nonneg z.2]
      have hG := polarG_abs_le_two z.1 z.2
      have hprod : |2 * (z.1 ^ 2 + z.2 ^ 2)| / |polarPsi (Real.sqrt (z.1 ^ 2 + z.2 ^ 2))| * |polarG z.1 z.2| ≤
          (z.1 ^ 2 + z.2 ^ 2) * 2 :=
        mul_le_mul hfac hG (abs_nonneg _) (by positivity)
      linarith
    · have hpref : ContinuousAt (fun z : ℝ × ℝ =>
          2 * (z.1 ^ 2 + z.2 ^ 2) / polarPsi (Real.sqrt (z.1 ^ 2 + z.2 ^ 2))) (0, y) :=
        (continuousAt_const.mul ((continuousAt_fst.pow 2).add (continuousAt_snd.pow 2))).div
          hpsi_cont.continuousAt (ne_of_gt (polarPsi_pos _))
      exact hpref.mul (polarG_continuousAt_seam hy)

lemma polarH_continuous : Continuous polarH := by
  have hr_cont : Continuous (fun z : ℝ × ℝ => Real.sqrt (z.1 ^ 2 + z.2 ^ 2)) :=
    Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  have hpsi_cont : Continuous (fun z : ℝ × ℝ => polarPsi (Real.sqrt (z.1 ^ 2 + z.2 ^ 2))) := by
    unfold polarPsi polarRho
    exact continuous_const.add (Real.continuous_sqrt.comp (continuous_const.add (hr_cont.pow 2)))
  rw [continuous_iff_continuousAt]
  intro ⟨x, y⟩
  by_cases hx : x ≠ 0
  · have hcont_G : ContinuousAt (fun z : ℝ × ℝ => polarG z.1 z.2) (x, y) := by
      rcases lt_or_gt_of_ne hx with hxneg | hxpos
      · have h_ev : (fun z : ℝ × ℝ => polarG z.1 z.2) =ᶠ[nhds (x, y)]
            fun z => (-1 : ℝ) * z.2 / Real.sqrt (z.1 ^ 2 + z.2 ^ 2) - cConst * Real.arctan (z.2 / z.1) := by
          filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hxneg] with z hz
          simp [polarG, ne_of_lt hz, not_lt.mpr (le_of_lt hz)]
        rw [continuousAt_congr h_ev]
        have hr_ne : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        exact (((continuousAt_const.mul continuousAt_snd).div hr_cont.continuousAt hr_ne).sub
          (continuousAt_const.mul (Real.continuous_arctan.continuousAt.comp
            (continuousAt_snd.div continuousAt_fst hx))))
      · have h_ev : (fun z : ℝ × ℝ => polarG z.1 z.2) =ᶠ[nhds (x, y)]
            fun z => (1 : ℝ) * z.2 / Real.sqrt (z.1 ^ 2 + z.2 ^ 2) - cConst * Real.arctan (z.2 / z.1) := by
          filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hxpos] with z hz
          simp [polarG, ne_of_gt hz, hz]
        rw [continuousAt_congr h_ev]
        have hr_ne : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        exact (((continuousAt_const.mul continuousAt_snd).div hr_cont.continuousAt hr_ne).sub
          (continuousAt_const.mul (Real.continuous_arctan.continuousAt.comp
            (continuousAt_snd.div continuousAt_fst hx))))
    have hcont_P : ContinuousAt (fun z : ℝ × ℝ => polarP z.1 z.2) (x, y) := by
      have h_ev : (fun z : ℝ × ℝ => polarP z.1 z.2) =ᶠ[nhds (x, y)]
          fun z => |z.1| / Real.sqrt (z.1 ^ 2 + z.2 ^ 2) := by
        filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds hx] with z hz
        have hz' : z.1 ≠ 0 := hz
        simp [polarP, hz']
      rw [continuousAt_congr h_ev]
      have hr_ne : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      exact (continuous_abs.comp continuous_fst).continuousAt.div hr_cont.continuousAt hr_ne
    have hs : ContinuousAt (fun z : ℝ × ℝ => 2 / polarPsi (Real.sqrt (z.1 ^ 2 + z.2 ^ 2))) (x, y) :=
      continuousAt_const.div hpsi_cont.continuousAt (ne_of_gt (polarPsi_pos _))
    exact ContinuousAt.prodMk
      (hs.mul ((hcont_G.mul continuousAt_fst).sub (hcont_P.mul continuousAt_snd)))
      (hs.mul ((hcont_G.mul continuousAt_snd).add (hcont_P.mul continuousAt_fst)))
  · push Not at hx; subst hx
    by_cases hy : y = 0
    · subst hy
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε / 4, by positivity, ?_⟩
      intro z hz
      have hz_dist : max |z.1| |z.2| < ε / 4 := by
        simpa [Prod.dist_eq, Real.dist_eq] using hz
      have h1 : |z.1| < ε / 4 := lt_of_le_of_lt (le_max_left _ _) hz_dist
      have h2 : |z.2| < ε / 4 := lt_of_le_of_lt (le_max_right _ _) hz_dist
      have hs_le : 2 / polarPsi (Real.sqrt (z.1 ^ 2 + z.2 ^ 2)) < 1 := by
        rw [div_lt_one (polarPsi_pos _)]; exact polarPsi_gt_two _
      have hs_pos : 0 < 2 / polarPsi (Real.sqrt (z.1 ^ 2 + z.2 ^ 2)) :=
        div_pos two_pos (polarPsi_pos _)
      have hG := polarG_abs_le_two z.1 z.2
      have hP := polarP_abs_le_one z.1 z.2
      have hH0 : polarH (0, 0) = (0, 0) := by simp [polarH, polarG, polarP]
      rw [Prod.dist_eq, max_lt_iff, hH0]
      simp only [Real.dist_eq, sub_zero]
      unfold polarH
      constructor
      · rw [abs_mul, abs_of_pos hs_pos]
        have htri := abs_sub (polarG z.1 z.2 * z.1) (polarP z.1 z.2 * z.2)
        rw [abs_mul, abs_mul] at htri
        have hm1 : |polarG z.1 z.2| * |z.1| ≤ 2 * |z.1| := mul_le_mul_of_nonneg_right hG (abs_nonneg _)
        have hm2 : |polarP z.1 z.2| * |z.2| ≤ 1 * |z.2| := mul_le_mul_of_nonneg_right hP (abs_nonneg _)
        have hsum : |polarG z.1 z.2 * z.1 - polarP z.1 z.2 * z.2| < ε := by linarith
        nlinarith [abs_nonneg (polarG z.1 z.2 * z.1 - polarP z.1 z.2 * z.2)]
      · rw [abs_mul, abs_of_pos hs_pos]
        have htri := abs_add_le (polarG z.1 z.2 * z.2) (polarP z.1 z.2 * z.1)
        rw [abs_mul, abs_mul] at htri
        have hm1 : |polarG z.1 z.2| * |z.2| ≤ 2 * |z.2| := mul_le_mul_of_nonneg_right hG (abs_nonneg _)
        have hm2 : |polarP z.1 z.2| * |z.1| ≤ 1 * |z.1| := mul_le_mul_of_nonneg_right hP (abs_nonneg _)
        have hsum : |polarG z.1 z.2 * z.2 + polarP z.1 z.2 * z.1| < ε := by linarith
        nlinarith [abs_nonneg (polarG z.1 z.2 * z.2 + polarP z.1 z.2 * z.1)]
    · have hcont_G := polarG_continuousAt_seam hy
      have hcont_P : ContinuousAt (fun z : ℝ × ℝ => polarP z.1 z.2) (0, y) := by
        have h_ev : (fun z : ℝ × ℝ => polarP z.1 z.2) =ᶠ[nhds (0, y)]
            fun z => |z.1| / Real.sqrt (z.1 ^ 2 + z.2 ^ 2) := by
          filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hy] with z _
          unfold polarP
          by_cases hz1 : z.1 = 0
          · simp [hz1]
          · simp [hz1]
        rw [continuousAt_congr h_ev]
        have hr_ne : Real.sqrt ((0 : ℝ) ^ 2 + y ^ 2) ≠ 0 := by
          have : 0 < (0 : ℝ) ^ 2 + y ^ 2 := by positivity
          exact ne_of_gt (Real.sqrt_pos.mpr this)
        exact (continuous_abs.comp continuous_fst).continuousAt.div hr_cont.continuousAt hr_ne
      have hs : ContinuousAt (fun z : ℝ × ℝ => 2 / polarPsi (Real.sqrt (z.1 ^ 2 + z.2 ^ 2))) (0, y) :=
        continuousAt_const.div hpsi_cont.continuousAt (ne_of_gt (polarPsi_pos _))
      exact ContinuousAt.prodMk
        (hs.mul ((hcont_G.mul continuousAt_fst).sub (hcont_P.mul continuousAt_snd)))
        (hs.mul ((hcont_G.mul continuousAt_snd).add (hcont_P.mul continuousAt_fst)))

/-- Pointwise `2 × 2` positive-definiteness of `M = I + sym ∇H - q qᵀ / (4 c²)`
in polar coordinates (`eq:M_entries`, quadrants I--IV). -/
private lemma polar_M_psd {x y vr vt : ℝ} (hx : x ≠ 0) :
    let r := Real.sqrt (x ^ 2 + y ^ 2)
    let ψ := polarPsi r
    let α := polarAlpha r
    let β := polarBeta r
    let G := polarG x y
    let p := polarP x y
    let sxy := (if 0 < x then (1 : ℝ) else -1) * y / r
    let Mrr := 1 + 2 * (β / ψ) * G - α ^ 2 * β ^ 2 * G ^ 2 / cConst ^ 2
    let Mtt := 1 - α ^ 2 + 2 * (G - sxy) / ψ
    let Mrt := (β * p - cConst) / ψ + α ^ 2 * β * G / cConst
    0 ≤ Mrr * vr ^ 2 + 2 * Mrt * vr * vt + Mtt * vt ^ 2 := by
  intro r ψ α β G p sxy Mrr Mtt Mrt
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_nn : 0 ≤ r := le_of_lt hr_pos
  have hpsi_pos : 0 < ψ := polarPsi_pos r
  have hpsi_gt2 : 2 < ψ := polarPsi_gt_two r
  have hpsi_ge : 1 + Real.sqrt 2 ≤ ψ := by unfold ψ polarPsi; linarith [polarRho_ge_sqrt2 r]
  have hsqrt2_gt : (1.41 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.41)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hβ_bounds := polarBeta_bounds r
  have hαβ_lt : α * β < 1 / 2 := polar_alpha_beta_lt_half hr_nn
  have hαβ_nn : 0 ≤ α * β := mul_nonneg (polarAlpha_nonneg hr_nn) (le_of_lt hβ_bounds.1)
  have hψα2β_lt : ψ * α ^ 2 * β < 1.55 := polar_psi_alpha_sq_beta_lt hr_nn
  have hψα2β_nn : 0 ≤ ψ * α ^ 2 * β :=
    mul_nonneg (mul_nonneg (le_of_lt hpsi_pos) (sq_nonneg α)) (le_of_lt hβ_bounds.1)
  have hc_bounds := cConst_bounds
  have hc_pos : 0 < cConst := by linarith [hc_bounds.1]
  have hG_abs : |G| < 0.22 := polarG_abs_lt x y
  have hGc_abs : |G| / cConst < 0.35 := by
    rw [div_lt_iff₀ hc_pos]; nlinarith [hc_bounds.1]
  have hp_nn : 0 ≤ p := by
    unfold p polarP; simp only [hx, ite_false]; exact div_nonneg (abs_nonneg _) (le_of_lt hr_pos)
  have hp_le1 : p ≤ 1 := by
    have := polarP_abs_le_one x y; rwa [abs_of_nonneg hp_nn] at this
  have hpsi_sq_one_sub : ψ ^ 2 * (1 - α ^ 2) = 1 + 2 * ψ := polarPsi_sq_one_sub_alpha_sq r
  -- Compute G - sxy = -c * arctan(y / x)
  have hG_sub_sxy : G - sxy = -cConst * Real.arctan (y / x) := by
    unfold G sxy polarG; simp only [hx, ite_false]; ring
  have harctan_abs : |Real.arctan (y / x)| < Real.pi / 2 :=
    abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have hc_arctan_abs : |cConst * Real.arctan (y / x)| < 1 := by
    rw [abs_mul, abs_of_pos hc_pos]
    have hpi : cConst * (Real.pi / 2) = 1 := by unfold cConst; field_simp [ne_of_gt Real.pi_pos]
    have := mul_lt_mul_of_pos_left harctan_abs hc_pos
    linarith
  -- Show Mrr > 0 and ψ^2 * (Mrr * Mtt - Mrt^2) > 0 by quadrant sign of sxy (equivalently G)
  have hquad_pos : 0 < Mrr ∧ 0 < ψ ^ 2 * (Mrr * Mtt - Mrt ^ 2) := by
    have hG_sq_term : α ^ 2 * β ^ 2 * G ^ 2 / cConst ^ 2 < 0.030625 := by
      have h1 : α ^ 2 * β ^ 2 * G ^ 2 / cConst ^ 2 = (α * β) ^ 2 * (|G| / cConst) ^ 2 := by
        rw [div_pow, sq_abs]; ring
      rw [h1]
      have h2 : (α * β) ^ 2 < (1 / 2 : ℝ) ^ 2 := sq_lt_sq' (by linarith) hαβ_lt
      have h3 : (|G| / cConst) ^ 2 < (0.35 : ℝ) ^ 2 :=
        sq_lt_sq' (by linarith [div_nonneg (abs_nonneg G) (le_of_lt hc_pos)]) hGc_abs
      have hmul := mul_lt_mul'' h2 h3 (sq_nonneg _) (sq_nonneg _)
      norm_num at hmul; linarith
    have hψMrt_eq : ψ * Mrt = (β * p - cConst) + (ψ * α ^ 2 * β) * (G / cConst) := by
      unfold Mrt; field_simp [ne_of_gt hpsi_pos, ne_of_gt hc_pos]
    have hψ2Mtt_eq : ψ ^ 2 * Mtt = 1 + 2 * ψ + 2 * ψ * (G - sxy) := by
      unfold Mtt
      have : ψ ^ 2 * (1 - α ^ 2 + 2 * (G - sxy) / ψ) = ψ ^ 2 * (1 - α ^ 2) + 2 * ψ * (G - sxy) := by
        field_simp [ne_of_gt hpsi_pos]
      rw [this, hpsi_sq_one_sub]
    have hdet_eq : ψ ^ 2 * (Mrr * Mtt - Mrt ^ 2) = Mrr * (ψ ^ 2 * Mtt) - (ψ * Mrt) ^ 2 := by ring
    have hβ_pos : 0 < β := hβ_bounds.1
    have hβ_le1 : β ≤ 1 := hβ_bounds.2
    -- Split by sign of y / x (Quadrants I & III: y/x ≥ 0 vs Quadrants II & IV: y/x < 0)
    rcases le_or_gt 0 (y / x) with hyx | hyx
    · -- Quadrants I & III: arctan(y/x) ≥ 0, G ≥ 0, G - sxy = -c arctan(y/x) ∈ (-1, 0]
      have hG_nn : 0 ≤ G := by
        unfold G polarG; simp only [hx, ite_false]
        have hθ_nn : 0 ≤ Real.arctan (y / x) := Real.arctan_nonneg.mpr hyx
        have hθ_le : Real.arctan (y / x) ≤ Real.pi / 2 := le_of_lt (Real.arctan_lt_pi_div_two _)
        have hsin_eq : (if 0 < x then (1 : ℝ) else -1) * y / r = Real.sin (Real.arctan (y / x)) := by
          rw [Real.sin_arctan]
          have h1 : 1 + (y / x) ^ 2 = (x ^ 2 + y ^ 2) / x ^ 2 := by field_simp [hx]
          rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs]
          split_ifs with hpos
          · rw [abs_of_pos hpos]; field_simp [ne_of_gt hpos, ne_of_gt hr_pos]; ring
          · have hneg : x < 0 := lt_of_le_of_ne (not_lt.mp hpos) hx
            rw [abs_of_neg hneg]; field_simp [ne_of_lt hneg, ne_of_gt hr_pos]; ring
        rw [hsin_eq]
        exact (polarG_abs_bound_on_Icc hθ_nn hθ_le).1
      have hMrr_ge : 0.969375 < Mrr := by
        unfold Mrr
        have h2βG : 0 ≤ 2 * (β / ψ) * G := by positivity
        linarith
      have hψ2Mtt_ge : 1 < ψ ^ 2 * Mtt := by
        rw [hψ2Mtt_eq, hG_sub_sxy]
        have h1 : -1 < -cConst * Real.arctan (y / x) := by linarith [(abs_lt.mp hc_arctan_abs).2]
        have h2 : 2 * ψ * (-1) < 2 * ψ * (-cConst * Real.arctan (y / x)) :=
          mul_lt_mul_of_pos_left h1 (by positivity)
        linarith
      have hψMrt_lo : -0.637 < ψ * Mrt := by
        rw [hψMrt_eq]
        have h1 : 0 ≤ β * p := mul_nonneg (le_of_lt hβ_pos) hp_nn
        have h2 : 0 ≤ (ψ * α ^ 2 * β) * (G / cConst) := mul_nonneg hψα2β_nn (div_nonneg hG_nn (le_of_lt hc_pos))
        linarith [hc_bounds.2]
      have hψMrt_hi : ψ * Mrt < 0.91 := by
        rw [hψMrt_eq]
        have h1 : β * p ≤ 1 := by calc β * p ≤ 1 * 1 := mul_le_mul hβ_le1 hp_le1 hp_nn zero_le_one
          _ = 1 := one_mul 1
        have h2 : G / cConst < 0.35 := by rwa [abs_of_nonneg hG_nn] at hGc_abs
        have h3 : (ψ * α ^ 2 * β) * (G / cConst) < 1.55 * 0.35 :=
          mul_lt_mul'' hψα2β_lt h2 hψα2β_nn (div_nonneg hG_nn (le_of_lt hc_pos))
        linarith [hc_bounds.1]
      have hψMrt_sq : (ψ * Mrt) ^ 2 < 0.91 ^ 2 := by
        have habs : |ψ * Mrt| < 0.91 := abs_lt.mpr ⟨by linarith, hψMrt_hi⟩
        have := sq_lt_sq' (by linarith [abs_nonneg (ψ * Mrt)]) habs
        rwa [sq_abs] at this
      have hprod : 0.969375 < Mrr * (ψ ^ 2 * Mtt) := by
        have := mul_lt_mul'' hMrr_ge hψ2Mtt_ge (by norm_num) (by norm_num)
        linarith
      rw [hdet_eq]
      exact ⟨by linarith, by norm_num at hψMrt_sq; linarith⟩
    · -- Quadrants II & IV: arctan(y/x) < 0, G ≤ 0, G - sxy = -c arctan(y/x) > 0
      have hG_sub_pos : 0 < G - sxy := by
        rw [hG_sub_sxy]
        have hθ_neg : Real.arctan (y / x) < 0 := Real.arctan_lt_zero.mpr hyx
        have := mul_neg_of_pos_of_neg hc_pos hθ_neg
        linarith
      have hψ2Mtt_gt5 : 5 < ψ ^ 2 * Mtt := by
        rw [hψ2Mtt_eq]
        have h2pos : 0 < 2 * ψ * (G - sxy) := by positivity
        linarith
      have hMrr_gt : 0.749 < Mrr := by
        unfold Mrr
        have h2β : 2 * (β / ψ) ≤ 1 := by
          rw [mul_div_assoc', div_le_one hpsi_pos]; linarith
        have h2β_nn : 0 ≤ 2 * (β / ψ) := by positivity
        have hG_lo : -0.22 < G := (abs_lt.mp hG_abs).1
        have hterm : -0.22 ≤ 2 * (β / ψ) * G := by
          rcases le_or_gt 0 G with hG0 | hG0
          · have : 0 ≤ 2 * (β / ψ) * G := mul_nonneg h2β_nn hG0; linarith
          · have h1 := mul_le_mul_of_nonpos_right h2β (le_of_lt hG0)
            linarith
        linarith
      have hψMrt_abs : |ψ * Mrt| < 1.2 := by
        rw [hψMrt_eq]
        have h1 : |β * p - cConst| ≤ cConst := by
          rw [abs_le]
          have h0 : 0 ≤ β * p := mul_nonneg (le_of_lt hβ_pos) hp_nn
          have hle1 : β * p ≤ 1 := by calc β * p ≤ 1 * 1 := mul_le_mul hβ_le1 hp_le1 hp_nn zero_le_one
            _ = 1 := one_mul 1
          constructor <;> linarith [hc_bounds.1]
        have h2 : |(ψ * α ^ 2 * β) * (G / cConst)| < 1.55 * 0.35 := by
          rw [abs_mul, abs_of_nonneg hψα2β_nn, abs_div, abs_of_pos hc_pos]
          exact mul_lt_mul'' hψα2β_lt hGc_abs hψα2β_nn (div_nonneg (abs_nonneg G) (le_of_lt hc_pos))
        have htri := abs_add_le (β * p - cConst) ((ψ * α ^ 2 * β) * (G / cConst))
        linarith [hc_bounds.2]
      have hψMrt_sq : (ψ * Mrt) ^ 2 < 1.2 ^ 2 := by
        have := sq_lt_sq' (by linarith [abs_nonneg (ψ * Mrt)]) hψMrt_abs
        rwa [sq_abs] at this
      have hprod : 0.749 * 5 < Mrr * (ψ ^ 2 * Mtt) :=
        mul_lt_mul'' hMrr_gt hψ2Mtt_gt5 (by norm_num) (by norm_num)
      rw [hdet_eq]
      exact ⟨by linarith, by norm_num at hψMrt_sq hprod; linarith⟩
  have hdet_pos : 0 < Mrr * Mtt - Mrt ^ 2 :=
    pos_of_mul_pos_right hquad_pos.2 (le_of_lt (sq_pos_of_pos hpsi_pos))
  -- Complete the square: Mrr * (Mrr vr^2 + 2 Mrt vr vt + Mtt vt^2) = (Mrr vr + Mrt vt)^2 + (Mrr Mtt - Mrt^2) vt^2 ≥ 0
  have hcs : 0 ≤ Mrr * (Mrr * vr ^ 2 + 2 * Mrt * vr * vt + Mtt * vt ^ 2) := by
    nlinarith [sq_nonneg (Mrr * vr + Mrt * vt), sq_nonneg vt]
  exact nonneg_of_mul_nonneg_right hcs hquad_pos.1

/-- Directional derivative identity for `polarPhi` and `polarH` along a straight line
segment `γ(t) = ζ_0 + t Δ` at any point where `(γ t).1 ≠ 0`. -/
private lemma hasDerivAt_polarPhi_and_polarH (ζ0 Δ : ℝ × ℝ) {t : ℝ}
    (hx : ζ0.1 + t * Δ.1 ≠ 0) :
    let z : ℝ × ℝ := (ζ0.1 + t * Δ.1, ζ0.2 + t * Δ.2)
    let r := Real.sqrt (z.1 ^ 2 + z.2 ^ 2)
    let vr := (z.1 * Δ.1 + z.2 * Δ.2) / r
    let vt := (-z.2 * Δ.1 + z.1 * Δ.2) / r
    let ψ := polarPsi r
    let β := polarBeta r
    let G := polarG z.1 z.2
    let p := polarP z.1 z.2
    let sxy := (if 0 < z.1 then (1 : ℝ) else -1) * z.2 / r
    HasDerivAt (fun s => polarPhi (ζ0.1 + s * Δ.1, ζ0.2 + s * Δ.2))
      (dot2 (polarH z) Δ - dot2 (polarQ z) Δ) t ∧
    HasDerivAt (fun s => dot2 (polarH (ζ0.1 + s * Δ.1, ζ0.2 + s * Δ.2)) Δ)
      (2 * (β / ψ) * G * vr ^ 2 + 2 * ((β * p - cConst) / ψ) * vr * vt +
        (2 * (G - sxy) / ψ) * vt ^ 2) t := by
  intro z r vr vt ψ β G p sxy
  let α := polarAlpha r
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hr_sq : r ^ 2 = z.1 ^ 2 + z.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hrho_pos : 0 < polarRho r := polarRho_pos r
  have hrho_ne : polarRho r ≠ 0 := ne_of_gt hrho_pos
  have hrho_sq : (polarRho r) ^ 2 = 2 + r ^ 2 := Real.sq_sqrt (by positivity)
  have hpsi_pos : 0 < ψ := polarPsi_pos r
  have hpsi_ne : ψ ≠ 0 := ne_of_gt hpsi_pos
  -- Derivatives of x(s), y(s), r(s), ρ(s), ψ(s), G(s), p(s)
  let xf : ℝ → ℝ := fun s => ζ0.1 + s * Δ.1
  let yf : ℝ → ℝ := fun s => ζ0.2 + s * Δ.2
  let rf : ℝ → ℝ := fun s => Real.sqrt ((xf s) ^ 2 + (yf s) ^ 2)
  have hdx : HasDerivAt xf Δ.1 t := by
    convert (hasDerivAt_const t ζ0.1).add ((hasDerivAt_id' t).mul_const Δ.1) using 1; ring
  have hdy : HasDerivAt yf Δ.2 t := by
    convert (hasDerivAt_const t ζ0.2).add ((hasDerivAt_id' t).mul_const Δ.2) using 1; ring
  have hdr2 : HasDerivAt (fun s => (xf s) ^ 2 + (yf s) ^ 2) (2 * r * vr) t := by
    have h1 := (hdx.pow 2).add (hdy.pow 2)
    convert h1 using 1
    simp only [vr, xf, yf, z]; field_simp [hr_ne]; ring
  have hdr : HasDerivAt rf vr t := by
    have h1 := hdr2.sqrt (by positivity : (xf t) ^ 2 + (yf t) ^ 2 ≠ 0)
    convert h1 using 1
    simp only [r, z, xf, yf]; field_simp [hr_ne]
  have hdpsi : HasDerivAt (fun s => polarPsi (rf s)) (r / polarRho r * vr) t := by
    unfold polarPsi polarRho
    have h1 : HasDerivAt (fun s => 2 + (rf s) ^ 2) (2 * r * vr) t := by
      have := (hasDerivAt_const t (2 : ℝ)).add (hdr.pow 2)
      convert this using 1; simp only [rf, r, z, xf, yf]; ring
    have h2 := h1.sqrt (by positivity : 2 + (rf t) ^ 2 ≠ 0)
    convert (hasDerivAt_const t (1 : ℝ)).add h2 using 1
    simp only [rf, r, z, xf, yf]; field_simp [hrho_ne]; ring
  have hd_invpsi : HasDerivAt (fun s => 2 / polarPsi (rf s))
      (-(2 * r / (polarRho r * ψ ^ 2)) * vr) t := by
    have h1 := (hasDerivAt_const t (2 : ℝ)).div hdpsi hpsi_ne
    convert h1 using 1
    simp only [ψ, rf, r, z, xf, yf]; field_simp [hpsi_ne, hrho_ne]; ring
  -- Derivative of arctan(y(s) / x(s)) = vt / r
  have hdatan : HasDerivAt (fun s => Real.arctan (yf s / xf s)) (vt / r) t := by
    have hq := hdy.div hdx hx
    have h1 := hq.arctan
    convert h1 using 1
    simp only [Pi.div_apply, vt, r, z, xf, yf]
    have hden_ne : 1 + ((ζ0.2 + t * Δ.2) / (ζ0.1 + t * Δ.1)) ^ 2 ≠ 0 := by positivity
    have hsq : (Real.sqrt ((ζ0.1 + t * Δ.1) ^ 2 + (ζ0.2 + t * Δ.2) ^ 2)) ^ 2 =
        (ζ0.1 + t * Δ.1) ^ 2 + (ζ0.2 + t * Δ.2) ^ 2 := Real.sq_sqrt (by positivity)
    field_simp [hx, hr_ne, hden_ne]
    rw [hsq]; ring
  -- Derivative of G(x(s), y(s)) = (p - c) * (vt / r) and p(x(s), y(s)) = -sxy * (vt / r)
  have hopen_sign : ∃ sgn : ℝ, (sgn = if 0 < z.1 then 1 else -1) ∧
      (∀ᶠ s in nhds t, polarG (xf s) (yf s) = sgn * yf s / rf s - cConst * Real.arctan (yf s / xf s)) ∧
      (∀ᶠ s in nhds t, polarP (xf s) (yf s) = sgn * xf s / rf s) := by
    rcases lt_or_gt_of_ne hx with hxneg | hxpos
    · have hcont_xf : Continuous xf := continuous_const.add (continuous_id.mul continuous_const)
      refine ⟨-1, by simp [z, not_lt.mpr (le_of_lt hxneg)], ?_, ?_⟩
      · filter_upwards [(hcont_xf.isOpen_preimage _ isOpen_Iio).mem_nhds hxneg] with s hs
        have hs' : xf s < 0 := hs
        simp [polarG, ne_of_lt hs', not_lt.mpr (le_of_lt hs'), rf]
      · filter_upwards [(hcont_xf.isOpen_preimage _ isOpen_Iio).mem_nhds hxneg] with s hs
        have hs' : xf s < 0 := hs
        simp [polarP, ne_of_lt hs', abs_of_neg hs', rf]
    · have hcont_xf : Continuous xf := continuous_const.add (continuous_id.mul continuous_const)
      refine ⟨1, by simp [z, hxpos], ?_, ?_⟩
      · filter_upwards [(hcont_xf.isOpen_preimage _ isOpen_Ioi).mem_nhds hxpos] with s hs
        have hs' : 0 < xf s := hs
        simp [polarG, ne_of_gt hs', hs', rf]
      · filter_upwards [(hcont_xf.isOpen_preimage _ isOpen_Ioi).mem_nhds hxpos] with s hs
        have hs' : 0 < xf s := hs
        simp [polarP, ne_of_gt hs', abs_of_pos hs', rf]
  obtain ⟨sgn, hsgn_eq, hG_ev, hP_ev⟩ := hopen_sign
  have hsq_z : (Real.sqrt ((ζ0.1 + t * Δ.1) ^ 2 + (ζ0.2 + t * Δ.2) ^ 2)) ^ 2 =
      (ζ0.1 + t * Δ.1) ^ 2 + (ζ0.2 + t * Δ.2) ^ 2 := Real.sq_sqrt (by positivity)
  have hdy_over_r : HasDerivAt (fun s => sgn * yf s / rf s) (p * (vt / r)) t := by
    have h1 := (hdy.const_mul sgn).div hdr hr_ne
    convert h1 using 1
    have hp_sgn : p = sgn * z.1 / r := by
      unfold p polarP; simp only [z, hx, ite_false, hsgn_eq]
      split_ifs with hpos
      · rw [abs_of_pos hpos]; ring
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hx)]; ring
    rw [hp_sgn]
    simp only [vr, vt, rf, r, z, xf, yf]
    field_simp [hr_ne]
    rw [hsq_z]; ring
  have hdG : HasDerivAt (fun s => polarG (xf s) (yf s)) ((p - cConst) * (vt / r)) t := by
    have h1 := hdy_over_r.sub (hdatan.const_mul cConst)
    have h2 : HasDerivAt (fun s => polarG (xf s) (yf s)) (p * (vt / r) - cConst * (vt / r)) t :=
      h1.congr_of_eventuallyEq hG_ev
    convert h2 using 1; ring
  have hdP : HasDerivAt (fun s => polarP (xf s) (yf s)) (-sxy * (vt / r)) t := by
    have h1 := (hdx.const_mul sgn).div hdr hr_ne
    have h2 : HasDerivAt (fun s => polarP (xf s) (yf s)) ((sgn * Δ.1 * rf t - sgn * xf t * vr) / rf t ^ 2) t :=
      h1.congr_of_eventuallyEq hP_ev
    convert h2 using 1
    simp only [sxy, ← hsgn_eq, vr, vt, rf, r, z, xf, yf]
    field_simp [hr_ne]
    rw [hsq_z]; ring
  -- Useful dot-product identities in (vr, vt)
  have hdot_z : z.1 * Δ.1 + z.2 * Δ.2 = r * vr := by
    simp only [vr]; field_simp [hr_ne]
  have hdot_Jz : -z.2 * Δ.1 + z.1 * Δ.2 = r * vt := by
    simp only [vt]; field_simp [hr_ne]
  constructor
  · -- Derivative of polarPhi = (2 r^2 / ψ) * G
    have hpref : HasDerivAt (fun s => 2 * ((xf s) ^ 2 + (yf s) ^ 2) / polarPsi (rf s))
        (2 * α * (1 + β) * vr) t := by
      have h1 := (hdr2.const_mul 2).div hdpsi hpsi_ne
      convert h1 using 1
      have hrf_t : rf t = r := rfl
      have hxy_t : xf t ^ 2 + yf t ^ 2 = r ^ 2 := hr_sq.symm
      rw [hrf_t, hxy_t]
      unfold α β polarAlpha polarBeta
      have hpsi_eq : polarPsi r = 1 + polarRho r := rfl
      rw [hpsi_eq]
      have hne1 : 1 + polarRho r ≠ 0 := ne_of_gt (polarPsi_pos r)
      field_simp [hne1, hrho_ne]
      have hr2 : r ^ 2 = polarRho r ^ 2 - 2 := by linarith [hrho_sq]
      rw [hr2]; ring
    have hphi := hpref.mul hdG
    have hphi_fn : (fun s => polarPhi (ζ0.1 + s * Δ.1, ζ0.2 + s * Δ.2)) =
        (fun s => 2 * (xf s ^ 2 + yf s ^ 2) / polarPsi (rf s)) * (fun s => polarG (xf s) (yf s)) := by
      ext s; rfl
    rw [hphi_fn]
    convert hphi using 1
    have hdH : dot2 (polarH z) Δ = 2 / ψ * (G * (r * vr) + p * (r * vt)) := by
      unfold polarH dot2; simp only [r, ψ, G, p, z]
      rw [← hdot_z, ← hdot_Jz]; simp only [z]; ring
    have hdQ : dot2 (polarQ z) Δ = 2 / ψ * (-β * G * (r * vr) + cConst * (r * vt)) := by
      unfold polarQ dot2; simp only [r, ψ, β, G, z]
      rw [← hdot_z, ← hdot_Jz]; simp only [z]; ring
    rw [hdH, hdQ]
    simp only [α, β, ψ, polarAlpha, polarBeta, polarPsi, rf, r, z, xf, yf]
    field_simp [hpsi_ne, hrho_ne, hr_ne]
    rw [hsq_z]; ring
  · -- Derivative of dot2 (polarH (γ s)) Δ = (2 / ψ(rf s)) * (G(s) * (γ s · Δ) + p(s) * (J(γ s) · Δ))
    have hrew_fn : (fun s => dot2 (polarH (xf s, yf s)) Δ) =
        (fun s => 2 / polarPsi (rf s)) *
          (((fun s => polarG (xf s) (yf s)) * (fun s => xf s * Δ.1 + yf s * Δ.2)) +
           ((fun s => polarP (xf s) (yf s)) * (fun s => -yf s * Δ.1 + xf s * Δ.2))) := by
      ext s; unfold polarH dot2; simp only [rf, Pi.mul_apply, Pi.add_apply]; ring
    rw [hrew_fn]
    have hd_dot1 : HasDerivAt (fun s => xf s * Δ.1 + yf s * Δ.2) (vr ^ 2 + vt ^ 2) t := by
      have h1 := (hdx.mul_const Δ.1).add (hdy.mul_const Δ.2)
      convert h1 using 1
      simp only [vr, vt, r, z]; field_simp [hr_ne]; rw [hsq_z]; ring
    have hd_dot2 : HasDerivAt (fun s => -yf s * Δ.1 + xf s * Δ.2) 0 t := by
      have h1 := ((hdy.neg).mul_const Δ.1).add (hdx.mul_const Δ.2)
      convert h1 using 1; ring
    have hd_inner := (hdG.mul hd_dot1).add (hdP.mul hd_dot2)
    have hd_all := hd_invpsi.mul hd_inner
    convert hd_all using 1
    simp only [Pi.add_apply, Pi.mul_apply]
    have hdot_z' : xf t * Δ.1 + yf t * Δ.2 = r * vr := hdot_z
    have hdot_Jz' : -yf t * Δ.1 + xf t * Δ.2 = r * vt := hdot_Jz
    rw [hdot_z', hdot_Jz']
    have hrf_t : rf t = r := rfl
    have hG_t : polarG (xf t) (yf t) = G := rfl
    have hP_t : polarP (xf t) (yf t) = p := rfl
    rw [hrf_t, hG_t, hP_t]
    unfold β ψ polarBeta polarPsi
    field_simp [hpsi_ne, hrho_ne, hr_ne]
    have hr2 : r ^ 2 = (polarRho r) ^ 2 - 2 := by linarith [hrho_sq]
    rw [hr2]; ring

/-- Integrated directional edge-integral inequality (`polar_edge_ineq`), proved by
monotonicity of the explicit continuous antiderivative `W(t)` on `[0, 1]`. -/
lemma polar_edge_ineq (ζ0 ζ1 : ℝ × ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    dot2 (a • polarH ζ0 - b • polarH ζ1) (ζ1 - ζ0) ≤
      (a - b) * (polarPhi ζ1 - polarPhi ζ0) +
      ((a + b) / 2) * normSq2 (ζ1 - ζ0) +
      cConst ^ 2 * (a - b) * Real.log (a / b) := by
  let Δ : ℝ × ℝ := ζ1 - ζ0
  let j : ℝ := a - b
  -- Seam case: both endpoints on x = 0
  by_cases hseam : ζ0.1 = 0 ∧ ζ1.1 = 0
  · have hH0 : polarH ζ0 = (0, 0) := by simp [polarH, polarG, polarP, hseam.1]
    have hH1 : polarH ζ1 = (0, 0) := by simp [polarH, polarG, polarP, hseam.2]
    have hP0 : polarPhi ζ0 = 0 := by simp [polarPhi, polarG, hseam.1]
    have hP1 : polarPhi ζ1 = 0 := by simp [polarPhi, polarG, hseam.2]
    rw [hH0, hH1, hP0, hP1]
    simp only [sub_self, dot2, mul_zero, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      smul_eq_mul, zero_mul, add_zero]
    have h1 : 0 ≤ ((a + b) / 2) * normSq2 Δ :=
      mul_nonneg (by linarith) (by unfold normSq2; positivity)
    have h2 : 0 ≤ (a - b) * Real.log (a / b) := by
      rcases le_total b a with h | h
      · exact mul_nonneg (by linarith) (Real.log_nonneg ((one_le_div hb).mpr h))
      · have hlog : Real.log (a / b) ≤ 0 := Real.log_nonpos (le_of_lt (div_pos ha hb)) ((div_le_one hb).mpr h)
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hlog
    have h3 : 0 ≤ cConst ^ 2 * (a - b) * Real.log (a / b) := by
      have : cConst ^ 2 * (a - b) * Real.log (a / b) = cConst ^ 2 * ((a - b) * Real.log (a / b)) := by ring
      rw [this]; exact mul_nonneg (sq_nonneg _) h2
    linarith [h1, h3]
  -- Generic case: x(t) = ζ0.1 + t * Δ.1 vanishes at most once on (0, 1)
  let γ : ℝ → ℝ × ℝ := fun t => (ζ0.1 + t * Δ.1, ζ0.2 + t * Δ.2)
  let m : ℝ → ℝ := fun t => (1 - t) * a + t * b
  let Mint : ℝ → ℝ := fun t => (a * t + ((b - a) / 2) * t ^ 2) * normSq2 Δ
  let Lint : ℝ → ℝ := fun t => if a = b then 0 else -cConst ^ 2 * j * Real.log (m t)
  let W : ℝ → ℝ := fun t => m t * dot2 (polarH (γ t)) Δ + j * polarPhi (γ t) + Mint t + Lint t
  have hm_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < m t := fun t ht => by
    unfold m
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · simpa using ha
    · have h1 : 0 ≤ (1 - t) * a := mul_nonneg (by linarith [ht.2]) (le_of_lt ha)
      have h2 : 0 < t * b := mul_pos htpos hb
      linarith
  have hγ_cont : Continuous γ :=
    (continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.mul continuous_const))
  have hW_cont : ContinuousOn W (Set.Icc 0 1) := by
    have h1 : ContinuousOn (fun t => m t * dot2 (polarH (γ t)) Δ) (Set.Icc 0 1) := by
      refine Continuous.continuousOn ?_
      refine ((continuous_const.sub continuous_id).mul continuous_const |>.add
        (continuous_id.mul continuous_const)).mul ?_
      unfold dot2
      exact (((continuous_fst.comp (polarH_continuous.comp hγ_cont)).mul continuous_const).add
        ((continuous_snd.comp (polarH_continuous.comp hγ_cont)).mul continuous_const))
    have h2 : ContinuousOn (fun t => j * polarPhi (γ t)) (Set.Icc 0 1) :=
      (continuous_const.mul (polarPhi_continuous.comp hγ_cont)).continuousOn
    have h3 : ContinuousOn Mint (Set.Icc 0 1) :=
      (((continuous_const.mul continuous_id).add
        (continuous_const.mul (continuous_id.pow 2))).mul continuous_const).continuousOn
    have h4 : ContinuousOn Lint (Set.Icc 0 1) := by
      unfold Lint
      split_ifs with hab
      · exact continuousOn_const
      · refine continuousOn_const.mul ?_
        refine ContinuousOn.log ?_ (fun t ht => ne_of_gt (hm_pos t ht))
        exact ((continuous_const.sub continuous_id).mul continuous_const |>.add
          (continuous_id.mul continuous_const)).continuousOn
    exact ((h1.add h2).add h3).add h4
  -- Core derivative positivity on any open subinterval (t0, t1) ⊆ (0, 1) avoiding x = 0
  have hmono_sub : ∀ {t0 t1 : ℝ}, 0 ≤ t0 → t0 ≤ t1 → t1 ≤ 1 →
      (∀ t ∈ Set.Ioo t0 t1, (γ t).1 ≠ 0) → W t0 ≤ W t1 := by
    intro t0 t1 ht0 ht01 ht1 havoid
    have hmono : MonotoneOn W (Set.Icc t0 t1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc t0 t1)
      · exact hW_cont.mono (Set.Icc_subset_Icc ht0 ht1)
      · intro t ht
        rw [interior_Icc] at ht
        have hxt : ζ0.1 + t * Δ.1 ≠ 0 := havoid t ht
        have hmt : 0 < m t := hm_pos t ⟨le_trans ht0 (le_of_lt ht.1), le_trans (le_of_lt ht.2) ht1⟩
        obtain ⟨hdPhi, hdH⟩ := hasDerivAt_polarPhi_and_polarH ζ0 Δ hxt
        have hdm : HasDerivAt m (-j) t := by
          unfold m j
          convert (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).mul_const a).add
            ((hasDerivAt_id' t).mul_const b) using 1; ring
        have hdMint : HasDerivAt Mint (m t * normSq2 Δ) t := by
          unfold Mint m
          have h1 := ((hasDerivAt_id' t).const_mul a).add (((hasDerivAt_pow 2 t).const_mul ((b - a) / 2)))
          convert h1.mul_const (normSq2 Δ) using 1; ring
        have hdLint : HasDerivAt Lint (cConst ^ 2 * j ^ 2 / m t) t := by
          unfold Lint
          split_ifs with hab
          · subst hab; simp [j, hasDerivAt_const]
          · have hlog := hdm.log (ne_of_gt hmt)
            convert hlog.const_mul (-cConst ^ 2 * j) using 1
            field_simp [ne_of_gt hmt]
        exact (((hdm.mul hdH).add (hdPhi.const_mul j)).add hdMint).add hdLint |>.differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hxt : ζ0.1 + t * Δ.1 ≠ 0 := havoid t ht
        have hmt : 0 < m t := hm_pos t ⟨le_trans ht0 (le_of_lt ht.1), le_trans (le_of_lt ht.2) ht1⟩
        obtain ⟨hdPhi, hdH⟩ := hasDerivAt_polarPhi_and_polarH ζ0 Δ hxt
        have hdm : HasDerivAt m (-j) t := by
          unfold m j
          convert (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).mul_const a).add
            ((hasDerivAt_id' t).mul_const b) using 1; ring
        have hdMint : HasDerivAt Mint (m t * normSq2 Δ) t := by
          unfold Mint m
          have h1 := ((hasDerivAt_id' t).const_mul a).add (((hasDerivAt_pow 2 t).const_mul ((b - a) / 2)))
          convert h1.mul_const (normSq2 Δ) using 1; ring
        have hdLint : HasDerivAt Lint (cConst ^ 2 * j ^ 2 / m t) t := by
          unfold Lint
          split_ifs with hab
          · subst hab; simp [j, hasDerivAt_const]
          · have hlog := hdm.log (ne_of_gt hmt)
            convert hlog.const_mul (-cConst ^ 2 * j) using 1
            field_simp [ne_of_gt hmt]
        have hdW : HasDerivAt W _ t := (((hdm.mul hdH).add (hdPhi.const_mul j)).add hdMint).add hdLint
        rw [hdW.deriv]
        -- Decompose W'(t) = Young-square + m(t) * (vᵀ M v) ≥ 0
        set z := γ t
        set r := Real.sqrt (z.1 ^ 2 + z.2 ^ 2)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
        have hr_ne : r ≠ 0 := ne_of_gt hr_pos
        have hr_sq : r ^ 2 = z.1 ^ 2 + z.2 ^ 2 := Real.sq_sqrt (by positivity)
        set vr := (z.1 * Δ.1 + z.2 * Δ.2) / r
        set vt := (-z.2 * Δ.1 + z.1 * Δ.2) / r
        have hc_pos : 0 < cConst := by linarith [cConst_bounds.1]
        have hc_ne : cConst ≠ 0 := ne_of_gt hc_pos
        have hnorm_eq : normSq2 Δ = vr ^ 2 + vt ^ 2 := by
          unfold normSq2; simp only [vr, vt]; field_simp [hr_ne]; nlinarith [hr_sq]
        have hq_dot : dot2 (polarQ z) Δ =
            2 * polarAlpha r * (-polarBeta r * polarG z.1 z.2 * vr + cConst * vt) := by
          unfold polarQ polarAlpha dot2
          have hr_eq : Real.sqrt (z.1 ^ 2 + z.2 ^ 2) = r := rfl
          rw [hr_eq]
          simp only [vr, vt]
          have hpsi_ne : polarPsi r ≠ 0 := ne_of_gt (polarPsi_pos r)
          field_simp [hr_ne, hpsi_ne]; ring
        have hYoung : 0 ≤ cConst ^ 2 * j ^ 2 / m t - j * dot2 (polarQ z) Δ +
            m t * (dot2 (polarQ z) Δ) ^ 2 / (4 * cConst ^ 2) := by
          have hid : 4 * cConst ^ 2 * m t *
              (cConst ^ 2 * j ^ 2 / m t - j * dot2 (polarQ z) Δ +
                m t * (dot2 (polarQ z) Δ) ^ 2 / (4 * cConst ^ 2)) =
              (2 * cConst ^ 2 * j - m t * dot2 (polarQ z) Δ) ^ 2 := by
            field_simp [ne_of_gt hmt, hc_ne]; ring
          have hpos : 0 < 4 * cConst ^ 2 * m t := by positivity
          exact nonneg_of_mul_nonneg_right (by rw [hid]; exact sq_nonneg _) hpos
        have hM := polar_M_psd (x := z.1) (y := z.2) (vr := vr) (vt := vt) hxt
        -- Match the algebra
        have halg : -j * dot2 (polarH z) Δ +
            m t * (2 * (polarBeta r / polarPsi r) * polarG z.1 z.2 * vr ^ 2 +
              2 * ((polarBeta r * polarP z.1 z.2 - cConst) / polarPsi r) * vr * vt +
              2 * (polarG z.1 z.2 - (if 0 < z.1 then (1 : ℝ) else -1) * z.2 / r) / polarPsi r * vt ^ 2) +
            j * (dot2 (polarH z) Δ - dot2 (polarQ z) Δ) +
            m t * normSq2 Δ + cConst ^ 2 * j ^ 2 / m t =
            (cConst ^ 2 * j ^ 2 / m t - j * dot2 (polarQ z) Δ +
              m t * (dot2 (polarQ z) Δ) ^ 2 / (4 * cConst ^ 2)) +
            m t * ((1 + 2 * (polarBeta r / polarPsi r) * polarG z.1 z.2 -
                (polarAlpha r) ^ 2 * (polarBeta r) ^ 2 * (polarG z.1 z.2) ^ 2 / cConst ^ 2) * vr ^ 2 +
              2 * ((polarBeta r * polarP z.1 z.2 - cConst) / polarPsi r +
                (polarAlpha r) ^ 2 * polarBeta r * polarG z.1 z.2 / cConst) * vr * vt +
              (1 - (polarAlpha r) ^ 2 +
                2 * (polarG z.1 z.2 - (if 0 < z.1 then (1 : ℝ) else -1) * z.2 / r) / polarPsi r) * vt ^ 2) := by
          rw [hnorm_eq, hq_dot]
          field_simp [hc_ne]
          ring
        have hgoal : 0 ≤ (cConst ^ 2 * j ^ 2 / m t - j * dot2 (polarQ z) Δ +
            m t * (dot2 (polarQ z) Δ) ^ 2 / (4 * cConst ^ 2)) +
            m t * ((1 + 2 * (polarBeta r / polarPsi r) * polarG z.1 z.2 -
                (polarAlpha r) ^ 2 * (polarBeta r) ^ 2 * (polarG z.1 z.2) ^ 2 / cConst ^ 2) * vr ^ 2 +
              2 * ((polarBeta r * polarP z.1 z.2 - cConst) / polarPsi r +
                (polarAlpha r) ^ 2 * polarBeta r * polarG z.1 z.2 / cConst) * vr * vt +
              (1 - (polarAlpha r) ^ 2 +
                2 * (polarG z.1 z.2 - (if 0 < z.1 then (1 : ℝ) else -1) * z.2 / r) / polarPsi r) * vt ^ 2) :=
          add_nonneg hYoung (mul_nonneg (le_of_lt hmt) hM)
        linarith
    exact hmono ⟨le_rfl, ht01⟩ ⟨ht01, le_rfl⟩ ht01
  -- Apply hmono_sub directly or split at the unique root t_* ∈ (0, 1) of ζ0.1 + t * Δ.1 = 0
  have hW_le : W 0 ≤ W 1 := by
    by_cases hex : ∃ tStar ∈ Set.Ioo (0 : ℝ) 1, (γ tStar).1 = 0
    · obtain ⟨tStar, htStar, hroot⟩ := hex
      have hΔ1_ne : Δ.1 ≠ 0 := by
        intro h0
        have hζ0 : ζ0.1 = 0 := by simpa [γ, h0] using hroot
        have hζ1 : ζ1.1 = 0 := by
          have : ζ1.1 - ζ0.1 = 0 := h0
          linarith
        exact hseam ⟨hζ0, hζ1⟩
      have havoid1 : ∀ t ∈ Set.Ioo (0 : ℝ) tStar, (γ t).1 ≠ 0 := by
        intro t ht hzero
        have : (t - tStar) * Δ.1 = 0 := by
          have h1 : ζ0.1 + t * Δ.1 = 0 := hzero
          have h2 : ζ0.1 + tStar * Δ.1 = 0 := hroot
          linarith
        rcases mul_eq_zero.mp this with h | h
        · linarith [ht.2]
        · exact hΔ1_ne h
      have havoid2 : ∀ t ∈ Set.Ioo tStar 1, (γ t).1 ≠ 0 := by
        intro t ht hzero
        have : (t - tStar) * Δ.1 = 0 := by
          have h1 : ζ0.1 + t * Δ.1 = 0 := hzero
          have h2 : ζ0.1 + tStar * Δ.1 = 0 := hroot
          linarith
        rcases mul_eq_zero.mp this with h | h
        · linarith [ht.1]
        · exact hΔ1_ne h
      exact le_trans (hmono_sub le_rfl (le_of_lt htStar.1) (le_of_lt htStar.2) havoid1)
        (hmono_sub (le_of_lt htStar.1) (le_of_lt htStar.2) le_rfl havoid2)
    · push Not at hex
      exact hmono_sub le_rfl zero_le_one le_rfl hex
  -- Unfold W 0 ≤ W 1 into the target edge inequality
  have hγ0 : γ 0 = ζ0 := by ext <;> simp [γ]
  have hγ1 : γ 1 = ζ1 := by ext <;> simp [γ, Δ]
  have hm0 : m 0 = a := by simp [m]
  have hm1 : m 1 = b := by simp [m]
  have hM0 : Mint 0 = 0 := by simp [Mint]
  have hM1 : Mint 1 = ((a + b) / 2) * normSq2 Δ := by simp only [Mint]; ring
  have hLdiff : Lint 1 - Lint 0 = cConst ^ 2 * (a - b) * Real.log (a / b) := by
    unfold Lint
    split_ifs with hab
    · subst hab; simp
    · rw [hm0, hm1, Real.log_div (ne_of_gt ha) (ne_of_gt hb)]
      simp only [j]; ring
  have hdot_lhs : dot2 (a • polarH ζ0 - b • polarH ζ1) Δ =
      a * dot2 (polarH ζ0) Δ - b * dot2 (polarH ζ1) Δ := by
    unfold dot2; simp; ring
  rw [hdot_lhs]
  simp only [W, hγ0, hγ1, hm0, hm1, hM0, hM1, j] at hW_le
  linarith

end ClockPeak

namespace ClockPeak

open scoped BigOperators


theorem thm_1_universal_psd_bound_proof
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : FiniteMarkovChain ι)
    (f : ι → ℝ) (hf : ∀ i, |f i| ≤ 1) (ω : ℝ) (hω : 0 < ω)
    (z : ι → ℝ × ℝ) (hz : IsResolvent M ω (centered M f) z) :
    spectralPeakOf M ω (centered M f) z ≤ (4 / Real.pi ^ 2) * (entropyProd M / ω) + C0 ∧
    (Real.pi ^ 2 / 8) * ω ^ 2 * (psdOf M (centered M f) z - 2 * C0 / ω) ≤ entropyProd M := by
  -- Obtain the uncentered resolvent zf solving L zf = ω J zf - (f, 0), and rescale w = ω • zf
  -- so (L / ω) w = J w - (f, 0) and R = ∑_i π_i (w i).1 * f i = (1 / ω) * D(w).
  obtain ⟨zf, hzf, _⟩ := resolvent_exists_unique M hω f
  obtain ⟨_, hpeak_eq, _⟩ := resolvent_shift_and_dirichlet M hω f hzf hz
  let w : ι → ℝ × ℝ := fun i => (ω * (zf i).1, ω * (zf i).2)
  have hw_res1 : ∀ i, gen M (fun j => (w j).1) i = ω * (-(w i).2 - f i) := by
    intro i
    have h1 := congr_fun (gen_smul M ω (fun j => (zf j).1)) i
    change gen M (fun j => ω * (zf j).1) i = ω * (-(ω * (zf i).2) - f i)
    rw [h1, hzf.1 i]; ring
  have hw_res2 : ∀ i, gen M (fun j => (w j).2) i = ω * (w i).1 := by
    intro i
    have h2 := congr_fun (gen_smul M ω (fun j => (zf j).2)) i
    change gen M (fun j => ω * (zf j).2) i = ω * (ω * (zf i).1)
    rw [h2, hzf.2 i]
  set R : ℝ := spectralPeakOf M ω (centered M f) z
  have hR_eq : R = ∑ i : ι, M.pi i * (w i).1 * f i := by
    rw [hpeak_eq]; unfold spectralPeakOf; simp only [w]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hR_dir : R = (1 / ω) * dirichletPair M w := by
    unfold dirichletPair
    rw [dirichlet_eq_neg_inner, dirichlet_eq_neg_inner]
    unfold innerPi
    have hsum : -(∑ i : ι, M.pi i * (w i).1 * gen M (fun j => (w j).1) i) +
        -(∑ i : ι, M.pi i * (w i).2 * gen M (fun j => (w j).2) i) =
        ω * ∑ i : ι, M.pi i * (w i).1 * f i := by
      rw [← neg_add, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hw_res1 i, hw_res2 i]; ring
    rw [hsum, ← hR_eq]
    field_simp [ne_of_gt hω]
  -- Step 1 top inequality (`eq:step1_top`): 2 R - (1 / ω) E[H(w) · L w] ≤ C0
  let HLw : ℝ := ∑ i : ι, M.pi i * dot2 (polarH (w i))
    (gen M (fun j => (w j).1) i, gen M (fun j => (w j).2) i)
  have htop : 2 * R - (1 / ω) * HLw ≤ C0 := by
    have hlhs_eq : 2 * R - (1 / ω) * HLw =
        ∑ i : ι, M.pi i * ((2 * (w i).1 + (polarH (w i)).1) * f i -
          dot2 (polarH (w i)) (rotJ (w i))) := by
      rw [hR_eq]
      unfold HLw
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hw_res1 i, hw_res2 i]
      unfold dot2 rotJ
      field_simp [ne_of_gt hω]; ring
    rw [hlhs_eq]
    have hle : ∑ i : ι, M.pi i * ((2 * (w i).1 + (polarH (w i)).1) * f i -
          dot2 (polarH (w i)) (rotJ (w i))) ≤
        ∑ i : ι, M.pi i * C0 := by
      refine Finset.sum_le_sum fun i _ => ?_
      apply mul_le_mul_of_nonneg_left _ (le_of_lt (M.hpi_pos i))
      have h1 : (2 * (w i).1 + (polarH (w i)).1) * f i ≤ |2 * (w i).1 + (polarH (w i)).1| := by
        calc (2 * (w i).1 + (polarH (w i)).1) * f i
            ≤ |(2 * (w i).1 + (polarH (w i)).1) * f i| := le_abs_self _
          _ = |2 * (w i).1 + (polarH (w i)).1| * |f i| := abs_mul _ _
          _ ≤ |2 * (w i).1 + (polarH (w i)).1| * 1 :=
              mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)
          _ = |2 * (w i).1 + (polarH (w i)).1| := mul_one _
      linarith [polar_pointwise_bound (w i)]
    rwa [← Finset.sum_mul, M.hpi_sum, one_mul] at hle
  -- Step 1 bottom inequality (`eq:step1_bot`): HLw ≤ D(w) + c^2 * σ
  have hbot : HLw ≤ dirichletPair M w + cConst ^ 2 * entropyProd M := by
    -- Express HLw as (1/2) ∑_{i, j} dot2 (a_{ij} H(w_i) - a_{ji} H(w_j)) (w_j - w_i)
    have hHLw_eq : HLw =
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
          dot2 (flow M i j • polarH (w i) - flow M j i • polarH (w j)) (w j - w i) := by
      have h1 : HLw = ∑ i : ι, ∑ j : ι, flow M i j * dot2 (polarH (w i)) (w j - w i) := by
        unfold HLw gen flow dot2
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by
          simp only [Prod.fst_sub, Prod.snd_sub]; ring
      have hswap : ∑ i : ι, ∑ j : ι, flow M j i * dot2 (polarH (w j)) (w j - w i) =
          -(∑ i : ι, ∑ j : ι, flow M i j * dot2 (polarH (w i)) (w j - w i)) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold dot2; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      have hexp : ∑ i : ι, ∑ j : ι,
          dot2 (flow M i j • polarH (w i) - flow M j i • polarH (w j)) (w j - w i) =
          (∑ i : ι, ∑ j : ι, flow M i j * dot2 (polarH (w i)) (w j - w i)) -
          (∑ i : ι, ∑ j : ι, flow M j i * dot2 (polarH (w j)) (w j - w i)) := by
        simp_rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        unfold dot2; simp; ring
      linarith
    -- Edgewise application of polar_edge_ineq
    have hsum_le : (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
          dot2 (flow M i j • polarH (w i) - flow M j i • polarH (w j)) (w j - w i) ≤
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
          (current M i j * (polarPhi (w j) - polarPhi (w i)) +
           (traffic M i j / 2) * normSq2 (w j - w i) +
           cConst ^ 2 * current M i j * Real.log (flow M i j / flow M j i)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hb : traffic M i j = 0
      · obtain ⟨h1, h2⟩ := flow_eq_zero_of_traffic_eq_zero M hb
        simp [h1, h2, current, traffic, dot2]
      · have hbpos : 0 < traffic M i j := lt_of_le_of_ne (traffic_nonneg M i j) (Ne.symm hb)
        obtain ⟨ha1, ha2⟩ := flow_pos_of_traffic_pos M hbpos
        simpa only [current, traffic] using polar_edge_ineq (w i) (w j) ha1 ha2
    -- Gradient sum vanishes by stationarity: ∑_{i, j} j_{ij} (Φ(w_j) - Φ(w_i)) = 0
    have hgrad_zero : ∑ i : ι, ∑ j : ι, current M i j * (polarPhi (w j) - polarPhi (w i)) = 0 := by
      have hsplit : ∑ i : ι, ∑ j : ι, current M i j * (polarPhi (w j) - polarPhi (w i)) =
          (∑ i : ι, ∑ j : ι, current M i j * polarPhi (w j)) -
          (∑ i : ι, ∑ j : ι, current M i j * polarPhi (w i)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hsplit]
      have h1 : ∑ i : ι, ∑ j : ι, current M i j * polarPhi (w i) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← Finset.sum_mul, sum_current_eq_zero M i, zero_mul]
      have h2 : ∑ i : ι, ∑ j : ι, current M i j * polarPhi (w j) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hsumj : ∑ i : ι, current M i j = 0 := by
          have : ∑ i : ι, current M i j = -(∑ i : ι, current M j i) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => current_antisymm M j i |>.symm |> fun h => by linarith
          rw [this, sum_current_eq_zero M j, neg_zero]
        rw [← Finset.sum_mul, hsumj, zero_mul]
      linarith
    -- Match Dirichlet energy and entropy production terms
    have hdir_sum : (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, (traffic M i j / 2) * normSq2 (w j - w i) =
        dirichletPair M w := by
      unfold dirichletPair dirichlet normSq2
      rw [← mul_add, ← Finset.sum_add_distrib]
      have : (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
            (traffic M i j / 2) * (((w j - w i).1) ^ 2 + ((w j - w i).2) ^ 2) =
          (1 / 4 : ℝ) * ∑ i : ι, ∑ j : ι,
            (traffic M i j * ((w j).1 - (w i).1) ^ 2 + traffic M i j * ((w j).2 - (w i).2) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp only [Prod.fst_sub, Prod.snd_sub]; ring
      rw [this]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
    have hsig_sum : (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
          cConst ^ 2 * current M i j * Real.log (flow M i j / flow M j i) =
        cConst ^ 2 * entropyProd M := by
      unfold entropyProd
      symm
      rw [mul_left_comm (cConst ^ 2) (1 / 2 : ℝ), Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hHLw_eq]
    refine le_trans hsum_le ?_
    simp_rw [Finset.sum_add_distrib, mul_add]
    rw [hgrad_zero, mul_zero, zero_add, hdir_sum, hsig_sum]
  -- Combine htop, hbot, and hR_dir to deduce R ≤ (4 / π²) * (σ / ω) + C0
  have hmain : R ≤ (4 / Real.pi ^ 2) * (entropyProd M / ω) + C0 := by
    have hbot' : (1 / ω) * HLw ≤ R + cConst ^ 2 * (entropyProd M / ω) := by
      have h1 := mul_le_mul_of_nonneg_left hbot (div_nonneg zero_le_one (le_of_lt hω))
      have h2 : (1 / ω) * (dirichletPair M w + cConst ^ 2 * entropyProd M) =
          R + cConst ^ 2 * (entropyProd M / ω) := by
        rw [mul_add, ← hR_dir]; ring
      linarith
    have hc2 : cConst ^ 2 = 4 / Real.pi ^ 2 := by unfold cConst; ring
    rw [hc2] at hbot'
    linarith
  have hequiv : (Real.pi ^ 2 / 8) * ω ^ 2 * (psdOf M (centered M f) z - 2 * C0 / ω) ≤
      entropyProd M := by
    have hR_psd : R = ω * psdOf M (centered M f) z / 2 := by
      change spectralPeakOf M ω (centered M f) z = ω * psdOf M (centered M f) z / 2
      unfold spectralPeakOf psdOf; ring
    rw [hR_psd] at hmain
    have hfac : 0 < Real.pi ^ 2 * ω / 4 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hmain (le_of_lt hfac)
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hω_ne : ω ≠ 0 := ne_of_gt hω
    have hlhs : Real.pi ^ 2 * ω / 4 * (ω * psdOf M (centered M f) z / 2) =
        (Real.pi ^ 2 / 8) * ω ^ 2 * psdOf M (centered M f) z := by ring
    have hrhs : Real.pi ^ 2 * ω / 4 * (4 / Real.pi ^ 2 * (entropyProd M / ω) + C0) =
        entropyProd M + (Real.pi ^ 2 / 8) * ω ^ 2 * (2 * C0 / ω) := by
      field_simp [hpi_ne, hω_ne]; ring
    linarith
  exact ⟨hmain, hequiv⟩

end ClockPeak

namespace ClockPeak

open scoped BigOperators
open Filter Topology

section BasicHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma innerPi_symm (M : FiniteMarkovChain ι) (u v : ι → ℝ) :
    innerPi M u v = innerPi M v u := by
  unfold innerPi
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma innerPi_add_left (M : FiniteMarkovChain ι) (u v w : ι → ℝ) :
    innerPi M (fun i => u i + v i) w = innerPi M u w + innerPi M v w := by
  unfold innerPi
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma innerPi_add_right (M : FiniteMarkovChain ι) (u v w : ι → ℝ) :
    innerPi M u (fun i => v i + w i) = innerPi M u v + innerPi M u w := by
  unfold innerPi
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma innerPi_sub_left (M : FiniteMarkovChain ι) (u v w : ι → ℝ) :
    innerPi M (fun i => u i - v i) w = innerPi M u w - innerPi M v w := by
  unfold innerPi
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma innerPi_sub_right (M : FiniteMarkovChain ι) (u v w : ι → ℝ) :
    innerPi M u (fun i => v i - w i) = innerPi M u v - innerPi M u w := by
  unfold innerPi
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma innerPi_smul_left (M : FiniteMarkovChain ι) (c : ℝ) (u v : ι → ℝ) :
    innerPi M (fun i => c * u i) v = c * innerPi M u v := by
  unfold innerPi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma innerPi_smul_right (M : FiniteMarkovChain ι) (c : ℝ) (u v : ι → ℝ) :
    innerPi M u (fun i => c * v i) = c * innerPi M u v := by
  unfold innerPi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma normSqPi_nonneg (M : FiniteMarkovChain ι) (u : ι → ℝ) :
    0 ≤ normSqPi M u := by
  unfold normSqPi innerPi
  refine Finset.sum_nonneg fun i _ => ?_
  have h1 : M.pi i * u i * u i = M.pi i * (u i) ^ 2 := by ring
  rw [h1]
  exact mul_nonneg (le_of_lt (M.hpi_pos i)) (sq_nonneg _)

private lemma innerPi_sq_le (M : FiniteMarkovChain ι) (u v : ι → ℝ) :
    (innerPi M u v) ^ 2 ≤ normSqPi M u * normSqPi M v := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i => Real.sqrt (M.pi i) * u i) (fun i => Real.sqrt (M.pi i) * v i)
  have hL : ∑ i : ι, (Real.sqrt (M.pi i) * u i) * (Real.sqrt (M.pi i) * v i) = innerPi M u v := by
    unfold innerPi
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsq : Real.sqrt (M.pi i) * Real.sqrt (M.pi i) = M.pi i :=
      Real.mul_self_sqrt (le_of_lt (M.hpi_pos i))
    calc (Real.sqrt (M.pi i) * u i) * (Real.sqrt (M.pi i) * v i)
        = (Real.sqrt (M.pi i) * Real.sqrt (M.pi i)) * u i * v i := by ring
      _ = M.pi i * u i * v i := by rw [hsq]
  have hR1 : ∑ i : ι, (Real.sqrt (M.pi i) * u i) ^ 2 = normSqPi M u := by
    unfold normSqPi innerPi
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsq : (Real.sqrt (M.pi i)) ^ 2 = M.pi i := Real.sq_sqrt (le_of_lt (M.hpi_pos i))
    calc (Real.sqrt (M.pi i) * u i) ^ 2 = (Real.sqrt (M.pi i)) ^ 2 * (u i) ^ 2 := by ring
      _ = M.pi i * u i * u i := by rw [hsq]; ring
  have hR2 : ∑ i : ι, (Real.sqrt (M.pi i) * v i) ^ 2 = normSqPi M v := by
    unfold normSqPi innerPi
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsq : (Real.sqrt (M.pi i)) ^ 2 = M.pi i := Real.sq_sqrt (le_of_lt (M.hpi_pos i))
    calc (Real.sqrt (M.pi i) * v i) ^ 2 = (Real.sqrt (M.pi i)) ^ 2 * (v i) ^ 2 := by ring
      _ = M.pi i * v i * v i := by rw [hsq]; ring
  rwa [hL, hR1, hR2] at hcs

private lemma gen_sub (M : FiniteMarkovChain ι) (u v : ι → ℝ) :
    gen M (fun i => u i - v i) = fun i => gen M u i - gen M v i := by
  funext i
  unfold gen
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

end BasicHelpers

section ChainCombinators

/-- Reversibly couple a single silent state `Fin.last N` of stationary mass `1 - p_act` to a chain
`M` on `Fin N` (mass `p_act`), with uniform exit rate `δ > 0` from every active state to the silent
state. Silent-state edges carry zero current and preserve exact ring eigenmodes with decay `+δ`. -/
private noncomputable def addSilentState {N : ℕ} (M : FiniteMarkovChain (Fin N))
    (p_act δ : ℝ) (hp0 : 0 < p_act) (hp1 : p_act < 1) (hδ : 0 < δ) :
    FiniteMarkovChain (Fin (N + 1)) where
  pi := Fin.snoc (fun a => p_act * M.pi a) (1 - p_act)
  hpi_pos := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.snoc_last]; linarith
    · intro a; simp only [Fin.snoc_castSucc]; exact mul_pos hp0 (M.hpi_pos a)
  hpi_sum := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, ← Finset.mul_sum, M.hpi_sum]
    ring
  k := fun i j =>
    Fin.lastCases
      (Fin.lastCases 0 (fun b => δ * (p_act / (1 - p_act)) * M.pi b) j)
      (fun a => Fin.lastCases δ (fun b => M.k a b) j)
      i
  hk_nonneg := by
    intro i j
    refine Fin.lastCases ?_ (fun a => ?_) i
    · refine Fin.lastCases (by simp) (fun b => ?_) j
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      have h1p : 0 < 1 - p_act := by linarith
      exact mul_nonneg (mul_nonneg (le_of_lt hδ) (div_nonneg (le_of_lt hp0) (le_of_lt h1p)))
        (le_of_lt (M.hpi_pos b))
    · refine Fin.lastCases (by simp only [Fin.lastCases_castSucc, Fin.lastCases_last]; exact le_of_lt hδ)
        (fun b => by simp only [Fin.lastCases_castSucc]; exact M.hk_nonneg a b) j
  hk_diag := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro a; simp [M.hk_diag a]
  hk_rev_supp := by
    intro i j
    have h1p : 0 < 1 - p_act := by linarith
    refine Fin.lastCases ?_ (fun a => ?_) i
    · refine Fin.lastCases (by simp) (fun b => ?_) j
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      have hpos : 0 < δ * (p_act / (1 - p_act)) * M.pi b :=
        mul_pos (mul_pos hδ (div_pos hp0 h1p)) (M.hpi_pos b)
      exact ⟨fun _ => hδ, fun _ => hpos⟩
    · refine Fin.lastCases ?_ (fun b => by simp only [Fin.lastCases_castSucc]; exact M.hk_rev_supp a b) j
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
      have hpos : 0 < δ * (p_act / (1 - p_act)) * M.pi a :=
        mul_pos (mul_pos hδ (div_pos hp0 h1p)) (M.hpi_pos a)
      exact ⟨fun _ => hpos, fun _ => hδ⟩
  hstat := by
    intro i
    have h1p : 1 - p_act ≠ 0 := by linarith
    refine Fin.lastCases ?_ ?_ i
    · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.lastCases_last, Fin.lastCases_castSucc,
        mul_zero, add_zero]
      refine Finset.sum_congr rfl fun a _ => by field_simp [h1p]
    · intro a
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.lastCases_castSucc, Fin.lastCases_last]
      have hring : ∑ b : Fin N, p_act * M.pi a * M.k a b = ∑ b : Fin N, p_act * M.pi b * M.k b a := by
        calc ∑ b : Fin N, p_act * M.pi a * M.k a b
            = p_act * ∑ b : Fin N, M.pi a * M.k a b := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
          _ = p_act * ∑ b : Fin N, M.pi b * M.k b a := by rw [M.hstat a]
          _ = ∑ b : Fin N, p_act * M.pi b * M.k b a := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      have hsil : p_act * M.pi a * δ = (1 - p_act) * (δ * (p_act / (1 - p_act)) * M.pi a) := by
        field_simp [h1p]
      linarith

private lemma addSilentState_irreducible {N : ℕ} (M : FiniteMarkovChain (Fin N))
    (p_act δ : ℝ) (hp0 : 0 < p_act) (hp1 : p_act < 1) (hδ : 0 < δ) :
    IsIrreducible (addSilentState M p_act δ hp0 hp1 hδ) := by
  let M' := addSilentState M p_act δ hp0 hp1 hδ
  have h1p : 0 < 1 - p_act := by linarith
  have hto : ∀ i : Fin (N + 1), Relation.ReflTransGen (fun a b => 0 < M'.k a b) i (Fin.last N) := by
    intro i
    refine Fin.lastCases Relation.ReflTransGen.refl (fun a => ?_) i
    exact Relation.ReflTransGen.single (by simp [M', addSilentState, hδ])
  have hfrom : ∀ j : Fin (N + 1), Relation.ReflTransGen (fun a b => 0 < M'.k a b) (Fin.last N) j := by
    intro j
    refine Fin.lastCases Relation.ReflTransGen.refl (fun b => ?_) j
    refine Relation.ReflTransGen.single ?_
    simp only [M', addSilentState, Fin.lastCases_last, Fin.lastCases_castSucc]
    exact mul_pos (mul_pos hδ (div_pos hp0 h1p)) (M.hpi_pos b)
  intro i j
  exact (hto i).trans (hfrom j)

private lemma addSilentState_entropyProd {N : ℕ} (M : FiniteMarkovChain (Fin N))
    (p_act δ : ℝ) (hp0 : 0 < p_act) (hp1 : p_act < 1) (hδ : 0 < δ) :
    entropyProd (addSilentState M p_act δ hp0 hp1 hδ) = p_act * entropyProd M := by
  let M' := addSilentState M p_act δ hp0 hp1 hδ
  have h1p : 1 - p_act ≠ 0 := by linarith
  have hpne : p_act ≠ 0 := ne_of_gt hp0
  have hcur_sil1 : ∀ a : Fin N, current M' a.castSucc (Fin.last N) = 0 := by
    intro a
    simp only [current, flow, M', addSilentState, Fin.snoc_castSucc, Fin.snoc_last,
      Fin.lastCases_castSucc, Fin.lastCases_last]
    field_simp [h1p]; ring
  have hcur_sil2 : ∀ a : Fin N, current M' (Fin.last N) a.castSucc = 0 := by
    intro a
    rw [current_antisymm, hcur_sil1, neg_zero]
  have hcur_sil3 : current M' (Fin.last N) (Fin.last N) = 0 := by
    simp [current, flow]
  unfold entropyProd
  rw [Fin.sum_univ_castSucc]
  have hlast_zero : ∑ j : Fin (N + 1),
      current M' (Fin.last N) j * Real.log (flow M' (Fin.last N) j / flow M' j (Fin.last N)) = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp [hcur_sil2, hcur_sil3]
  rw [hlast_zero, add_zero]
  have hrow : ∀ a : Fin N,
      ∑ j : Fin (N + 1), current M' a.castSucc j * Real.log (flow M' a.castSucc j / flow M' j a.castSucc) =
      p_act * ∑ b : Fin N, current M a b * Real.log (flow M a b / flow M b a) := by
    intro a
    rw [Fin.sum_univ_castSucc, hcur_sil1, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hf1 : flow M' a.castSucc b.castSucc = p_act * flow M a b := by
      simp [flow, M', addSilentState]; ring
    have hf2 : flow M' b.castSucc a.castSucc = p_act * flow M b a := by
      simp [flow, M', addSilentState]; ring
    simp only [current, hf1, hf2]
    rw [mul_div_mul_left _ _ hpne]
    ring
  have hsum : ∑ a : Fin N, ∑ j : Fin (N + 1),
      current M' a.castSucc j * Real.log (flow M' a.castSucc j / flow M' j a.castSucc) =
      p_act * ∑ a : Fin N, ∑ b : Fin N, current M a b * Real.log (flow M a b / flow M b a) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => hrow a
  change (1 / 2 : ℝ) * _ = p_act * ((1 / 2 : ℝ) * _)
  rw [hsum]; ring

/-- Extend a function `u : Fin N → ℝ` by `0` on the silent state `Fin.last N`. -/
private def extZero {N : ℕ} (u : Fin N → ℝ) : Fin (N + 1) → ℝ :=
  Fin.snoc u 0

private lemma addSilentState_expPi_extZero {N : ℕ} (M : FiniteMarkovChain (Fin N))
    (p_act δ : ℝ) (hp0 : 0 < p_act) (hp1 : p_act < 1) (hδ : 0 < δ) (u : Fin N → ℝ) :
    expPi (addSilentState M p_act δ hp0 hp1 hδ) (extZero u) = p_act * expPi M u := by
  unfold expPi extZero addSilentState
  dsimp only
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

private lemma addSilentState_innerPi_extZero {N : ℕ} (M : FiniteMarkovChain (Fin N))
    (p_act δ : ℝ) (hp0 : 0 < p_act) (hp1 : p_act < 1) (hδ : 0 < δ) (u v : Fin N → ℝ) :
    innerPi (addSilentState M p_act δ hp0 hp1 hδ) (extZero u) (extZero v) = p_act * innerPi M u v := by
  unfold innerPi extZero addSilentState
  dsimp only
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

private lemma addSilentState_gen_extZero {N : ℕ} (M : FiniteMarkovChain (Fin N))
    (p_act δ : ℝ) (hp0 : 0 < p_act) (hp1 : p_act < 1) (hδ : 0 < δ)
    (u : Fin N → ℝ) (hu0 : expPi M u = 0) :
    gen (addSilentState M p_act δ hp0 hp1 hδ) (extZero u) =
      extZero (fun a => gen M u a - δ * u a) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · unfold gen extZero addSilentState
    dsimp only
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.lastCases_last, Fin.lastCases_castSucc,
      sub_zero, mul_zero, add_zero]
    have hsum : ∑ b : Fin N, δ * (p_act / (1 - p_act)) * M.pi b * u b =
        δ * (p_act / (1 - p_act)) * expPi M u := by
      unfold expPi
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hsum, hu0, mul_zero]
  · intro a
    unfold gen extZero addSilentState
    dsimp only
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.lastCases_castSucc, Fin.lastCases_last]
    ring

end ChainCombinators

section BiasedRing

/-- Modular successor on `Fin N` (`(j + 1) mod N`). -/
private def ringNext {N : ℕ} (hN : 0 < N) (j : Fin N) : Fin N :=
  ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩

/-- Modular predecessor on `Fin N` (`(j + N - 1) mod N`). -/
private def ringPrev {N : ℕ} (hN : 0 < N) (j : Fin N) : Fin N :=
  ⟨(j.val + N - 1) % N, Nat.mod_lt _ hN⟩

private lemma ringNext_prev {N : ℕ} (hN : 0 < N) (j : Fin N) :
    ringNext hN (ringPrev hN j) = j := by
  apply Fin.ext
  change ((j.val + N - 1) % N + 1) % N = j.val
  have h1 : j.val + N - 1 + 1 = j.val + N := by omega
  rw [Nat.mod_add_mod, h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

private lemma ringPrev_next {N : ℕ} (hN : 0 < N) (j : Fin N) :
    ringPrev hN (ringNext hN j) = j := by
  apply Fin.ext
  change ((j.val + 1) % N + N - 1) % N = j.val
  have hlt : (j.val + 1) % N < N := Nat.mod_lt _ hN
  by_cases hj : j.val + 1 < N
  · rw [Nat.mod_eq_of_lt hj]
    have h1 : j.val + 1 + N - 1 = j.val + N := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  · have hjeq : j.val + 1 = N := by omega
    rw [hjeq, Nat.mod_self, zero_add]
    have : N - 1 = j.val := by omega
    rw [this, Nat.mod_eq_of_lt j.isLt]

private lemma ringNext_ne_self {N : ℕ} (hN : 2 ≤ N) (j : Fin N) :
    ringNext (by omega : 0 < N) j ≠ j := by
  intro h
  have hv := congrArg Fin.val h
  change (j.val + 1) % N = j.val at hv
  by_cases hj : j.val + 1 < N
  · rw [Nat.mod_eq_of_lt hj] at hv; omega
  · have : j.val + 1 = N := by omega
    rw [this, Nat.mod_self] at hv; omega

private lemma ringPrev_ne_self {N : ℕ} (hN : 2 ≤ N) (j : Fin N) :
    ringPrev (by omega : 0 < N) j ≠ j := by
  intro h
  have := congrArg (ringNext (by omega : 0 < N)) h
  rw [ringNext_prev] at this
  exact ringNext_ne_self hN j this.symm

private lemma ringNext_ne_prev {N : ℕ} (hN : 3 ≤ N) (j : Fin N) :
    ringNext (by omega : 0 < N) j ≠ ringPrev (by omega : 0 < N) j := by
  intro h
  have hv := congrArg Fin.val h
  change (j.val + 1) % N = (j.val + N - 1) % N at hv
  have hj := j.isLt
  by_cases h1 : j.val = 0
  · rw [h1, zero_add, zero_add, Nat.mod_eq_of_lt (by omega : 1 < N),
      Nat.mod_eq_of_lt (by omega : N - 1 < N)] at hv
    omega
  · by_cases h2 : j.val + 1 < N
    · rw [Nat.mod_eq_of_lt h2] at hv
      have h3 : (j.val + N - 1) % N = j.val - 1 := by
        have : j.val + N - 1 = (j.val - 1) + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h3] at hv; omega
    · have h3 : j.val + 1 = N := by omega
      rw [h3, Nat.mod_self] at hv
      have h4 : (j.val + N - 1) % N = j.val - 1 := by
        have : j.val + N - 1 = (j.val - 1) + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h4] at hv; omega

/-- Biased `N`-cycle (`N ≥ 3`) with uniform stationary measure `1/N`, forward rate `kp > 0`,
and backward rate `km > 0`. -/
private noncomputable def biasedRing (N : ℕ) (hN : 3 ≤ N) (kp km : ℝ) (hkp : 0 < kp) (hkm : 0 < km) :
    FiniteMarkovChain (Fin N) where
  pi := fun _ => (1 : ℝ) / N
  hpi_pos := fun _ => by
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    positivity
  hpi_sum := by
    have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hNne]
  k := fun i j =>
    if j = ringNext (by omega) i then kp
    else if j = ringPrev (by omega) i then km
    else 0
  hk_nonneg := fun i j => by
    split_ifs <;> linarith
  hk_diag := fun i => by
    have h1 : i ≠ ringNext (by omega) i := (ringNext_ne_self (by omega) i).symm
    have h2 : i ≠ ringPrev (by omega) i := (ringPrev_ne_self (by omega) i).symm
    simp [h1, h2]
  hk_rev_supp := fun i j => by
    have hN0 : 0 < N := by omega
    have hnp : ∀ a : Fin N, ringNext hN0 a ≠ ringPrev hN0 a := ringNext_ne_prev hN
    constructor <;> intro h
    · by_cases h1 : j = ringNext hN0 i
      · subst h1
        have hprev : i = ringPrev hN0 (ringNext hN0 i) := (ringPrev_next hN0 i).symm
        have hne : i ≠ ringNext hN0 (ringNext hN0 i) := fun heq =>
          hnp (ringNext hN0 i) (heq.symm.trans hprev)
        split_ifs with c1
        · exact absurd c1 hne
        · exact hkm
      · by_cases h2 : j = ringPrev hN0 i
        · subst h2
          have hnext : i = ringNext hN0 (ringPrev hN0 i) := (ringNext_prev hN0 i).symm
          split_ifs with c1
          · exact hkp
          · exact absurd hnext c1
        · simp [h1, h2] at h
    · by_cases h1 : i = ringNext hN0 j
      · subst h1
        have hprev : j = ringPrev hN0 (ringNext hN0 j) := (ringPrev_next hN0 j).symm
        have hne : j ≠ ringNext hN0 (ringNext hN0 j) := fun heq =>
          hnp (ringNext hN0 j) (heq.symm.trans hprev)
        split_ifs with c1
        · exact absurd c1 hne
        · exact hkm
      · by_cases h2 : i = ringPrev hN0 j
        · subst h2
          have hnext : j = ringNext hN0 (ringPrev hN0 j) := (ringNext_prev hN0 j).symm
          split_ifs with c1
          · exact hkp
          · exact absurd hnext c1
        · simp [h1, h2] at h
  hstat := fun i => by
    have hN0 : 0 < N := by omega
    have hnp : ringNext hN0 i ≠ ringPrev hN0 i := ringNext_ne_prev hN i
    have hL : ∑ j : Fin N, (1 / (N : ℝ)) *
        (if j = ringNext hN0 i then kp else if j = ringPrev hN0 i then km else 0) =
        (1 / (N : ℝ)) * (kp + km) := by
      rw [← Finset.mul_sum]
      congr 1
      have hsplit : ∀ j : Fin N,
          (if j = ringNext hN0 i then kp else if j = ringPrev hN0 i then km else 0) =
          (if j = ringNext hN0 i then kp else 0) + (if j = ringPrev hN0 i then km else 0) := by
        intro j
        by_cases h1 : j = ringNext hN0 i
        · subst h1; simp [hnp]
        · simp [h1]
      simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hR : ∑ j : Fin N, (1 / (N : ℝ)) *
        (if i = ringNext hN0 j then kp else if i = ringPrev hN0 j then km else 0) =
        (1 / (N : ℝ)) * (kp + km) := by
      rw [← Finset.mul_sum]
      congr 1
      have h1 : ∀ j : Fin N, (i = ringNext hN0 j) ↔ (j = ringPrev hN0 i) := fun j =>
        ⟨fun h => by rw [h, ringPrev_next], fun h => by rw [h, ringNext_prev]⟩
      have h2 : ∀ j : Fin N, (i = ringPrev hN0 j) ↔ (j = ringNext hN0 i) := fun j =>
        ⟨fun h => by rw [h, ringNext_prev], fun h => by rw [h, ringPrev_next]⟩
      have hsplit : ∀ j : Fin N,
          (if i = ringNext hN0 j then kp else if i = ringPrev hN0 j then km else 0) =
          (if j = ringPrev hN0 i then kp else 0) + (if j = ringNext hN0 i then km else 0) := by
        intro j
        by_cases ha : j = ringPrev hN0 i
        · have hb : j ≠ ringNext hN0 i := by rw [ha]; exact hnp.symm
          have h1a : i = ringNext hN0 j := (h1 j).mpr ha
          split_ifs; ring
        · by_cases hb : j = ringNext hN0 i
          · have h1a : ¬ i = ringNext hN0 j := mt (h1 j).mp ha
            have h2b : i = ringPrev hN0 j := (h2 j).mpr hb
            split_ifs; ring
          · have h1a : ¬ i = ringNext hN0 j := mt (h1 j).mp ha
            have h2b : ¬ i = ringPrev hN0 j := mt (h2 j).mp hb
            split_ifs; ring
      simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hL, hR]

private lemma biasedRing_irreducible (N : ℕ) (hN : 3 ≤ N) (kp km : ℝ)
    (hkp : 0 < kp) (hkm : 0 < km) :
    IsIrreducible (biasedRing N hN kp km hkp hkm) := by
  have hN0 : 0 < N := by omega
  let M := biasedRing N hN kp km hkp hkm
  have hstep : ∀ a : Fin N, 0 < M.k a (ringNext hN0 a) := fun a => by
    simp [M, biasedRing, hkp]
  have hfrom0 : ∀ (d : ℕ) (hd : d < N),
      Relation.ReflTransGen (fun a b => 0 < M.k a b) ⟨0, hN0⟩ ⟨d, hd⟩ := by
    intro d
    induction d with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      refine hprev.tail ?_
      have hnext : ringNext hN0 ⟨d, by omega⟩ = ⟨d + 1, hd⟩ := by
        apply Fin.ext; exact Nat.mod_eq_of_lt hd
      rw [← hnext]; exact hstep _
  have hto0 : ∀ (d : ℕ) (hd : d < N),
      Relation.ReflTransGen (fun a b => 0 < M.k a b) ⟨d, hd⟩ ⟨0, hN0⟩ := by
    intro d hd
    have hrem : ∀ (r : ℕ) (a : Fin N), a.val + r = N →
        Relation.ReflTransGen (fun x y => 0 < M.k x y) a ⟨0, hN0⟩ := by
      intro r
      induction r with
      | zero => intro a ha; have := a.isLt; omega
      | succ r ih =>
        intro a ha
        by_cases hr0 : r = 0
        · subst hr0
          have hnext : ringNext hN0 a = ⟨0, hN0⟩ := by
            apply Fin.ext; change (a.val + 1) % N = 0; rw [ha, Nat.mod_self]
          exact Relation.ReflTransGen.single (hnext ▸ hstep a)
        · have hlt : a.val + 1 < N := by omega
          have hnext : ringNext hN0 a = ⟨a.val + 1, hlt⟩ := by
            apply Fin.ext; exact Nat.mod_eq_of_lt hlt
          have hsum_r : (⟨a.val + 1, hlt⟩ : Fin N).val + r = N := by dsimp only; omega
          exact Relation.ReflTransGen.head (hnext ▸ hstep a) (ih ⟨a.val + 1, hlt⟩ hsum_r)
    by_cases hd0 : d = 0
    · subst hd0; exact Relation.ReflTransGen.refl
    · exact hrem (N - d) ⟨d, hd⟩ (by dsimp only; omega)
  intro i j
  exact (hto0 i.val i.isLt).trans (hfrom0 j.val j.isLt)

private lemma biasedRing_gen (N : ℕ) (hN : 3 ≤ N) (kp km : ℝ)
    (hkp : 0 < kp) (hkm : 0 < km) (u : Fin N → ℝ) (i : Fin N) :
    gen (biasedRing N hN kp km hkp hkm) u i =
      kp * (u (ringNext (by omega) i) - u i) + km * (u (ringPrev (by omega) i) - u i) := by
  have hN0 : 0 < N := by omega
  have hnp : ringNext hN0 i ≠ ringPrev hN0 i := ringNext_ne_prev hN i
  unfold gen biasedRing
  dsimp only
  have hsplit : ∀ j : Fin N,
      (if j = ringNext hN0 i then kp else if j = ringPrev hN0 i then km else 0) * (u j - u i) =
      (if j = ringNext hN0 i then kp * (u j - u i) else 0) +
      (if j = ringPrev hN0 i then km * (u j - u i) else 0) := by
    intro j
    by_cases h1 : j = ringNext hN0 i
    · subst h1; simp [hnp]
    · by_cases h2 : j = ringPrev hN0 i
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma biasedRing_entropyProd (N : ℕ) (hN : 3 ≤ N) (kp km : ℝ)
    (hkp : 0 < kp) (hkm : 0 < km) :
    entropyProd (biasedRing N hN kp km hkp hkm) = (kp - km) * Real.log (kp / km) := by
  have hN0 : 0 < N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  let M := biasedRing N hN kp km hkp hkm
  have hrow : ∀ i : Fin N,
      ∑ j : Fin N, current M i j * Real.log (flow M i j / flow M j i) =
      (2 / (N : ℝ)) * ((kp - km) * Real.log (kp / km)) := by
    intro i
    have hnp : ringNext hN0 i ≠ ringPrev hN0 i := ringNext_ne_prev hN i
    have hsplit : ∀ j : Fin N,
        current M i j * Real.log (flow M i j / flow M j i) =
        (if j = ringNext hN0 i then (1 / (N : ℝ)) * (kp - km) * Real.log (kp / km) else 0) +
        (if j = ringPrev hN0 i then (1 / (N : ℝ)) * (km - kp) * Real.log (km / kp) else 0) := by
      intro j
      by_cases h1 : j = ringNext hN0 i
      · subst h1
        have hprev : i = ringPrev hN0 (ringNext hN0 i) := (ringPrev_next hN0 i).symm
        have hne : i ≠ ringNext hN0 (ringNext hN0 i) := fun heq =>
          ringNext_ne_prev hN (ringNext hN0 i) (heq.symm.trans hprev)
        have hf1 : flow M i (ringNext hN0 i) = (1 / (N : ℝ)) * kp := by simp [flow, M, biasedRing]
        have hf2 : flow M (ringNext hN0 i) i = (1 / (N : ℝ)) * km := by
          unfold flow M biasedRing; dsimp only
          split_ifs with c1
          · exact absurd c1 hne
          · rfl
        simp only [current, hf1, hf2, hnp, ↓reduceIte, add_zero]
        rw [mul_div_mul_left _ _ (by positivity)]
        ring
      · by_cases h2 : j = ringPrev hN0 i
        · subst h2
          have hnext : i = ringNext hN0 (ringPrev hN0 i) := (ringNext_prev hN0 i).symm
          have hf1 : flow M i (ringPrev hN0 i) = (1 / (N : ℝ)) * km := by
            simp [flow, M, biasedRing, h1]
          have hf2 : flow M (ringPrev hN0 i) i = (1 / (N : ℝ)) * kp := by
            unfold flow M biasedRing; dsimp only
            split_ifs with c1
            · rfl
            · exact absurd hnext c1
          simp only [current, hf1, hf2, h1, ↓reduceIte, zero_add]
          rw [mul_div_mul_left _ _ (by positivity)]
          ring
        · have hf1 : flow M i j = 0 := by simp [flow, M, biasedRing, h1, h2]
          have h1' : i ≠ ringNext hN0 j := fun h => h2 (by rw [h, ringPrev_next])
          have h2' : i ≠ ringPrev hN0 j := fun h => h1 (by rw [h, ringNext_prev])
          have hf2 : flow M j i = 0 := by simp [flow, M, biasedRing, h1', h2']
          simp [current, hf1, hf2, h1, h2]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hlog_inv : Real.log (km / kp) = -Real.log (kp / km) := by
      rw [Real.log_div (ne_of_gt hkm) (ne_of_gt hkp), Real.log_div (ne_of_gt hkp) (ne_of_gt hkm)]
      ring
    rw [hlog_inv]; ring
  unfold entropyProd
  have hsum : ∑ i : Fin N, ∑ j : Fin N, current M i j * Real.log (flow M i j / flow M j i) =
      (N : ℝ) * ((2 / (N : ℝ)) * ((kp - km) * Real.log (kp / km))) := by
    rw [Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  change (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, current M i j * Real.log (flow M i j / flow M j i) = _
  rw [hsum]
  field_simp [hNne]

/-- Trig angle `θ_N = 2π / N` applied to `ringNext` shifts by `+θ_N` modulo `2π`. -/
private lemma cos_sin_ringNext {N : ℕ} (hN : 0 < N) (φ : ℝ) (j : Fin N) :
    let θ := 2 * Real.pi / (N : ℝ)
    Real.cos (θ * ((ringNext hN j).val : ℝ) + φ) = Real.cos (θ * (j.val : ℝ) + φ + θ) ∧
    Real.sin (θ * ((ringNext hN j).val : ℝ) + φ) = Real.sin (θ * (j.val : ℝ) + φ + θ) := by
  intro θ
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  by_cases hj : j.val + 1 < N
  · have hv : ((ringNext hN j).val : ℝ) = (j.val : ℝ) + 1 := by
      change (((j.val + 1) % N : ℕ) : ℝ) = (j.val : ℝ) + 1
      rw [Nat.mod_eq_of_lt hj]; push_cast; ring
    rw [hv]; constructor <;> congr 1 <;> ring
  · have hjeq : j.val + 1 = N := by omega
    have hv : ((ringNext hN j).val : ℝ) = 0 := by
      change (((j.val + 1) % N : ℕ) : ℝ) = 0
      rw [hjeq, Nat.mod_self]; simp
    have hdiff : θ * (j.val : ℝ) + φ + θ = φ + 2 * Real.pi := by
      have hjr : (j.val : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hjeq
      have h1 : θ * (j.val : ℝ) + φ + θ = φ + θ * ((j.val : ℝ) + 1) := by ring
      rw [h1, hjr]
      dsimp only [θ]; field_simp [hNne]
    rw [hv, mul_zero, zero_add, hdiff, Real.cos_add_two_pi, Real.sin_add_two_pi]
    exact ⟨rfl, rfl⟩

/-- Trig angle `θ_N = 2π / N` applied to `ringPrev` shifts by `-θ_N` modulo `2π`. -/
private lemma cos_sin_ringPrev {N : ℕ} (hN : 0 < N) (φ : ℝ) (j : Fin N) :
    let θ := 2 * Real.pi / (N : ℝ)
    Real.cos (θ * ((ringPrev hN j).val : ℝ) + φ) = Real.cos (θ * (j.val : ℝ) + φ - θ) ∧
    Real.sin (θ * ((ringPrev hN j).val : ℝ) + φ) = Real.sin (θ * (j.val : ℝ) + φ - θ) := by
  intro θ
  have h := cos_sin_ringNext hN φ (ringPrev hN j)
  rw [ringNext_prev] at h
  dsimp only at h
  constructor
  · have hc := Real.cos_sub (θ * ((ringPrev hN j).val : ℝ) + φ + θ) θ
    have hcs : θ * ((ringPrev hN j).val : ℝ) + φ + θ - θ = θ * ((ringPrev hN j).val : ℝ) + φ := by ring
    rw [hcs] at hc
    change Real.cos (θ * ((ringPrev hN j).val : ℝ) + φ) = _
    rw [hc, ← h.1, ← h.2, ← Real.cos_sub]
  · have hs := Real.sin_sub (θ * ((ringPrev hN j).val : ℝ) + φ + θ) θ
    have hcs : θ * ((ringPrev hN j).val : ℝ) + φ + θ - θ = θ * ((ringPrev hN j).val : ℝ) + φ := by ring
    rw [hcs] at hs
    change Real.sin (θ * ((ringPrev hN j).val : ℝ) + φ) = _
    rw [hs, ← h.1, ← h.2, ← Real.sin_sub]

/-- Exact first-harmonic action of `biasedRing` on `u_c(j) = cos(θ j + φ)` and
`u_s(j) = sin(θ j + φ)`:
`L u_c = -γ u_c - ω u_s` and `L u_s = ω u_c - γ u_s`, where
`γ = (kp + km) (1 - cos θ)` and `ω = (kp - km) sin θ`. -/
private lemma biasedRing_gen_cos_sin (N : ℕ) (hN : 3 ≤ N) (kp km : ℝ)
    (hkp : 0 < kp) (hkm : 0 < km) (φ : ℝ) :
    let θ := 2 * Real.pi / (N : ℝ)
    let γ := (kp + km) * (1 - Real.cos θ)
    let ω := (kp - km) * Real.sin θ
    let uc : Fin N → ℝ := fun j => Real.cos (θ * (j.val : ℝ) + φ)
    let us : Fin N → ℝ := fun j => Real.sin (θ * (j.val : ℝ) + φ)
    (∀ j, gen (biasedRing N hN kp km hkp hkm) uc j = -γ * uc j - ω * us j) ∧
    (∀ j, gen (biasedRing N hN kp km hkp hkm) us j = ω * uc j - γ * us j) := by
  intro θ γ ω uc us
  have hN0 : 0 < N := by omega
  constructor
  · intro j
    rw [biasedRing_gen]
    have hnext := (cos_sin_ringNext hN0 φ j).1
    have hprev := (cos_sin_ringPrev hN0 φ j).1
    simp only [uc, us] at hnext hprev ⊢
    rw [hnext, hprev, Real.cos_add, Real.cos_sub]
    dsimp only [γ, ω]; ring
  · intro j
    rw [biasedRing_gen]
    have hnext := (cos_sin_ringNext hN0 φ j).2
    have hprev := (cos_sin_ringPrev hN0 φ j).2
    simp only [uc, us] at hnext hprev ⊢
    rw [hnext, hprev, Real.sin_add, Real.sin_sub]
    dsimp only [γ, ω]; ring

/-- On a `4m`-cycle (`m ≥ 1`), `∑ cos(θ j + φ) = 0`, `∑ sin(θ j + φ) = 0`,
`∑ cos²(θ j + φ) = 2m`, and `∑ sin²(θ j + φ) = 2m`. -/
private lemma ring4m_trig_sums (m : ℕ) (hm : 1 ≤ m) (φ : ℝ) :
    let N := 4 * m
    let θ := 2 * Real.pi / (N : ℝ)
    (∑ j : Fin N, Real.cos (θ * (j.val : ℝ) + φ) = 0) ∧
    (∑ j : Fin N, Real.sin (θ * (j.val : ℝ) + φ) = 0) ∧
    (∑ j : Fin N, (Real.cos (θ * (j.val : ℝ) + φ)) ^ 2 = (2 * m : ℝ)) ∧
    (∑ j : Fin N, (Real.sin (θ * (j.val : ℝ) + φ)) ^ 2 = (2 * m : ℝ)) := by
  intro N θ
  have hN0 : 0 < N := by omega
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  let half : Fin N ≃ Fin N :=
    { toFun := fun j => ⟨(j.val + 2 * m) % N, Nat.mod_lt _ hN0⟩
      invFun := fun j => ⟨(j.val + 2 * m) % N, Nat.mod_lt _ hN0⟩
      left_inv := fun j => by
        apply Fin.ext
        change ((j.val + 2 * m) % N + 2 * m) % N = j.val
        have h1 : j.val + 2 * m + 2 * m = j.val + N := by omega
        rw [Nat.mod_add_mod, h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      right_inv := fun j => by
        apply Fin.ext
        change ((j.val + 2 * m) % N + 2 * m) % N = j.val
        have h1 : j.val + 2 * m + 2 * m = j.val + N := by omega
        rw [Nat.mod_add_mod, h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt] }
  let qtr : Fin N ≃ Fin N :=
    { toFun := fun j => ⟨(j.val + m) % N, Nat.mod_lt _ hN0⟩
      invFun := fun j => ⟨(j.val + 3 * m) % N, Nat.mod_lt _ hN0⟩
      left_inv := fun j => by
        apply Fin.ext
        change ((j.val + m) % N + 3 * m) % N = j.val
        have h1 : j.val + m + 3 * m = j.val + N := by omega
        rw [Nat.mod_add_mod, h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      right_inv := fun j => by
        apply Fin.ext
        change ((j.val + 3 * m) % N + m) % N = j.val
        have h1 : j.val + 3 * m + m = j.val + N := by omega
        rw [Nat.mod_add_mod, h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt] }
  have hhalf_ang : ∀ j : Fin N,
      Real.cos (θ * ((half j).val : ℝ) + φ) = -Real.cos (θ * (j.val : ℝ) + φ) ∧
      Real.sin (θ * ((half j).val : ℝ) + φ) = -Real.sin (θ * (j.val : ℝ) + φ) := by
    intro j
    have hθ2m : θ * (2 * m : ℝ) = Real.pi := by
      have hNr : (N : ℝ) = 4 * (m : ℝ) := by exact_mod_cast (rfl : N = 4 * m)
      dsimp only [θ]; rw [hNr]; field_simp [show (m : ℝ) ≠ 0 by exact_mod_cast (by omega : m ≠ 0)]; ring
    by_cases hj : j.val + 2 * m < N
    · have hv : ((half j).val : ℝ) = (j.val : ℝ) + 2 * m := by
        change (((j.val + 2 * m) % N : ℕ) : ℝ) = _
        rw [Nat.mod_eq_of_lt hj]; push_cast; ring
      rw [hv]
      have harg : θ * ((j.val : ℝ) + 2 * m) + φ = (θ * (j.val : ℝ) + φ) + Real.pi := by
        linarith [hθ2m]
      rw [harg, Real.cos_add_pi, Real.sin_add_pi]; exact ⟨rfl, rfl⟩
    · have hv : ((half j).val : ℝ) = (j.val : ℝ) - 2 * m := by
        change (((j.val + 2 * m) % N : ℕ) : ℝ) = _
        have h1 : j.val + 2 * m = (j.val - 2 * m) + N := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - 2 * m < N)]
        have hge : 2 * m ≤ j.val := by omega
        rw [Nat.cast_sub hge]; push_cast; ring
      rw [hv]
      have harg : θ * ((j.val : ℝ) - 2 * m) + φ = (θ * (j.val : ℝ) + φ) - Real.pi := by
        linarith [hθ2m]
      rw [harg, Real.cos_sub_pi, Real.sin_sub_pi]; exact ⟨rfl, rfl⟩
  have hqtr_sq : ∀ j : Fin N,
      (Real.cos (θ * ((qtr j).val : ℝ) + φ)) ^ 2 = (Real.sin (θ * (j.val : ℝ) + φ)) ^ 2 := by
    intro j
    have hθm : θ * (m : ℝ) = Real.pi / 2 := by
      have hNr : (N : ℝ) = 4 * (m : ℝ) := by exact_mod_cast (rfl : N = 4 * m)
      dsimp only [θ]; rw [hNr]; field_simp [show (m : ℝ) ≠ 0 by exact_mod_cast (by omega : m ≠ 0)]; ring
    by_cases hj : j.val + m < N
    · have hv : ((qtr j).val : ℝ) = (j.val : ℝ) + m := by
        change (((j.val + m) % N : ℕ) : ℝ) = _
        rw [Nat.mod_eq_of_lt hj]; push_cast; ring
      rw [hv]
      have harg : θ * ((j.val : ℝ) + m) + φ = (θ * (j.val : ℝ) + φ) + Real.pi / 2 := by
        linarith [hθm]
      rw [harg, Real.cos_add_pi_div_two]; ring
    · have hv : ((qtr j).val : ℝ) = (j.val : ℝ) + m - N := by
        change (((j.val + m) % N : ℕ) : ℝ) = _
        have h1 : j.val + m = (j.val + m - N) + N := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val + m - N < N)]
        have hge : N ≤ j.val + m := by omega
        rw [Nat.cast_sub hge]; push_cast; ring
      rw [hv]
      have hθN : θ * (N : ℝ) = 2 * Real.pi := by dsimp only [θ]; field_simp [hNne]
      have harg : θ * ((j.val : ℝ) + m - N) + φ =
          ((θ * (j.val : ℝ) + φ) + Real.pi / 2) - 2 * Real.pi := by
        linarith [hθm, hθN]
      rw [harg, Real.cos_sub_two_pi, Real.cos_add_pi_div_two]; ring
  have hcos_sum : ∑ j : Fin N, Real.cos (θ * (j.val : ℝ) + φ) = 0 := by
    have h := Equiv.sum_comp half (fun j => Real.cos (θ * (j.val : ℝ) + φ))
    simp_rw [(fun j => (hhalf_ang j).1), Finset.sum_neg_distrib] at h
    linarith
  have hsin_sum : ∑ j : Fin N, Real.sin (θ * (j.val : ℝ) + φ) = 0 := by
    have h := Equiv.sum_comp half (fun j => Real.sin (θ * (j.val : ℝ) + φ))
    simp_rw [(fun j => (hhalf_ang j).2), Finset.sum_neg_distrib] at h
    linarith
  have hsq_eq : ∑ j : Fin N, (Real.cos (θ * (j.val : ℝ) + φ)) ^ 2 =
      ∑ j : Fin N, (Real.sin (θ * (j.val : ℝ) + φ)) ^ 2 := by
    rw [← Equiv.sum_comp qtr (fun j => (Real.cos (θ * (j.val : ℝ) + φ)) ^ 2)]
    refine Finset.sum_congr rfl fun j _ => hqtr_sq j
  have hsq_add : (∑ j : Fin N, (Real.cos (θ * (j.val : ℝ) + φ)) ^ 2) +
      (∑ j : Fin N, (Real.sin (θ * (j.val : ℝ) + φ)) ^ 2) = (4 * m : ℝ) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [Real.cos_sq_add_sin_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast (rfl : N = 4 * m)
  exact ⟨hcos_sum, hsin_sum, by linarith, by linarith⟩

/-- Parameter helper: given `ω > 0`, `γ > 0`, and `m ≥ 1` large enough that
`(ω / γ) * (1 - cos θ) / sin θ < 1` (`θ = 2π / (4m)`), the biased `4m`-ring rates
`kp, km` satisfy `0 < km < kp`, `(kp + km)(1 - cos θ) = γ`, `(kp - km) sin θ = ω`,
and `σ = (kp - km) log(kp / km)` satisfies `2 (ω² / γ) / (1 + cos θ) ≤ σ ≤ (2 (ω² / γ) / (1 + cos θ)) / (1 - q)`. -/
private lemma biasedRing_rate_bounds {ω γ : ℝ} (hω : 0 < ω) (hγ : 0 < γ)
    (m : ℕ) (hm : 1 ≤ m)
    (hq_lt : (ω / γ) * ((1 - Real.cos (2 * Real.pi / (4 * m : ℝ))) /
      Real.sin (2 * Real.pi / (4 * m : ℝ))) < 1) :
    let θ := 2 * Real.pi / (4 * m : ℝ)
    let S := γ / (1 - Real.cos θ)
    let D := ω / Real.sin θ
    let kp := (S + D) / 2
    let km := (S - D) / 2
    let q := D / S
    0 < kp ∧ 0 < km ∧ 0 < q ∧ q < 1 ∧
    (kp + km) * (1 - Real.cos θ) = γ ∧
    (kp - km) * Real.sin θ = ω ∧
    (ω ^ 2 / γ) * (2 / (1 + Real.cos θ)) ≤ (kp - km) * Real.log (kp / km) ∧
    (kp - km) * Real.log (kp / km) ≤ (ω ^ 2 / γ) * (2 / (1 + Real.cos θ)) * (1 / (1 - q)) := by
  intro θ S D kp km q
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθ_le : θ ≤ Real.pi / 2 := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp only [θ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  have hθ_lt : θ < Real.pi := by linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hcos_nonneg : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ_le⟩
  have hcos_lt : Real.cos θ < 1 := by
    have hcos_sq : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    nlinarith [sq_pos_of_pos hsin_pos]
  have h1mc : 0 < 1 - Real.cos θ := by linarith
  have h1pc : 0 < 1 + Real.cos θ := by linarith
  have hS_pos : 0 < S := div_pos hγ h1mc
  have hD_pos : 0 < D := div_pos hω hsin_pos
  have hq_eq : q = (ω / γ) * ((1 - Real.cos θ) / Real.sin θ) := by
    dsimp only [q, D, S]
    field_simp [ne_of_gt hγ, ne_of_gt h1mc, ne_of_gt hsin_pos]
  have hq_pos : 0 < q := div_pos hD_pos hS_pos
  have hq_lt1 : q < 1 := hq_eq ▸ hq_lt
  have hD_lt_S : D < S := (div_lt_one hS_pos).mp hq_lt1
  have hkp : 0 < kp := by dsimp only [kp]; linarith
  have hkm : 0 < km := by dsimp only [km]; linarith
  have hsum : (kp + km) * (1 - Real.cos θ) = γ := by
    dsimp only [kp, km, S]; field_simp [ne_of_gt h1mc]; ring
  have hdiff : (kp - km) * Real.sin θ = ω := by
    dsimp only [kp, km, D]; field_simp [ne_of_gt hsin_pos]; ring
  have hbase : 2 * D * q = (ω ^ 2 / γ) * (2 / (1 + Real.cos θ)) := by
    have hsin2 : Real.sin θ ^ 2 = (1 - Real.cos θ) * (1 + Real.cos θ) := by
      linarith [Real.sin_sq_add_cos_sq θ]
    dsimp only [q, D, S]
    have h1 : 2 * (ω / Real.sin θ) * ((ω / Real.sin θ) / (γ / (1 - Real.cos θ))) =
        2 * ω ^ 2 * (1 - Real.cos θ) / (γ * Real.sin θ ^ 2) := by
      field_simp [ne_of_gt hsin_pos, ne_of_gt hγ, ne_of_gt h1mc]
    rw [h1, hsin2]
    field_simp [ne_of_gt hγ, ne_of_gt h1mc, ne_of_gt h1pc]
  have hkp_sub_km : kp - km = D := by dsimp only [kp, km]; ring
  have hkp_add_km : kp + km = S := by dsimp only [kp, km]; ring
  have hlow : (ω ^ 2 / γ) * (2 / (1 + Real.cos θ)) ≤ (kp - km) * Real.log (kp / km) := by
    have hquad := log_ineq_quad hkp hkm
    rw [hkp_sub_km, hkp_add_km] at hquad
    rw [hkp_sub_km, ← hbase]
    have h2 : 2 * D ^ 2 / S = 2 * D * q := by dsimp only [q]; ring
    linarith
  have hhigh : (kp - km) * Real.log (kp / km) ≤
      (ω ^ 2 / γ) * (2 / (1 + Real.cos θ)) * (1 / (1 - q)) := by
    have hratio : kp / km = (1 + q) / (1 - q) := by
      dsimp only [kp, km, q]
      field_simp [ne_of_gt hS_pos, show S - D ≠ 0 by linarith, show 1 - D / S ≠ 0 by
        have := ne_of_gt (sub_pos.mpr hq_lt1); exact this]
    have hlog_le : Real.log ((1 + q) / (1 - q)) ≤ 2 * q / (1 - q) := by
      have hpos : 0 < (1 + q) / (1 - q) := div_pos (by linarith) (by linarith)
      have h := Real.log_le_sub_one_of_pos hpos
      have heq : (1 + q) / (1 - q) - 1 = 2 * q / (1 - q) := by
        field_simp [show 1 - q ≠ 0 by linarith]; ring
      linarith
    rw [hkp_sub_km, hratio, ← hbase]
    have hmul := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hD_pos)
    have hrhs : D * (2 * q / (1 - q)) = 2 * D * q * (1 / (1 - q)) := by ring
    linarith
  exact ⟨hkp, hkm, hq_pos, hq_lt1, hsum, hdiff, hlow, hhigh⟩

/-- Quantitative trig small-angle bounds: for `0 < θ ≤ π / 2`,
`1 - cos θ ≤ θ² / 2` and `sin θ ≥ (2 / π) * θ`, so `(1 - cos θ) / sin θ ≤ (π / 4) * θ`. -/
private lemma small_angle_bounds {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ Real.pi / 2) :
    1 - Real.cos θ ≤ θ ^ 2 / 2 ∧
    (2 / Real.pi) * θ ≤ Real.sin θ ∧
    (1 - Real.cos θ) / Real.sin θ ≤ (Real.pi / 4) * θ := by
  have h1mc : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
    have hhalf : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at h
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hsin_le : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by linarith)
    have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by nlinarith
    nlinarith [hhalf, hsq]
  have hsin_ge : (2 / Real.pi) * θ ≤ Real.sin θ := by
    have h := Real.mul_le_sin (le_of_lt hθ0) hθ1
    linarith
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hdiv : (1 - Real.cos θ) / Real.sin θ ≤ (Real.pi / 4) * θ := by
    rw [div_le_iff₀ hsin_pos]
    have hmul := mul_le_mul_of_nonneg_left hsin_ge (show (0 : ℝ) ≤ (Real.pi / 4) * θ by positivity)
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hrhs : (Real.pi / 4) * θ * ((2 / Real.pi) * θ) = θ ^ 2 / 2 := by
      field_simp [hpi]; ring
    linarith
  exact ⟨h1mc, hsin_ge, hdiv⟩

/-- First-harmonic resolvent lower bound: if a chain `M` has zero-mean orthogonal modes `uc, us`
satisfying `L uc = -γ uc - ω us`, `L us = ω uc - γ us`, `L* uc = -γ uc + ω us`,
`L* us = -ω uc - γ us`, `innerPi M uc us = 0`, `innerPi M us us > 0`, and `innerPi M f uc = 0`,
then for any resolvent `z` of `(M, ω, f)`, `psdOf M f z ≥ (innerPi M f us)² / (γ * innerPi M us us)`. -/
private lemma psd_ge_first_harmonic_proj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : FiniteMarkovChain ι) {ω γ : ℝ} (hω : 0 < ω) (hγ : 0 < γ)
    (uc us f : ι → ℝ) (z : ι → ℝ × ℝ) (hz : IsResolvent M ω f z)
    (hLuc : ∀ i, gen M uc i = -γ * uc i - ω * us i)
    (hLus : ∀ i, gen M us i = ω * uc i - γ * us i)
    (hLadj_uc : ∀ w, innerPi M (gen M w) uc = innerPi M w (fun i => -γ * uc i + ω * us i))
    (hLadj_us : ∀ w, innerPi M (gen M w) us = innerPi M w (fun i => -ω * uc i - γ * us i))
    (horth : innerPi M uc us = 0)
    (hfuc : innerPi M f uc = 0)
    (hnorm_pos : 0 < normSqPi M us) :
    (innerPi M f us) ^ 2 / (γ * normSqPi M us) ≤ psdOf M f z := by
  let α : ℝ := innerPi M f us / normSqPi M us
  let f1 : ι → ℝ := fun i => α * us i
  let r : ι → ℝ := fun i => f i - f1 i
  let d : ℝ := γ ^ 2 + 4 * ω ^ 2
  have hd_pos : 0 < d := by positivity
  let c1 : ℝ := (α / 2) * (1 / γ + γ / d)
  let c2 : ℝ := (α / 2) * (2 * ω / d)
  let c3 : ℝ := (α / 2) * (-2 * ω / d)
  let c4 : ℝ := (α / 2) * (-1 / γ + γ / d)
  let z1 : ι → ℝ × ℝ := fun i => (c1 * us i + c2 * uc i, c3 * us i + c4 * uc i)
  have hz1 : IsResolvent M ω f1 z1 := by
    have hγne : γ ≠ 0 := ne_of_gt hγ
    have hdne : d ≠ 0 := ne_of_gt hd_pos
    constructor
    · intro i
      have h1 : gen M (fun j => (z1 j).1) i = c1 * gen M us i + c2 * gen M uc i := by
        simp only [z1]
        rw [congr_fun (gen_add M _ _) i, congr_fun (gen_smul M c1 us) i,
          congr_fun (gen_smul M c2 uc) i]
      rw [h1, hLus i, hLuc i]
      simp only [z1, f1, c1, c2, c3, c4, d]
      field_simp [hγne, hdne]; ring
    · intro i
      have h2 : gen M (fun j => (z1 j).2) i = c3 * gen M us i + c4 * gen M uc i := by
        simp only [z1]
        rw [congr_fun (gen_add M _ _) i, congr_fun (gen_smul M c3 us) i,
          congr_fun (gen_smul M c4 uc) i]
      rw [h2, hLus i, hLuc i]
      simp only [z1, c1, c2, c3, c4, d]
      field_simp [hγne, hdne]; ring
  let zr : ι → ℝ × ℝ := fun i => ((z i).1 - (z1 i).1, (z i).2 - (z1 i).2)
  have hzr : IsResolvent M ω r zr := by
    constructor
    · intro i
      have h1 := congr_fun (gen_sub M (fun j => (z j).1) (fun j => (z1 j).1)) i
      change gen M (fun j => (z j).1 - (z1 j).1) i = _
      rw [h1, hz.1 i, hz1.1 i]; dsimp only [zr, r]; ring
    · intro i
      have h2 := congr_fun (gen_sub M (fun j => (z j).2) (fun j => (z1 j).2)) i
      change gen M (fun j => (z j).2 - (z1 j).2) i = _
      rw [h2, hz.2 i, hz1.2 i]; dsimp only [zr]; ring
  have hruc : innerPi M r uc = 0 := by
    dsimp only [r, f1]
    rw [innerPi_sub_left, innerPi_smul_left, hfuc, innerPi_symm M us uc, horth]
    ring
  have hrus : innerPi M r us = 0 := by
    dsimp only [r, f1]
    rw [innerPi_sub_left, innerPi_smul_left]
    dsimp only [α, normSqPi]
    have hne : innerPi M us us ≠ 0 := ne_of_gt hnorm_pos
    field_simp [hne]; ring
  -- Show zr is orthogonal to uc and us via the 4×4 adjoint system.
  let a1 := innerPi M (fun i => (zr i).1) us
  let a2 := innerPi M (fun i => (zr i).1) uc
  let b1 := innerPi M (fun i => (zr i).2) us
  let b2 := innerPi M (fun i => (zr i).2) uc
  have heq1 : -ω * a2 - γ * a1 = -ω * b1 := by
    have hL := hLadj_us (fun i => (zr i).1)
    have hR : innerPi M (gen M (fun i => (zr i).1)) us = -ω * b1 - innerPi M r us := by
      have hfg : gen M (fun i => (zr i).1) = fun i => (-ω) * (zr i).2 - r i := funext hzr.1
      rw [hfg, innerPi_sub_left, innerPi_smul_left]
    have hLs : innerPi M (fun i => (zr i).1) (fun i => -ω * uc i - γ * us i) = -ω * a2 - γ * a1 := by
      rw [innerPi_sub_right, innerPi_smul_right, innerPi_smul_right]
    linarith [hL, hR, hLs, hrus]
  have heq2 : -γ * a2 + ω * a1 = -ω * b2 := by
    have hL := hLadj_uc (fun i => (zr i).1)
    have hR : innerPi M (gen M (fun i => (zr i).1)) uc = -ω * b2 - innerPi M r uc := by
      have hfg : gen M (fun i => (zr i).1) = fun i => (-ω) * (zr i).2 - r i := funext hzr.1
      rw [hfg, innerPi_sub_left, innerPi_smul_left]
    have hLs : innerPi M (fun i => (zr i).1) (fun i => -γ * uc i + ω * us i) = -γ * a2 + ω * a1 := by
      rw [innerPi_add_right, innerPi_smul_right, innerPi_smul_right]
    linarith [hL, hR, hLs, hruc]
  have heq3 : -ω * b2 - γ * b1 = ω * a1 := by
    have hL := hLadj_us (fun i => (zr i).2)
    have hR : innerPi M (gen M (fun i => (zr i).2)) us = ω * a1 := by
      have hfg : gen M (fun i => (zr i).2) = fun i => ω * (zr i).1 := funext hzr.2
      rw [hfg, innerPi_smul_left]
    have hLs : innerPi M (fun i => (zr i).2) (fun i => -ω * uc i - γ * us i) = -ω * b2 - γ * b1 := by
      rw [innerPi_sub_right, innerPi_smul_right, innerPi_smul_right]
    linarith [hL, hR, hLs]
  have heq4 : -γ * b2 + ω * b1 = ω * a2 := by
    have hL := hLadj_uc (fun i => (zr i).2)
    have hR : innerPi M (gen M (fun i => (zr i).2)) uc = ω * a2 := by
      have hfg : gen M (fun i => (zr i).2) = fun i => ω * (zr i).1 := funext hzr.2
      rw [hfg, innerPi_smul_left]
    have hLs : innerPi M (fun i => (zr i).2) (fun i => -γ * uc i + ω * us i) = -γ * b2 + ω * b1 := by
      rw [innerPi_add_right, innerPi_smul_right, innerPi_smul_right]
    linarith [hL, hR, hLs]
  have ha1_zero : a1 = 0 := by
    have hm1 := congrArg (a1 * ·) heq1
    have hm2 := congrArg (a2 * ·) heq2
    have hm3 := congrArg (b1 * ·) heq3
    have hm4 := congrArg (b2 * ·) heq4
    have hsum : γ * (a1 ^ 2 + a2 ^ 2 + b1 ^ 2 + b2 ^ 2) = 0 := by linarith
    have hsq : a1 ^ 2 + a2 ^ 2 + b1 ^ 2 + b2 ^ 2 = 0 := (mul_eq_zero.mp hsum).resolve_left (ne_of_gt hγ)
    nlinarith [sq_nonneg a1, sq_nonneg a2, sq_nonneg b1, sq_nonneg b2]
  have hcross1 : innerPi M f1 (fun i => (zr i).1) = 0 := by
    dsimp only [f1]; rw [innerPi_smul_left, innerPi_symm]
    change α * a1 = 0; rw [ha1_zero, mul_zero]
  have hcross2 : innerPi M r (fun i => (z1 i).1) = 0 := by
    dsimp only [z1]
    rw [innerPi_add_right, innerPi_smul_right, innerPi_smul_right, hrus, hruc]
    ring
  have hzr_nonneg : 0 ≤ innerPi M r (fun i => (zr i).1) := by
    have hdir : dirichletPair M zr = innerPi M r (fun i => (zr i).1) := by
      unfold dirichletPair
      rw [dirichlet_eq_neg_inner, dirichlet_eq_neg_inner]
      have h1 : innerPi M (fun i => (zr i).1) (gen M (fun i => (zr i).1)) =
          -ω * innerPi M (fun i => (zr i).1) (fun i => (zr i).2) - innerPi M (fun i => (zr i).1) r := by
        have hfg : gen M (fun i => (zr i).1) = fun i => (-ω) * (zr i).2 - r i := funext hzr.1
        rw [hfg, innerPi_sub_right, innerPi_smul_right]
      have h2 : innerPi M (fun i => (zr i).2) (gen M (fun i => (zr i).2)) =
          ω * innerPi M (fun i => (zr i).2) (fun i => (zr i).1) := by
        have hfg : gen M (fun i => (zr i).2) = fun i => ω * (zr i).1 := funext hzr.2
        rw [hfg, innerPi_smul_right]
      rw [h1, h2, innerPi_symm M (fun i => (zr i).2) (fun i => (zr i).1),
        innerPi_symm M (fun i => (zr i).1) r]
      ring
    rw [← hdir]
    exact dirichletPair_nonneg M zr
  have hpsd_split : psdOf M f z = 2 * innerPi M f1 (fun i => (z1 i).1) + 2 * innerPi M r (fun i => (zr i).1) := by
    have hf_eq : f = fun i => f1 i + r i := by funext i; dsimp only [r]; ring
    have hz_eq : (fun i => (z i).1) = fun i => (z1 i).1 + (zr i).1 := by
      funext i; dsimp only [zr]; ring
    have hpsd : psdOf M f z = 2 * innerPi M f (fun i => (z i).1) := by
      unfold psdOf innerPi; congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    have hsplit1 : innerPi M f1 (fun i => (z i).1) =
        innerPi M f1 (fun i => (z1 i).1) + innerPi M f1 (fun i => (zr i).1) := by
      rw [hz_eq]; exact innerPi_add_right M f1 (fun i => (z1 i).1) (fun i => (zr i).1)
    have hsplit2 : innerPi M r (fun i => (z i).1) =
        innerPi M r (fun i => (z1 i).1) + innerPi M r (fun i => (zr i).1) := by
      rw [hz_eq]; exact innerPi_add_right M r (fun i => (z1 i).1) (fun i => (zr i).1)
    rw [hpsd, hf_eq, innerPi_add_left, hsplit1, hsplit2, hcross1, hcross2]
    ring
  have hmain : (innerPi M f us) ^ 2 / (γ * normSqPi M us) ≤ 2 * innerPi M f1 (fun i => (z1 i).1) := by
    have hval : 2 * innerPi M f1 (fun i => (z1 i).1) =
        2 * α * c1 * normSqPi M us := by
      dsimp only [f1, z1, normSqPi]
      rw [innerPi_smul_left, innerPi_add_right, innerPi_smul_right, innerPi_smul_right,
        innerPi_symm M us uc, horth]
      ring
    rw [hval]
    have hterm : 2 * α * c1 * normSqPi M us =
        (innerPi M f us) ^ 2 / (γ * normSqPi M us) +
        (innerPi M f us) ^ 2 * γ / (d * normSqPi M us) := by
      dsimp only [c1, α]
      have hne : normSqPi M us ≠ 0 := ne_of_gt hnorm_pos
      have hγne : γ ≠ 0 := ne_of_gt hγ
      have hdne : d ≠ 0 := ne_of_gt hd_pos
      field_simp [hne, hγne, hdne]
    rw [hterm]
    have hnonneg : 0 ≤ (innerPi M f us) ^ 2 * γ / (d * normSqPi M us) := by positivity
    linarith
  linarith

/-- Telescoping sine sum on the half-ring `0 ≤ j < 2m` with `θ = π / (2m)`:
`∑_{j=0}^{2m-1} sin(θ (j + 1/2)) = 1 / sin(θ / 2)`. -/
private lemma half_ring_sin_sum (m : ℕ) (hm : 1 ≤ m) :
    let θ := 2 * Real.pi / (4 * m : ℝ)
    ∑ j ∈ Finset.range (2 * m), Real.sin (θ * ((j : ℝ) + 1 / 2)) = 1 / Real.sin (θ / 2) := by
  intro θ
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθ_lt : θ / 2 < Real.pi := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp only [θ]
    have : 2 * Real.pi / (4 * (m : ℝ)) / 2 ≤ Real.pi / 4 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
    linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by positivity) hθ_lt
  have htele : ∀ n : ℕ,
      2 * Real.sin (θ / 2) * ∑ j ∈ Finset.range n, Real.sin (θ * ((j : ℝ) + 1 / 2)) =
      1 - Real.cos (θ * (n : ℝ)) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hprod : 2 * Real.sin (θ / 2) * Real.sin (θ * ((k : ℝ) + 1 / 2)) =
          Real.cos (θ * (k : ℝ)) - Real.cos (θ * ((k + 1 : ℕ) : ℝ)) := by
        have h1 : θ * (k : ℝ) = θ * ((k : ℝ) + 1 / 2) - θ / 2 := by ring
        have h2 : θ * ((k + 1 : ℕ) : ℝ) = θ * ((k : ℝ) + 1 / 2) + θ / 2 := by push_cast; ring
        rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
      linarith
  have h2m := htele (2 * m)
  have harg : θ * ((2 * m : ℕ) : ℝ) = Real.pi := by
    dsimp only [θ]; push_cast; field_simp [ne_of_gt hm_pos]; ring
  rw [harg, Real.cos_pi] at h2m
  have hne : Real.sin (θ / 2) ≠ 0 := ne_of_gt hsin_pos
  rw [eq_div_iff hne]
  linarith

/-- Helper adjoint action of `biasedRing` on `uc, us`: `L*` simply flips the sign of `ω`. -/
private lemma biasedRing_adj_cos_sin (N : ℕ) (hN : 3 ≤ N) (kp km : ℝ)
    (hkp : 0 < kp) (hkm : 0 < km) (φ : ℝ) :
    let M := biasedRing N hN kp km hkp hkm
    let θ := 2 * Real.pi / (N : ℝ)
    let γ := (kp + km) * (1 - Real.cos θ)
    let ω := (kp - km) * Real.sin θ
    let uc : Fin N → ℝ := fun j => Real.cos (θ * (j.val : ℝ) + φ)
    let us : Fin N → ℝ := fun j => Real.sin (θ * (j.val : ℝ) + φ)
    (∀ w, innerPi M (gen M w) uc = innerPi M w (fun j => -γ * uc j + ω * us j)) ∧
    (∀ w, innerPi M (gen M w) us = innerPi M w (fun j => -ω * uc j - γ * us j)) := by
  intro M θ γ ω uc us
  have hN0 : 0 < N := by omega
  let eNext : Fin N ≃ Fin N := ⟨ringNext hN0, ringPrev hN0, ringPrev_next hN0, ringNext_prev hN0⟩
  let ePrev : Fin N ≃ Fin N := ⟨ringPrev hN0, ringNext hN0, ringNext_prev hN0, ringPrev_next hN0⟩
  have hadj_gen : ∀ w v : Fin N → ℝ,
      innerPi M (gen M w) v = innerPi M w (gen (biasedRing N hN km kp hkm hkp) v) := by
    intro w v
    unfold innerPi
    have hsplit : ∀ i : Fin N,
        M.pi i * gen M w i * v i =
        (1 / (N : ℝ)) * kp * w (ringNext hN0 i) * v i +
        (1 / (N : ℝ)) * km * w (ringPrev hN0 i) * v i -
        (1 / (N : ℝ)) * (kp + km) * w i * v i := fun i => by
      dsimp only [M]; rw [biasedRing_gen]; simp only [biasedRing]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin N, (1 / (N : ℝ)) * kp * w (ringNext hN0 i) * v i =
        ∑ i : Fin N, (1 / (N : ℝ)) * kp * w i * v (ringPrev hN0 i) := by
      rw [← Equiv.sum_comp ePrev]
      refine Finset.sum_congr rfl fun i _ => by simp [ePrev, ringNext_prev]
    have h2 : ∑ i : Fin N, (1 / (N : ℝ)) * km * w (ringPrev hN0 i) * v i =
        ∑ i : Fin N, (1 / (N : ℝ)) * km * w i * v (ringNext hN0 i) := by
      rw [← Equiv.sum_comp eNext]
      refine Finset.sum_congr rfl fun i _ => by simp [eNext, ringPrev_next]
    rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by
      dsimp only [M]; rw [biasedRing_gen]; simp only [biasedRing]; ring
  have hflip := biasedRing_gen_cos_sin N hN km kp hkm hkp φ
  constructor
  · intro w
    rw [hadj_gen w uc]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hflip.1 j]; dsimp only [γ, ω]; ring
  · intro w
    rw [hadj_gen w us]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hflip.2 j]; dsimp only [γ, ω]; ring

/-- Helper: `addSilentState` preserves adjoint action on zero-mean `extZero` modes with `-δ`. -/
private lemma addSilentState_adj_extZero {N : ℕ} (M : FiniteMarkovChain (Fin N))
    (p_act δ : ℝ) (hp0 : 0 < p_act) (hp1 : p_act < 1) (hδ : 0 < δ)
    (v adjv : Fin N → ℝ) (hv0 : expPi M v = 0)
    (hadj : ∀ w, innerPi M (gen M w) v = innerPi M w adjv) :
    ∀ w : Fin (N + 1) → ℝ,
      innerPi (addSilentState M p_act δ hp0 hp1 hδ)
        (gen (addSilentState M p_act δ hp0 hp1 hδ) w) (extZero v) =
      innerPi (addSilentState M p_act δ hp0 hp1 hδ) w
        (extZero (fun a => adjv a - δ * v a)) := by
  intro w
  let M' := addSilentState M p_act δ hp0 hp1 hδ
  have hL : innerPi M' (gen M' w) (extZero v) =
      p_act * innerPi M (gen M (fun a => w a.castSucc)) v +
      p_act * δ * (w (Fin.last N) * expPi M v - innerPi M (fun a => w a.castSucc) v) := by
    unfold innerPi extZero
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_last, mul_zero, add_zero, Fin.snoc_castSucc]
    have hterm : ∀ a : Fin N,
        M'.pi a.castSucc * gen M' w a.castSucc * v a =
        p_act * (M.pi a * gen M (fun b => w b.castSucc) a * v a) +
        p_act * δ * (w (Fin.last N) * (M.pi a * v a) - M.pi a * w a.castSucc * v a) := by
      intro a
      have hg : gen M' w a.castSucc =
          gen M (fun b => w b.castSucc) a + δ * (w (Fin.last N) - w a.castSucc) := by
        unfold gen M' addSilentState
        dsimp only
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
      rw [hg]
      simp only [M', addSilentState, Fin.snoc_castSucc]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  rw [hL, hadj, hv0, mul_zero, zero_sub]
  unfold innerPi extZero
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_last, mul_zero, add_zero, Fin.snoc_castSucc]
  rw [mul_neg, ← sub_eq_add_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hpi : (addSilentState M p_act δ hp0 hp1 hδ).pi a.castSucc = p_act * M.pi a := by
    simp [addSilentState]
  rw [hpi]; ring

/-- Elementary rational bound for small `η ∈ (0, 1/16]`:
`(1 + η) / (1 - η)² ≤ 1 + 16 η`. -/
private lemma one_add_div_one_sub_sq_le {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16) :
    (1 + η) * (1 / (1 - η)) * (1 / (1 - η)) ≤ 1 + 16 * η := by
  have h1m : 0 < 1 - η := by linarith
  have hne : 0 < (1 - η) ^ 2 := sq_pos_of_pos h1m
  have heq : (1 + η) * (1 / (1 - η)) * (1 / (1 - η)) = (1 + η) / (1 - η) ^ 2 := by
    field_simp [ne_of_gt h1m]
  rw [heq, div_le_iff₀ hne]
  have hpoly : (1 + 16 * η) * (1 - η) ^ 2 - (1 + η) = η * (13 - 31 * η + 16 * η ^ 2) := by ring
  have hge : 0 ≤ η * (13 - 31 * η + 16 * η ^ 2) :=
    mul_nonneg (le_of_lt hη0) (by nlinarith [sq_nonneg η, hη1])
  linarith

set_option maxHeartbeats 800000 in
/-- Public statement #9 (`thm_1_sharpness_and_cor_4_1_fixed_variance`, Theorem 1 sharpness &
Corollary 4.1). -/
theorem thm_1_sharpness_and_cor_4_1_fixed_variance_proof :
    ∀ (ω V ε M_peak : ℝ), 0 < ω → 0 < V → V ≤ 1 → 0 < ε →
      ∃ (N : ℕ) (M : FiniteMarkovChain (Fin N)) (f : Fin N → ℝ) (z : Fin N → ℝ × ℝ),
        IsIrreducible M ∧
        (∀ i, |f i| ≤ 1) ∧
        variance M f = V ∧
        IsResolvent M ω (centered M f) z ∧
        M_peak ≤ psdOf M (centered M f) z ∧
        entropyProd M / (ω ^ 2 * psdOf M (centered M f) z) ≤ Real.pi ^ 2 / 8 + ε := by
  intro ω V ε M_peak hω hV0 hV1 hε
  -- Choose target damping γ small enough that 8 V / (π² γ) ≥ M_peak.
  let γ_target : ℝ := min (ω / 2) (8 * V / (Real.pi ^ 2 * (max 1 M_peak)))
  have hγ_target_pos : 0 < γ_target := by
    refine lt_min (by positivity) ?_
    have : 0 < max 1 M_peak := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  -- Tolerance parameter η ∈ (0, 1/4) so that (1 + η) * (1 / (1 - η)) * (1 / (1 - η)) ≤ 1 + 8 ε / π².
  let τ_eps : ℝ := min 1 (8 * ε / Real.pi ^ 2)
  have hτ_pos : 0 < τ_eps := lt_min zero_lt_one (by positivity)
  let η : ℝ := τ_eps / 16
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 16 := by
    have : τ_eps ≤ 1 := min_le_left _ _
    dsimp only [η]; linarith
  -- Choose ring damping γ_ring and (if V < 1) silent decay δ = η * γ_ring so γ = γ_ring + δ ≤ γ_target.
  let γ_ring : ℝ := γ_target / (1 + η)
  have hγr_pos : 0 < γ_ring := div_pos hγ_target_pos (by linarith)
  -- Pick m ≥ 1 large enough so θ = π / (2m) satisfies θ² / 2 ≤ 2 η and (ω / γ_ring) * (π/4) * θ ≤ η.
  obtain ⟨m, hm_ge⟩ := exists_nat_gt (max 1 (max (Real.pi / (2 * Real.sqrt η))
    (Real.pi ^ 2 * ω / (8 * γ_ring * η))))
  have hm1 : 1 ≤ m := by
    have h1 : (1 : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm_ge
    exact_mod_cast le_of_lt h1
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  let N0 : ℕ := 4 * m
  have hN0_ge : 3 ≤ N0 := by omega
  let θ : ℝ := 2 * Real.pi / (N0 : ℝ)
  have hθ_eq : θ = Real.pi / (2 * m : ℝ) := by
    dsimp only [θ, N0]; push_cast; field_simp [ne_of_gt hm_pos]; ring
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθ_le : θ ≤ Real.pi / 2 := by
    rw [hθ_eq]
    have hm1r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  have hsmall := small_angle_bounds hθ_pos hθ_le
  have hθ_sq_le : θ ^ 2 / 2 ≤ 2 * η := by
    have hm_gt : Real.pi / (2 * Real.sqrt η) < m :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hm_ge
    have hθ_lt : θ < Real.sqrt η := by
      rw [hθ_eq, div_lt_iff₀ (by positivity)]
      have hsq_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη_pos
      have := (div_lt_iff₀ (by positivity)).mp hm_gt
      linarith
    have hsq := mul_lt_mul'' hθ_lt hθ_lt (le_of_lt hθ_pos) (le_of_lt hθ_pos)
    rw [Real.mul_self_sqrt (le_of_lt hη_pos)] at hsq
    nlinarith
  have hq_le_η : (ω / γ_ring) * ((1 - Real.cos θ) / Real.sin θ) ≤ η := by
    have hm_gt : Real.pi ^ 2 * ω / (8 * γ_ring * η) < m :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hm_ge
    have hθ_bound : (ω / γ_ring) * ((Real.pi / 4) * θ) < η := by
      rw [hθ_eq]
      have h1 : (ω / γ_ring) * ((Real.pi / 4) * (Real.pi / (2 * (m : ℝ)))) =
          Real.pi ^ 2 * ω / (8 * γ_ring * (m : ℝ)) := by ring
      rw [h1, div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ (by positivity)).mp hm_gt
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsmall.2.2 (div_nonneg (le_of_lt hω) (le_of_lt hγr_pos))
    linarith
  have hq_lt1 : (ω / γ_ring) * ((1 - Real.cos (2 * Real.pi / (4 * m : ℝ))) /
      Real.sin (2 * Real.pi / (4 * m : ℝ))) < 1 := by
    have hN0r : (N0 : ℝ) = 4 * (m : ℝ) := by exact_mod_cast (rfl : N0 = 4 * m)
    have : θ = 2 * Real.pi / (4 * m : ℝ) := by dsimp only [θ]; rw [hN0r]
    rw [← this]; linarith
  have hrates := biasedRing_rate_bounds hω hγr_pos m hm1 hq_lt1
  have hN0r : (N0 : ℝ) = 4 * (m : ℝ) := by exact_mod_cast (rfl : N0 = 4 * m)
  have hθ_eq' : 2 * Real.pi / (4 * m : ℝ) = θ := by dsimp only [θ]; rw [hN0r]
  set S := γ_ring / (1 - Real.cos θ)
  set D := ω / Real.sin θ
  set kp := (S + D) / 2
  set km := (S - D) / 2
  set q := D / S
  have hkp : 0 < kp := by simpa only [hθ_eq'] using hrates.1
  have hkm : 0 < km := by simpa only [hθ_eq'] using hrates.2.1
  have hq_pos : 0 < q := by simpa only [hθ_eq'] using hrates.2.2.1
  have hq_lt : q < 1 := by simpa only [hθ_eq'] using hrates.2.2.2.1
  have hγ_eq : (kp + km) * (1 - Real.cos θ) = γ_ring := by
    simpa only [hθ_eq'] using hrates.2.2.2.2.1
  have hω_eq : (kp - km) * Real.sin θ = ω := by
    simpa only [hθ_eq'] using hrates.2.2.2.2.2.1
  have hσ_high : (kp - km) * Real.log (kp / km) ≤
      (ω ^ 2 / γ_ring) * (2 / (1 + Real.cos θ)) * (1 / (1 - q)) := by
    simpa only [hθ_eq'] using hrates.2.2.2.2.2.2.2
  have hq_le_η' : q ≤ η := by
    have h1mc : 0 < 1 - Real.cos θ := by
      have : Real.sin θ > 0 := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos this]
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
    have hq_rw : q = (ω / γ_ring) * ((1 - Real.cos θ) / Real.sin θ) := by
      dsimp only [q, D, S]; field_simp [ne_of_gt hγr_pos, ne_of_gt h1mc, ne_of_gt hsin_pos]
    rw [hq_rw]; exact hq_le_η
  have hcos_ge : 1 - 2 * η ≤ Real.cos θ := by linarith [hsmall.1, hθ_sq_le]
  have hfac_bound : (1 + η) * (2 / (1 + Real.cos θ)) * (1 / (1 - q)) ≤ 1 + τ_eps := by
    have h1mη_pos : 0 < 1 - η := by linarith
    have h1mq_pos : 0 < 1 - q := by linarith
    have h1 : 2 / (1 + Real.cos θ) ≤ 1 / (1 - η) := by
      rw [div_le_div_iff₀ (by linarith) h1mη_pos]; linarith
    have h2 : 1 / (1 - q) ≤ 1 / (1 - η) := by
      rw [div_le_div_iff₀ h1mq_pos h1mη_pos]; linarith
    have h3 : (1 + η) * (2 / (1 + Real.cos θ)) * (1 / (1 - q)) ≤
        (1 + η) * (1 / (1 - η)) * (1 / (1 - η)) := by
      have h12 := mul_le_mul h1 h2 (div_nonneg zero_le_one (le_of_lt h1mq_pos))
        (div_nonneg zero_le_one (le_of_lt h1mη_pos))
      have hmul := mul_le_mul_of_nonneg_left h12 (show (0 : ℝ) ≤ 1 + η by linarith)
      linarith
    have h4 : (1 + η) * (1 / (1 - η)) * (1 / (1 - η)) ≤ 1 + 16 * η :=
      one_add_div_one_sub_sq_le hη_pos hη_le
    have h5 : 16 * η = τ_eps := by dsimp only [η]; ring
    linarith
  -- Construct the biased 4m-ring and binary sign readout f0(j) = +1 (j < 2m) else -1.
  let M0 := biasedRing N0 hN0_ge kp km hkp hkm
  let f0 : Fin N0 → ℝ := fun j => if j.val < 2 * m then 1 else -1
  let uc0 : Fin N0 → ℝ := fun j => Real.cos (θ * (j.val : ℝ) + θ / 2)
  let us0 : Fin N0 → ℝ := fun j => Real.sin (θ * (j.val : ℝ) + θ / 2)
  have htrig := ring4m_trig_sums m hm1 (θ / 2)
  have hM0_gen := biasedRing_gen_cos_sin N0 hN0_ge kp km hkp hkm (θ / 2)
  have hM0_adj := biasedRing_adj_cos_sin N0 hN0_ge kp km hkp hkm (θ / 2)
  have huc0_exp : expPi M0 uc0 = 0 := by
    unfold expPi; simp only [M0, biasedRing, ← Finset.mul_sum]; rw [htrig.1, mul_zero]
  have hus0_exp : expPi M0 us0 = 0 := by
    unfold expPi; simp only [M0, biasedRing, ← Finset.mul_sum]; rw [htrig.2.1, mul_zero]
  -- Reflect the whole ring via j ↦ 4m - 1 - j, preserving cosine and flipping sine and the sign readout.
  let revHalf : Fin N0 ≃ Fin N0 :=
    { toFun := fun j => ⟨(4 * m - 1 - j.val), by omega⟩
      invFun := fun j => ⟨(4 * m - 1 - j.val), by omega⟩
      left_inv := fun j => by apply Fin.ext; dsimp only; omega
      right_inv := fun j => by apply Fin.ext; dsimp only; omega }
  have hrev_ang : ∀ j : Fin N0,
      uc0 (revHalf j) = uc0 j ∧ us0 (revHalf j) = -us0 j ∧ f0 (revHalf j) = -f0 j := by
    intro j
    have hv : ((revHalf j).val : ℝ) = (N0 : ℝ) - 1 - (j.val : ℝ) := by
      have hjlt : j.val ≤ 4 * m - 1 := by omega
      change ((4 * m - 1 - j.val : ℕ) : ℝ) = _
      rw [Nat.cast_sub hjlt, Nat.cast_sub (by omega : 1 ≤ 4 * m)]
      push_cast; rw [hN0r]
    have hθN : θ * (N0 : ℝ) = 2 * Real.pi := by
      dsimp only [θ]; field_simp [show (N0 : ℝ) ≠ 0 by exact_mod_cast (by omega : N0 ≠ 0)]
    have harg : θ * ((revHalf j).val : ℝ) + θ / 2 = 2 * Real.pi - (θ * (j.val : ℝ) + θ / 2) := by
      rw [hv]; linarith
    refine ⟨?_, ?_, ?_⟩
    · simp only [uc0, harg, Real.cos_two_pi_sub]
    · simp only [us0, harg, Real.sin_two_pi_sub]
    · change (if 4 * m - 1 - j.val < 2 * m then (1 : ℝ) else -1) =
        -(if j.val < 2 * m then (1 : ℝ) else -1)
      have hjlt : j.val < 4 * m := j.isLt
      by_cases hj : j.val < 2 * m
      · have hrev : ¬ 4 * m - 1 - j.val < 2 * m := by omega
        simp only [hj, hrev, ↓reduceIte]
      · have hrev : 4 * m - 1 - j.val < 2 * m := by omega
        simp only [hj, hrev, ↓reduceIte]; norm_num
  have horth0 : innerPi M0 uc0 us0 = 0 := by
    unfold innerPi
    have hpull : ∀ j : Fin N0, M0.pi j * uc0 j * us0 j = (1 / (N0 : ℝ)) * (uc0 j * us0 j) :=
      fun _ => by simp only [M0, biasedRing]; ring
    simp_rw [hpull, ← Finset.mul_sum]
    have h := Equiv.sum_comp revHalf (fun j => uc0 j * us0 j)
    have hneg : ∀ j : Fin N0, uc0 (revHalf j) * us0 (revHalf j) = -(uc0 j * us0 j) := fun j => by
      rw [(hrev_ang j).1, (hrev_ang j).2.1]; ring
    simp_rw [hneg, Finset.sum_neg_distrib] at h
    have hsum : ∑ j : Fin N0, uc0 j * us0 j = 0 := by linarith
    rw [hsum, mul_zero]
  have hf0_exp : expPi M0 f0 = 0 := by
    unfold expPi
    simp only [M0, biasedRing, ← Finset.mul_sum]
    have h := Equiv.sum_comp revHalf f0
    simp_rw [fun j => (hrev_ang j).2.2, Finset.sum_neg_distrib] at h
    have hsum : ∑ j : Fin N0, f0 j = 0 := by linarith
    rw [hsum, mul_zero]
  have hf0_uc0 : innerPi M0 f0 uc0 = 0 := by
    unfold innerPi
    have hpull : ∀ j : Fin N0, M0.pi j * f0 j * uc0 j = (1 / (N0 : ℝ)) * (f0 j * uc0 j) :=
      fun _ => by simp only [M0, biasedRing]; ring
    simp_rw [hpull, ← Finset.mul_sum]
    have h := Equiv.sum_comp revHalf (fun j => f0 j * uc0 j)
    have hneg : ∀ j : Fin N0, f0 (revHalf j) * uc0 (revHalf j) = -(f0 j * uc0 j) := fun j => by
      rw [(hrev_ang j).2.2, (hrev_ang j).1]; ring
    simp_rw [hneg, Finset.sum_neg_distrib] at h
    have hsum : ∑ j : Fin N0, f0 j * uc0 j = 0 := by linarith
    rw [hsum, mul_zero]
  have hf0_var : variance M0 f0 = 1 := by
    unfold variance normSqPi innerPi centered
    simp only [hf0_exp, sub_zero]
    have h1 : ∀ j : Fin N0, M0.pi j * f0 j * f0 j = 1 / (N0 : ℝ) := fun j => by
      simp only [M0, biasedRing, f0]; split_ifs <;> ring
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [show (N0 : ℝ) ≠ 0 by exact_mod_cast (by omega : N0 ≠ 0)]
  have hus0_norm : normSqPi M0 us0 = 1 / 2 := by
    unfold normSqPi innerPi
    simp only [M0, biasedRing]
    have h1 : ∀ j : Fin N0, 1 / (N0 : ℝ) * us0 j * us0 j = (1 / (N0 : ℝ)) * (us0 j) ^ 2 := fun _ => by ring
    simp_rw [h1, ← Finset.mul_sum]
    rw [htrig.2.2.2, hN0r]
    field_simp [ne_of_gt hm_pos]; ring
  have hf0_us0_ge : 2 / Real.pi ≤ innerPi M0 f0 us0 := by
    have hsum_eq : ∑ j : Fin N0, f0 j * us0 j =
        2 * ∑ j ∈ Finset.range (2 * m), Real.sin (θ * ((j : ℝ) + 1 / 2)) := by
      have hpos_part : ∀ j : Fin N0, f0 j * us0 j =
          (if j.val < 2 * m then us0 j else 0) + (if ¬ j.val < 2 * m then -us0 j else 0) := fun j => by
        dsimp only [f0]; split_ifs <;> ring
      simp_rw [hpos_part, Finset.sum_add_distrib]
      have hsec : ∑ j : Fin N0, (if ¬ j.val < 2 * m then -us0 j else 0) =
          ∑ j : Fin N0, (if j.val < 2 * m then us0 j else 0) := by
        rw [← Equiv.sum_comp revHalf]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcond : (¬ (revHalf j).val < 2 * m) ↔ (j.val < 2 * m) := by
          dsimp only [revHalf, Equiv.coe_fn_mk]; have := j.isLt; omega
        rw [(hrev_ang j).2.1, neg_neg]
        by_cases hj : j.val < 2 * m
        · simp [hcond.mpr hj, hj]
        · simp [mt hcond.mp hj, hj]
      rw [hsec, ← two_mul]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun k => if k < 2 * m then Real.sin (θ * (k : ℝ) + θ / 2) else 0) N0]
      have hsplit : Finset.range N0 = Finset.range (2 * m) ∪ (Finset.range N0 \ Finset.range (2 * m)) := by
        symm; exact Finset.union_sdiff_of_subset (Finset.range_mono (by omega : 2 * m ≤ N0))
      rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
      have htail : ∑ x ∈ Finset.range N0 \ Finset.range (2 * m),
          (if x < 2 * m then Real.sin (θ * (x : ℝ) + θ / 2) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hx
        simp [hx.2]
      rw [htail, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      simp only [hk, ↓reduceIte]; congr 1; ring
    have htele := half_ring_sin_sum m hm1
    have hθ_eq_t : 2 * Real.pi / (4 * m : ℝ) = θ := hθ_eq'
    rw [hθ_eq_t] at htele
    have hinner : innerPi M0 f0 us0 = (2 / (N0 : ℝ)) / Real.sin (θ / 2) := by
      unfold innerPi
      simp only [M0, biasedRing]
      have h1 : ∀ j : Fin N0, 1 / (N0 : ℝ) * f0 j * us0 j = (1 / (N0 : ℝ)) * (f0 j * us0 j) :=
        fun _ => by ring
      simp_rw [h1, ← Finset.mul_sum, hsum_eq, htele]; ring
    rw [hinner]
    have hsin_le : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by linarith)
    have hsin_pos : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hge1 : (2 / (N0 : ℝ)) / (θ / 2) ≤ (2 / (N0 : ℝ)) / Real.sin (θ / 2) :=
      div_le_div_of_nonneg_left (by positivity) hsin_pos hsin_le
    have hval : (2 / (N0 : ℝ)) / (θ / 2) = 2 / Real.pi := by
      dsimp only [θ]
      field_simp [show (N0 : ℝ) ≠ 0 by exact_mod_cast (by omega : N0 ≠ 0), ne_of_gt Real.pi_pos]
    linarith
  have hM0_gen1 : ∀ j, gen M0 uc0 j = -γ_ring * uc0 j - ω * us0 j := fun j => by
    have h := hM0_gen.1 j; dsimp only at h; change gen M0 uc0 j = _ at h
    rw [hγ_eq, hω_eq] at h; exact h
  have hM0_gen2 : ∀ j, gen M0 us0 j = ω * uc0 j - γ_ring * us0 j := fun j => by
    have h := hM0_gen.2 j; dsimp only at h; change gen M0 us0 j = _ at h
    rw [hγ_eq, hω_eq] at h; exact h
  have hM0_adj1 : ∀ w, innerPi M0 (gen M0 w) uc0 = innerPi M0 w (fun j => -γ_ring * uc0 j + ω * us0 j) := fun w => by
    have h := hM0_adj.1 w; dsimp only at h; change innerPi M0 (gen M0 w) uc0 = _ at h
    rw [hγ_eq, hω_eq] at h; exact h
  have hM0_adj2 : ∀ w, innerPi M0 (gen M0 w) us0 = innerPi M0 w (fun j => -ω * uc0 j - γ_ring * us0 j) := fun w => by
    have h := hM0_adj.2 w; dsimp only at h; change innerPi M0 (gen M0 w) us0 = _ at h
    rw [hγ_eq, hω_eq] at h; exact h
  have h1pcos_pos : 0 < 1 + Real.cos θ := by linarith [hcos_ge]
  have h1mq_pos : 0 < 1 - q := by linarith [hq_lt]
  -- Split cases: V = 1 (pure 4m-ring) vs 0 < V < 1 (4m-ring + reversible silent state).
  by_cases hVeq : V = 1
  · subst hVeq
    obtain ⟨z0, hz0, _⟩ := resolvent_exists_unique M0 hω (centered M0 f0)
    have hcent : centered M0 f0 = f0 := by funext i; simp [centered, hf0_exp]
    have hz0' : IsResolvent M0 ω f0 z0 := hcent ▸ hz0
    have hpsd_ge := psd_ge_first_harmonic_proj M0 hω hγr_pos uc0 us0 f0 z0 hz0'
      hM0_gen1 hM0_gen2 hM0_adj1 hM0_adj2
      horth0 hf0_uc0 (by rw [hus0_norm]; norm_num)
    have hpsd_num : 8 / (Real.pi ^ 2 * γ_ring) ≤ psdOf M0 (centered M0 f0) z0 := by
      rw [hcent]
      have hsq : (2 / Real.pi) ^ 2 ≤ (innerPi M0 f0 us0) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hf0_us0_ge 2
      have h1 : (2 / Real.pi) ^ 2 / (γ_ring * (1 / 2)) ≤
          (innerPi M0 f0 us0) ^ 2 / (γ_ring * normSqPi M0 us0) := by
        rw [hus0_norm]
        exact div_le_div_of_nonneg_right hsq (by positivity)
      have h2 : (2 / Real.pi) ^ 2 / (γ_ring * (1 / 2)) = 8 / (Real.pi ^ 2 * γ_ring) := by
        field_simp [ne_of_gt Real.pi_pos, ne_of_gt hγr_pos]; ring
      linarith
    have hMpeak_le : M_peak ≤ psdOf M0 (centered M0 f0) z0 := by
      have hγ_le : γ_ring ≤ 8 * (1 : ℝ) / (Real.pi ^ 2 * max 1 M_peak) := by
        have h1 : γ_ring ≤ γ_target := div_le_self (le_of_lt hγ_target_pos) (by linarith)
        exact le_trans h1 (min_le_right _ _)
      have hmp : max 1 M_peak ≤ 8 / (Real.pi ^ 2 * γ_ring) := by
        have hmax_pos : 0 < max 1 M_peak := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        rw [le_div_iff₀ (by positivity)]
        have := (le_div_iff₀ (by positivity)).mp hγ_le
        linarith
      exact le_trans (le_max_right 1 M_peak) (le_trans hmp hpsd_num)
    have hratio_le : entropyProd M0 / (ω ^ 2 * psdOf M0 (centered M0 f0) z0) ≤
        Real.pi ^ 2 / 8 + ε := by
      have hσ_eq : entropyProd M0 = (kp - km) * Real.log (kp / km) :=
        biasedRing_entropyProd N0 hN0_ge kp km hkp hkm
      have hpsd_pos : 0 < psdOf M0 (centered M0 f0) z0 := lt_of_lt_of_le (by positivity) hpsd_num
      have hnum_nn : 0 ≤ (ω ^ 2 / γ_ring) * (2 / (1 + Real.cos θ)) * (1 / (1 - q)) :=
        mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg ω) (le_of_lt hγr_pos))
          (div_nonneg (by norm_num) (le_of_lt h1pcos_pos))) (div_nonneg zero_le_one (le_of_lt h1mq_pos))
      have h1 : entropyProd M0 / (ω ^ 2 * psdOf M0 (centered M0 f0) z0) ≤
          ((ω ^ 2 / γ_ring) * (2 / (1 + Real.cos θ)) * (1 / (1 - q))) /
          (ω ^ 2 * (8 / (Real.pi ^ 2 * γ_ring))) := by
        rw [hσ_eq]
        exact div_le_div₀ hnum_nn hσ_high (by positivity)
          (mul_le_mul_of_nonneg_left hpsd_num (sq_nonneg ω))
      have h2 : ((ω ^ 2 / γ_ring) * (2 / (1 + Real.cos θ)) * (1 / (1 - q))) /
          (ω ^ 2 * (8 / (Real.pi ^ 2 * γ_ring))) =
          (Real.pi ^ 2 / 8) * ((2 / (1 + Real.cos θ)) * (1 / (1 - q))) := by
        field_simp [ne_of_gt hω, ne_of_gt hγr_pos, ne_of_gt Real.pi_pos]
      have h3 : (2 / (1 + Real.cos θ)) * (1 / (1 - q)) ≤ 1 + τ_eps := by
        have hpos : 0 ≤ (2 / (1 + Real.cos θ)) * (1 / (1 - q)) :=
          mul_nonneg (div_nonneg (by norm_num) (le_of_lt h1pcos_pos)) (div_nonneg zero_le_one (le_of_lt h1mq_pos))
        have hle_mul : (2 / (1 + Real.cos θ)) * (1 / (1 - q)) ≤
            (1 + η) * ((2 / (1 + Real.cos θ)) * (1 / (1 - q))) :=
          le_mul_of_one_le_left hpos (le_add_of_nonneg_right (le_of_lt hη_pos))
        exact le_trans hle_mul (by rwa [mul_assoc] at hfac_bound)
      have h4 : (Real.pi ^ 2 / 8) * (1 + τ_eps) ≤ Real.pi ^ 2 / 8 + ε := by
        have hτ : τ_eps ≤ 8 * ε / Real.pi ^ 2 := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_left hτ (show (0 : ℝ) ≤ Real.pi ^ 2 / 8 by positivity)
        have heq : (Real.pi ^ 2 / 8) * (8 * ε / Real.pi ^ 2) = ε := by
          field_simp [ne_of_gt Real.pi_pos]
        linarith
      have h34 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ Real.pi ^ 2 / 8 by positivity)
      exact le_trans h1 (by rw [h2]; exact le_trans h34 h4)
    refine ⟨N0, M0, f0, z0, biasedRing_irreducible N0 hN0_ge kp km hkp hkm, ?_, hf0_var, hz0,
      hMpeak_le, hratio_le⟩
    intro i; dsimp only [f0]; split_ifs <;> norm_num
  · -- Case 0 < V < 1: couple M0 to a single silent state with p_act = V and δ = η * γ_ring.
    have hV_lt : V < 1 := lt_of_le_of_ne hV1 hVeq
    let δ : ℝ := η * γ_ring
    have hδ_pos : 0 < δ := mul_pos hη_pos hγr_pos
    let γ : ℝ := γ_ring + δ
    have hγ_eq_tot : γ = (1 + η) * γ_ring := by dsimp only [γ, δ]; ring
    have hγ_eq_target : γ = γ_target := by
      rw [hγ_eq_tot]; dsimp only [γ_ring]; field_simp [show (1 + η : ℝ) ≠ 0 by linarith]
    have hγ_pos : 0 < γ := by rw [hγ_eq_target]; exact hγ_target_pos
    let M1 := addSilentState M0 V δ hV0 hV_lt hδ_pos
    let f1 := extZero f0
    let uc1 := extZero uc0
    let us1 := extZero us0
    obtain ⟨z1, hz1, _⟩ := resolvent_exists_unique M1 hω (centered M1 f1)
    have hf1_exp : expPi M1 f1 = 0 := by
      rw [addSilentState_expPi_extZero, hf0_exp, mul_zero]
    have hcent1 : centered M1 f1 = f1 := by funext i; simp [centered, hf1_exp]
    have hz1' : IsResolvent M1 ω f1 z1 := hcent1 ▸ hz1
    have hf1_var : variance M1 f1 = V := by
      unfold variance normSqPi
      rw [hcent1, addSilentState_innerPi_extZero]
      have : innerPi M0 f0 f0 = 1 := by
        have := hf0_var; unfold variance normSqPi centered at this
        simpa [hf0_exp] using this
      rw [this, mul_one]
    have hM1_uc : ∀ i, gen M1 uc1 i = -γ * uc1 i - ω * us1 i := by
      intro i
      rw [addSilentState_gen_extZero M0 V δ hV0 hV_lt hδ_pos uc0 huc0_exp]
      refine Fin.lastCases ?_ ?_ i
      · simp [uc1, us1, extZero]
      · intro a
        simp only [uc1, us1, extZero, Fin.snoc_castSucc]
        rw [hM0_gen1 a]; dsimp only [γ]; ring
    have hM1_us : ∀ i, gen M1 us1 i = ω * uc1 i - γ * us1 i := by
      intro i
      rw [addSilentState_gen_extZero M0 V δ hV0 hV_lt hδ_pos us0 hus0_exp]
      refine Fin.lastCases ?_ ?_ i
      · simp [uc1, us1, extZero]
      · intro a
        simp only [uc1, us1, extZero, Fin.snoc_castSucc]
        rw [hM0_gen2 a]; dsimp only [γ]; ring
    have hM1_adj_uc : ∀ w, innerPi M1 (gen M1 w) uc1 = innerPi M1 w (fun i => -γ * uc1 i + ω * us1 i) := by
      intro w
      rw [addSilentState_adj_extZero M0 V δ hV0 hV_lt hδ_pos uc0
        (fun j => -γ_ring * uc0 j + ω * us0 j) huc0_exp hM0_adj1]
      congr 1; funext i
      refine Fin.lastCases (by simp [uc1, us1, extZero]) (fun a => by
        simp only [uc1, us1, extZero, Fin.snoc_castSucc]; dsimp only [γ]; ring) i
    have hM1_adj_us : ∀ w, innerPi M1 (gen M1 w) us1 = innerPi M1 w (fun i => -ω * uc1 i - γ * us1 i) := by
      intro w
      rw [addSilentState_adj_extZero M0 V δ hV0 hV_lt hδ_pos us0
        (fun j => -ω * uc0 j - γ_ring * us0 j) hus0_exp hM0_adj2]
      congr 1; funext i
      refine Fin.lastCases (by simp [uc1, us1, extZero]) (fun a => by
        simp only [uc1, us1, extZero, Fin.snoc_castSucc]; dsimp only [γ]; ring) i
    have horth1 : innerPi M1 uc1 us1 = 0 := by
      rw [addSilentState_innerPi_extZero, horth0, mul_zero]
    have hf1_uc1 : innerPi M1 f1 uc1 = 0 := by
      rw [addSilentState_innerPi_extZero, hf0_uc0, mul_zero]
    have hus1_norm : normSqPi M1 us1 = V / 2 := by
      unfold normSqPi; rw [addSilentState_innerPi_extZero]
      change V * normSqPi M0 us0 = V / 2; rw [hus0_norm]; ring
    have hf1_us1_ge : 2 * V / Real.pi ≤ innerPi M1 f1 us1 := by
      rw [addSilentState_innerPi_extZero]
      have hmul := mul_le_mul_of_nonneg_left hf0_us0_ge (le_of_lt hV0)
      have hL : V * (2 / Real.pi) = 2 * V / Real.pi := by ring
      linarith
    have hpsd_ge := psd_ge_first_harmonic_proj M1 hω hγ_pos uc1 us1 f1 z1 hz1'
      hM1_uc hM1_us hM1_adj_uc hM1_adj_us horth1 hf1_uc1 (by rw [hus1_norm]; positivity)
    have hpsd_num : 8 * V / (Real.pi ^ 2 * γ) ≤ psdOf M1 (centered M1 f1) z1 := by
      rw [hcent1]
      have hsq : (2 * V / Real.pi) ^ 2 ≤ (innerPi M1 f1 us1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hf1_us1_ge 2
      have h1 : (2 * V / Real.pi) ^ 2 / (γ * (V / 2)) ≤
          (innerPi M1 f1 us1) ^ 2 / (γ * normSqPi M1 us1) := by
        rw [hus1_norm]
        exact div_le_div_of_nonneg_right hsq (by positivity)
      have h2 : (2 * V / Real.pi) ^ 2 / (γ * (V / 2)) = 8 * V / (Real.pi ^ 2 * γ) := by
        field_simp [ne_of_gt Real.pi_pos, ne_of_gt hγ_pos, ne_of_gt hV0]; ring
      linarith
    have hMpeak_le : M_peak ≤ psdOf M1 (centered M1 f1) z1 := by
      have hγ_le : γ ≤ 8 * V / (Real.pi ^ 2 * max 1 M_peak) := by
        rw [hγ_eq_target]; exact min_le_right _ _
      have hmp : max 1 M_peak ≤ 8 * V / (Real.pi ^ 2 * γ) := by
        have hmax_pos : 0 < max 1 M_peak := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        rw [le_div_iff₀ (by positivity)]
        have := (le_div_iff₀ (by positivity)).mp hγ_le
        linarith
      exact le_trans (le_max_right 1 M_peak) (le_trans hmp hpsd_num)
    have hratio_le : entropyProd M1 / (ω ^ 2 * psdOf M1 (centered M1 f1) z1) ≤
        Real.pi ^ 2 / 8 + ε := by
      have hσ_eq : entropyProd M1 = V * ((kp - km) * Real.log (kp / km)) := by
        rw [addSilentState_entropyProd, biasedRing_entropyProd]
      have hσ_le : entropyProd M1 ≤
          V * ((ω ^ 2 / γ_ring) * (2 / (1 + Real.cos θ)) * (1 / (1 - q))) := by
        rw [hσ_eq]; exact mul_le_mul_of_nonneg_left hσ_high (le_of_lt hV0)
      have hnum_nn : 0 ≤ V * ((ω ^ 2 / γ_ring) * (2 / (1 + Real.cos θ)) * (1 / (1 - q))) :=
        mul_nonneg (le_of_lt hV0) (mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg ω) (le_of_lt hγr_pos))
          (div_nonneg (by norm_num) (le_of_lt h1pcos_pos))) (div_nonneg zero_le_one (le_of_lt h1mq_pos)))
      have h1 : entropyProd M1 / (ω ^ 2 * psdOf M1 (centered M1 f1) z1) ≤
          (V * ((ω ^ 2 / γ_ring) * (2 / (1 + Real.cos θ)) * (1 / (1 - q)))) /
          (ω ^ 2 * (8 * V / (Real.pi ^ 2 * γ))) :=
        div_le_div₀ hnum_nn hσ_le (by positivity)
          (mul_le_mul_of_nonneg_left hpsd_num (sq_nonneg ω))
      have h2 : (V * ((ω ^ 2 / γ_ring) * (2 / (1 + Real.cos θ)) * (1 / (1 - q)))) /
          (ω ^ 2 * (8 * V / (Real.pi ^ 2 * γ))) =
          (Real.pi ^ 2 / 8) * ((1 + η) * (2 / (1 + Real.cos θ)) * (1 / (1 - q))) := by
        rw [hγ_eq_tot]
        field_simp [ne_of_gt hω, ne_of_gt hγr_pos, ne_of_gt Real.pi_pos, ne_of_gt hV0]
      have h4 : (Real.pi ^ 2 / 8) * (1 + τ_eps) ≤ Real.pi ^ 2 / 8 + ε := by
        have hτ : τ_eps ≤ 8 * ε / Real.pi ^ 2 := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_left hτ (show (0 : ℝ) ≤ Real.pi ^ 2 / 8 by positivity)
        have heq : (Real.pi ^ 2 / 8) * (8 * ε / Real.pi ^ 2) = ε := by
          field_simp [ne_of_gt Real.pi_pos]
        linarith
      have h34 := mul_le_mul_of_nonneg_left hfac_bound (show (0 : ℝ) ≤ Real.pi ^ 2 / 8 by positivity)
      exact le_trans h1 (by rw [h2]; exact le_trans h34 h4)
    refine ⟨N0 + 1, M1, f1, z1, addSilentState_irreducible M0 V δ hV0 hV_lt hδ_pos, ?_, hf1_var,
      hz1, hMpeak_le, hratio_le⟩
    intro i
    refine Fin.lastCases (by simp [f1, extZero]) (fun a => by
      simp only [f1, extZero, Fin.snoc_castSucc, f0]; split_ifs <;> norm_num) i

end BiasedRing

end ClockPeak

namespace ClockPeak
open MeasureTheory Filter Set Topology
open scoped Matrix

/-! ## From graph irreducibility to an integrable covariance

No quantitative mixing rate is needed. Compare differences along
positive-rate paths and sum against the stationary law twice. -/
section Decay
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (M : FiniteMarkovChain ι)

theorem edgeCost {i j : ι} (hij : 0 < M.k i j) (u : ι → ℝ) :
    (u j - u i)^2 ≤ (4 / traffic M i j) * dirichlet M u := by
  have ht : 0 < traffic M i j :=
    add_pos_of_pos_of_nonneg (mul_pos (M.hpi_pos i) hij) (flow_nonneg M j i)
  let e := fun i j => traffic M i j * (u j - u i)^2
  have he (i j : ι) : 0 ≤ e i j := mul_nonneg (traffic_nonneg M i j) (sq_nonneg _)
  have h : e i j ≤ ∑ r, ∑ s, e r s := by
    apply le_trans (Finset.single_le_sum (f := e i) (fun s _ => he i s) (Finset.mem_univ j))
    exact Finset.single_le_sum (f := fun r => ∑ s, e r s)
      (fun r _ => Finset.sum_nonneg fun s _ => he r s) (Finset.mem_univ i)
  rw [div_mul_eq_mul_div, le_div_iff₀ ht, mul_comm, dirichlet]
  dsimp only [e] at h
  linarith

theorem pathCost (i j : ι) (hp : Relation.ReflTransGen (fun a b => 0 < M.k a b) i j) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ u : ι → ℝ, (u j - u i)^2 ≤ c * dirichlet M u := by
  induction hp with
  | refl => exact ⟨0, le_rfl, fun _ => by simp⟩
  | @tail b c _ hbc ih =>
    obtain ⟨K, hk, hb⟩ := ih
    have ht := traffic_nonneg M b c
    refine ⟨2 * (K + 4 / traffic M b c), by positivity, fun u => ?_⟩
    nlinarith only [hb u, edgeCost M hbc u, sq_nonneg (u c + u i - 2 * u b)]

theorem poincare (hir : IsIrreducible M) :
    ∃ K : ℝ, 0 < K ∧ ∀ u, expPi M u = 0 →
      normSqPi M u ≤ K * dirichlet M u := by
  choose c hc hu using fun i j => pathCost M i j (hir i j)
  let k := fun i => ∑ j, M.pi j * c i j
  have hk (i : ι) : 0 ≤ k i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (M.hpi_pos j).le (hc i j)
  have ht : 0 ≤ ∑ i, M.pi i * k i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (M.hpi_pos i).le (hk i)
  refine ⟨(∑ i, M.pi i * k i) + 1, by linarith, fun u hmean => ?_⟩
  have hsum (i : ι) : ∑ j, M.pi j * (u j - u i)^2 = normSqPi M u + (u i)^2 := by
    calc
      _ = ∑ j, (M.pi j * u j * u j - (M.pi j * u j) * (2 * u i) +
          M.pi j * (u i)^2) := Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by
        unfold expPi at hmean
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.sum_mul, hmean, M.hpi_sum, zero_mul, sub_zero, one_mul]
        rfl
  have hi (i : ι) : (u i)^2 ≤ k i * dirichlet M u := by
    have hi' := normSqPi_nonneg M u
    apply le_trans (b := normSqPi M u + (u i)^2) (by linarith)
    rw [← hsum, show k i = ∑ j, M.pi j * c i j from rfl, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu i j u) (M.hpi_pos j).le
  rw [add_mul, one_mul, Finset.sum_mul]
  apply le_add_of_le_of_nonneg _ (dirichlet_nonneg M u)
  unfold normSqPi innerPi
  apply Finset.sum_le_sum
  intro i _
  rw [mul_assoc, ← sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hi i) (M.hpi_pos i).le

theorem exponentialDecay (hir : IsIrreducible M) (f : ι → ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 ≤ t →
      |autocov M f t| ≤ variance M f * Real.exp (-r * t) := by
  obtain ⟨K, hk, hb⟩ := poincare M hir
  let r := K⁻¹
  have hr : 0 < r := inv_pos.mpr hk
  let g := centered M f
  have hg : expPi M g = 0 := by
    unfold g centered expPi
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, M.hpi_sum, one_mul, sub_self]
  let W (t : ℝ) := normSqPi M (semigroupApply M t g)
  let E (t : ℝ) := Real.exp (2*r*t) * W t
  have hant : Antitone E := by
    have hd (t : ℝ) : HasDerivAt E
        (Real.exp (2*r*t) * (2*r) * W t +
         Real.exp (2*r*t) * (-2 * dirichlet M (semigroupApply M t g))) t := by
      have he : HasDerivAt (fun s : ℝ => 2*r*s) (2*r) t := by
        simpa using (hasDerivAt_id' t).const_mul (2*r)
      exact he.exp.mul (hasDerivAt_normSqPi_semigroupApply M g t)
    apply antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt)
    intro t
    rw [(hd t).deriv]
    have h := hb (semigroupApply M t g) ((expPi_semigroupApply M t g).trans hg)
    have hle : r * W t ≤ dirichlet M (semigroupApply M t g) := by
      rw [show r = K⁻¹ from rfl, inv_mul_le_iff₀ hk]
      exact h
    linarith only [mul_le_mul_of_nonneg_left hle (Real.exp_pos (2*r*t)).le]
  refine ⟨r, hr, fun t ht => ?_⟩
  have he : Real.exp (2*r*t) * W t ≤ variance M f := by
    simpa [E, W, g, variance, semigroupApply_zero] using hant ht
  have hw : W t ≤ variance M f * Real.exp (-r*t)^2 := by
    rw [sq, ← Real.exp_add, show -r*t + -r*t = -(2*r*t) by ring, Real.exp_neg,
      ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact he
  have hv : 0 ≤ variance M f := normSqPi_nonneg M g
  have hs : (autocov M f t)^2 ≤ (variance M f * Real.exp (-r*t))^2 := by
    refine (innerPi_sq_le M g (semigroupApply M t g)).trans ?_
    rw [mul_pow, sq (variance M f), mul_assoc]
    exact mul_le_mul_of_nonneg_left hw hv
  have hnn := mul_nonneg hv (Real.exp_pos (-r*t)).le
  nlinarith only [hs, hnn, sq_abs (autocov M f t)]

theorem covarianceL1 (hir : IsIrreducible M) (f : ι → ℝ) :
    IntegrableOn (autocov M f) (Ioi 0) := by
  obtain ⟨r, hr, hb⟩ := exponentialDecay M hir f
  have hi := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0).const_mul (variance M f)
  refine hi.mono' (autocov_continuous M f).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs]
  exact hb t (le_of_lt ht)

theorem ordinary {ω : ℝ} (hω : 0 < ω) (f : ι → ℝ)
    (hi : IntegrableOn (autocov M f) (Ioi 0)) {z : ι → ℝ × ℝ}
    (hz : IsResolvent M ω (centered M f) z) :
    spectrum M f ω = psdOf M (centered M f) z := by
  apply tendsto_nhds_unique _ (abel_laplace_psd_tendsto M hω f hz)
  unfold spectrum
  apply Tendsto.const_mul
  apply tendsto_integral_filter_of_dominated_convergence (fun t => |autocov M f t|)
  · exact Eventually.of_forall fun ε =>
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (autocov_continuous M f)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have he : Real.exp (-ε * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt hε))
        (le_of_lt ht))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
      (mul_le_of_le_one_left (abs_nonneg _) he)
  · exact hi.abs
  · refine Eventually.of_forall fun t => ?_
    have he : ContinuousWithinAt
        (fun ε : ℝ => Real.exp (-ε * t) * autocov M f t * Real.cos (ω*t)) (Ioi 0) 0 :=
      (by fun_prop : Continuous (fun ε : ℝ =>
        Real.exp (-ε * t) * autocov M f t * Real.cos (ω*t))).continuousWithinAt
    simpa using he.tendsto

end Decay

theorem ordinaryBound {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : FiniteMarkovChain ι) (hir : IsIrreducible M) (f : ι → ℝ)
    (hf : ∀ i, |f i| ≤ 1) (ω : ℝ) (hω : 0 < ω) :
    IntegrableOn (autocov M f) (Set.Ioi 0) ∧
    0 ≤ spectrum M f ω ∧
    ω * spectrum M f ω / 2 ≤ (4 / Real.pi ^ 2) * (entropyProd M / ω) + C0 ∧
    (Real.pi ^ 2 / 8) * ω ^ 2 * (spectrum M f ω - 2 * C0 / ω) ≤ entropyProd M := by
  obtain ⟨z, hz, _⟩ := resolvent_exists_unique M hω (centered M f)
  obtain ⟨w, hw, _⟩ := resolvent_exists_unique M hω f
  have hi := covarianceL1 M hir f
  have hid := (resolvent_shift_and_dirichlet M hω f hw hz).2.2
  obtain ⟨hb, hc⟩ := thm_1_universal_psd_bound_proof M f hf ω hω z hz
  have he : ω * psdOf M (centered M f) z / 2 =
      spectralPeakOf M ω (centered M f) z := by
    unfold psdOf spectralPeakOf
    ring
  rw [ordinary M hω f hi hz, he]
  refine ⟨hi, ?_, hb, hc⟩
  rw [hid] at he
  apply nonneg_of_mul_nonneg_right _ hω
  linarith only [he, mul_nonneg hω.le (dirichletPair_nonneg M z)]

theorem lowerRatio {ω S σ ε : ℝ} (hω : 0 < ω) (hs : 0 < S) (hε : 0 < ε)
    (hlarge : Real.pi^2 * C0 / (4 * ω * ε) < S)
    (hb : (Real.pi^2 / 8) * ω^2 * (S - 2*C0/ω) ≤ σ) :
    Real.pi^2 / 8 - ε < σ / (ω^2 * S) := by
  apply (lt_div_iff₀ (by positivity : 0 < ω^2 * S)).mpr
  have he : (Real.pi^2 / 8) * ω^2 * (S - 2*C0/ω) =
      Real.pi^2 / 8 * ω^2 * S - Real.pi^2 * C0 * ω / 4 := by
    field_simp
    ring
  rw [he] at hb
  have hi := (div_lt_iff₀ (by positivity : 0 < 4 * ω * ε)).mp hlarge
  linarith only [hb, mul_lt_mul_of_pos_right hi hω]

end ClockPeak

@[expose] public section
namespace ClockPeak
open scoped BigOperators Matrix
open MeasureTheory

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
  obtain ⟨hmax, hroot, _, hc, hc'⟩ := constant_C0_properties_proof
  refine ⟨?_, hc, hc', fun M hi f hf => ordinaryBound M hi f hf ω hω, ?_⟩
  · obtain ⟨u, ⟨hu, he, _⟩, _⟩ := hroot
    refine ⟨⟨u, ⟨hu.1.le, hu.2.le⟩, he⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact hmax v hv
  intro V ε B hV hV' hε
  let T := Real.pi^2 * C0 / (4 * ω * ε)
  obtain ⟨N, M, f, z, hi, hf, hv, hz, hs, hu⟩ :=
    thm_1_sharpness_and_cor_4_1_fixed_variance_proof ω V (ε/2)
      (max B T + 1) hω hV hV' (half_pos hε)
  have hb := ordinaryBound M hi f hf ω hω
  rw [← ordinary M hω f hb.1 hz] at hs hu
  have ht : T < spectrum M f ω := by linarith only [hs, le_max_right B T]
  have hc0 : 0 < C0 := by linarith only [hc]
  have hs0 : 0 < spectrum M f ω := lt_trans (by unfold T; positivity) ht
  refine ⟨N, M, f, hi, hf, hv, hs0, by linarith only [hs, le_max_left B T], abs_lt.mpr ?_⟩
  have hl := lowerRatio hω hs0 hε ht hb.2.2.2
  constructor <;> linarith only [hl, hu, hε]

end ClockPeak
