/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ClockBounds.Defs.Core
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Foundations for Finite Stationary All-Even Markov Jump Chains (`§2.1`)

Proves `markov_basic_identities` plus reusable semigroup and generator lemmas
for both Lane A (`Theorem 1`, `Theorem 3`) and Lane B (`Theorem 2`, `Prop. 3.1`,
`Section 4`).
-/

@[expose] public section

namespace ClockBounds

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

lemma traffic_symm (i j : ι) : traffic M j i = traffic M i j :=
  add_comm _ _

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

lemma expPi_const (c : ℝ) : expPi M (fun _ => c) = c := by
  simp [expPi, ← Finset.sum_mul, M.hpi_sum]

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

lemma innerPi_genSym_symm (u v : ι → ℝ) :
    innerPi M u (genSym M v) = innerPi M v (genSym M u) := by
  have h1 : ∀ a b : ι → ℝ, innerPi M a (genSym M b) =
      -(1 / 4 : ℝ) * ∑ i : ι, ∑ j : ι, traffic M i j * (a j - a i) * (b j - b i) := by
    intro a b
    have hlhs : innerPi M a (genSym M b) =
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, traffic M i j * a i * (b j - b i) := by
      unfold innerPi genSym
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpi : M.pi i ≠ 0 := ne_of_gt (M.hpi_pos i)
      have : M.pi i * a i * (1 / (2 * M.pi i) * ∑ j : ι, traffic M i j * (b j - b i)) =
          (1 / 2 : ℝ) * (a i * ∑ j : ι, traffic M i j * (b j - b i)) := by
        field_simp [hpi]
      rw [this, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hswap : ∑ i : ι, ∑ j : ι, traffic M i j * a i * (b j - b i) =
        -(∑ i : ι, ∑ j : ι, traffic M i j * a j * (b j - b i)) := by
      rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [traffic_symm M j i]; ring
    have hcomb : ∑ i : ι, ∑ j : ι, traffic M i j * (a j - a i) * (b j - b i) =
        (∑ i : ι, ∑ j : ι, traffic M i j * a j * (b j - b i)) -
        (∑ i : ι, ∑ j : ι, traffic M i j * a i * (b j - b i)) := by
      simp_rw [show ∀ i j, traffic M i j * (a j - a i) * (b j - b i) =
        traffic M i j * a j * (b j - b i) - traffic M i j * a i * (b j - b i) by
        intro i j; ring]
      simp only [Finset.sum_sub_distrib]
    linarith
  rw [h1 u v, h1 v u]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma gen_eq_sym_add_skew (u : ι → ℝ) (i : ι) :
    gen M u i = genSym M u i + genSkew M u i := by
  unfold gen genSym genSkew traffic current flow
  have hpi : M.pi i ≠ 0 := ne_of_gt (M.hpi_pos i)
  rw [← mul_add, ← Finset.sum_add_distrib]
  have hsum : ∑ j : ι,
      ((M.pi i * M.k i j + M.pi j * M.k j i) * (u j - u i) +
       (M.pi i * M.k i j - M.pi j * M.k j i) * (u j - u i)) =
      (2 * M.pi i) * ∑ j : ι, M.k i j * (u j - u i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  field_simp [hpi]

/-! ### Quadratic Lower Bound on Entropy Production -/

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

lemma entropyProd_ge_quadratic :
    (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
      (if traffic M i j = 0 then 0 else 2 * (current M i j) ^ 2 / traffic M i j) ≤
    entropyProd M := by
  unfold entropyProd
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hb : traffic M i j = 0
  · obtain ⟨h1, h2⟩ := flow_eq_zero_of_traffic_eq_zero M hb
    simp [hb, current, h1, h2]
  · have hbpos : 0 < traffic M i j := lt_of_le_of_ne (traffic_nonneg M i j) (Ne.symm hb)
    obtain ⟨ha1, ha2⟩ := flow_pos_of_traffic_pos M hbpos
    simp only [hb, ite_false]
    exact log_ineq_quad ha1 ha2

lemma entropyProd_nonneg : 0 ≤ entropyProd M := by
  refine le_trans ?_ (entropyProd_ge_quadratic M)
  apply mul_nonneg (by norm_num)
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs with hb
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (traffic_nonneg M i j)

/-! ### Skew Pairing and Cauchy--Schwarz (`eq:skew`) -/

lemma skew_pairing_real (q u : ι → ℝ) :
    innerPi M q (genSkew M u) =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, current M i j * ((q i + q j) / 2) * (u j - u i) := by
  have h1 : innerPi M q (genSkew M u) =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, current M i j * q i * (u j - u i) := by
    unfold innerPi genSkew
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpi : M.pi i ≠ 0 := ne_of_gt (M.hpi_pos i)
    have : M.pi i * q i * (1 / (2 * M.pi i) * ∑ j : ι, current M i j * (u j - u i)) =
        (1 / 2 : ℝ) * (q i * ∑ j : ι, current M i j * (u j - u i)) := by
      field_simp [hpi]
    rw [this, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hswap : ∑ i : ι, ∑ j : ι, current M i j * q i * (u j - u i) =
      ∑ i : ι, ∑ j : ι, current M i j * q j * (u j - u i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [current_antisymm M j i]; ring
  rw [h1]
  have havg : ∑ i : ι, ∑ j : ι, current M i j * ((q i + q j) / 2) * (u j - u i) =
      (1 / 2 : ℝ) * ((∑ i : ι, ∑ j : ι, current M i j * q i * (u j - u i)) +
        (∑ i : ι, ∑ j : ι, current M i j * q j * (u j - u i))) := by
    simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  linarith

lemma skew_pairing_pair (q z : ι → ℝ × ℝ) :
    (∑ i : ι, M.pi i * dot2 (q i)
        (genSkew M (fun j => (z j).1) i, genSkew M (fun j => (z j).2) i)) =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, current M i j *
        dot2 ((1 / 2 : ℝ) • (q i + q j)) (z j - z i) := by
  have hsplit : (∑ i : ι, M.pi i * dot2 (q i)
        (genSkew M (fun j => (z j).1) i, genSkew M (fun j => (z j).2) i)) =
      innerPi M (fun i => (q i).1) (genSkew M (fun j => (z j).1)) +
      innerPi M (fun i => (q i).2) (genSkew M (fun j => (z j).2)) := by
    unfold innerPi dot2
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit, skew_pairing_real M (fun i => (q i).1) (fun j => (z j).1),
      skew_pairing_real M (fun i => (q i).2) (fun j => (z j).2)]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [dot2, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  ring

lemma dot2_sq_le (u v : ℝ × ℝ) : (dot2 u v) ^ 2 ≤ normSq2 u * normSq2 v := by
  unfold dot2 normSq2
  nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]

lemma skew_cauchy_schwarz (q z : ι → ℝ × ℝ) :
    |∑ i : ι, M.pi i * dot2 (q i)
        (genSkew M (fun j => (z j).1) i, genSkew M (fun j => (z j).2) i)| ≤
      Real.sqrt (entropyProd M) *
        Real.sqrt ((1 / 4 : ℝ) * ∑ i : ι, ∑ j : ι, traffic M i j *
          normSq2 ((1 / 2 : ℝ) • (q i + q j)) * normSq2 (z j - z i)) := by
  rw [skew_pairing_pair M q z]
  let a : ι × ι → ℝ := fun p =>
    if traffic M p.1 p.2 = 0 then 0 else current M p.1 p.2 / Real.sqrt (traffic M p.1 p.2)
  let b : ι × ι → ℝ := fun p =>
    (1 / 2 : ℝ) * Real.sqrt (traffic M p.1 p.2) *
      dot2 ((1 / 2 : ℝ) • (q p.1 + q p.2)) (z p.2 - z p.1)
  have hprod : (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, current M i j *
        dot2 ((1 / 2 : ℝ) • (q i + q j)) (z j - z i) = ∑ p : ι × ι, a p * b p := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [a, b]
    by_cases hb : traffic M i j = 0
    · obtain ⟨h1, h2⟩ := flow_eq_zero_of_traffic_eq_zero M hb
      simp [hb, current, h1, h2]
    · have hbpos : 0 < traffic M i j := lt_of_le_of_ne (traffic_nonneg M i j) (Ne.symm hb)
      have hsq : Real.sqrt (traffic M i j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hbpos)
      simp only [hb, ite_false]
      field_simp [hsq]
  rw [hprod]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι)) a b
  have ha_le : ∑ p : ι × ι, a p ^ 2 ≤ entropyProd M := by
    refine le_trans ?_ (entropyProd_ge_quadratic M)
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [a]
    by_cases hb : traffic M i j = 0
    · simp [hb]
    · have hbpos : 0 < traffic M i j := lt_of_le_of_ne (traffic_nonneg M i j) (Ne.symm hb)
      simp only [hb, ite_false, div_pow, Real.sq_sqrt (le_of_lt hbpos)]
      ring_nf; exact le_rfl
  have hb_le : ∑ p : ι × ι, b p ^ 2 ≤
      (1 / 4 : ℝ) * ∑ i : ι, ∑ j : ι, traffic M i j *
        normSq2 ((1 / 2 : ℝ) • (q i + q j)) * normSq2 (z j - z i) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [b]
    have htr := traffic_nonneg M i j
    have hsq : ((1 / 2 : ℝ) * Real.sqrt (traffic M i j) *
        dot2 ((1 / 2 : ℝ) • (q i + q j)) (z j - z i)) ^ 2 =
        (1 / 4 : ℝ) * traffic M i j * (dot2 ((1 / 2 : ℝ) • (q i + q j)) (z j - z i)) ^ 2 := by
      have := Real.sq_sqrt htr
      nlinarith
    rw [hsq]
    have h2d := dot2_sq_le ((1 / 2 : ℝ) • (q i + q j)) (z j - z i)
    have hfac : 0 ≤ (1 / 4 : ℝ) * traffic M i j := mul_nonneg (by norm_num) htr
    nlinarith
  have hRHS_nonneg : 0 ≤ (1 / 4 : ℝ) * ∑ i : ι, ∑ j : ι, traffic M i j *
      normSq2 ((1 / 2 : ℝ) • (q i + q j)) * normSq2 (z j - z i) := by
    apply mul_nonneg (by norm_num)
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    exact mul_nonneg (mul_nonneg (traffic_nonneg M i j) (by unfold normSq2; positivity))
      (by unfold normSq2; positivity)
  have hsq_le : (∑ p : ι × ι, a p * b p) ^ 2 ≤
      entropyProd M * ((1 / 4 : ℝ) * ∑ i : ι, ∑ j : ι, traffic M i j *
        normSq2 ((1 / 2 : ℝ) • (q i + q j)) * normSq2 (z j - z i)) := by
    refine le_trans hcs ?_
    exact mul_le_mul ha_le hb_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (entropyProd_nonneg M)
  rw [← Real.sqrt_mul (entropyProd_nonneg M), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq_le

/-! ### Resolvent Existence, Uniqueness, and Shift Invariance -/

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

/-! ### Semigroup `P_t = exp(t L)` Properties and Abel--Laplace Resolvent Identity -/

lemma semigroup_zero : semigroup M 0 = 1 := by
  simp [semigroup, NormedSpace.exp_zero]

lemma semigroup_add (s t : ℝ) : semigroup M (s + t) = semigroup M s * semigroup M t := by
  unfold semigroup
  rw [add_smul]
  exact Matrix.exp_add_of_commute (s • genMatrix M) (t • genMatrix M)
    (((Commute.refl (genMatrix M)).smul_left s).smul_right t)

lemma semigroupApply_zero (u : ι → ℝ) : semigroupApply M 0 u = u := by
  simp [semigroupApply, semigroup_zero]

lemma semigroupApply_add (s t : ℝ) (u : ι → ℝ) :
    semigroupApply M (s + t) u = semigroupApply M s (semigroupApply M t u) := by
  simp [semigroupApply, semigroup_add, Matrix.mulVec_mulVec]

lemma semigroupApply_linear_add (t : ℝ) (u v : ι → ℝ) :
    semigroupApply M t (fun i => u i + v i) =
      fun i => semigroupApply M t u i + semigroupApply M t v i := by
  change semigroup M t *ᵥ (u + v) = semigroup M t *ᵥ u + semigroup M t *ᵥ v
  exact Matrix.mulVec_add _ _ _

lemma semigroupApply_linear_smul (t c : ℝ) (u : ι → ℝ) :
    semigroupApply M t (fun i => c * u i) = fun i => c * semigroupApply M t u i := by
  have : (fun i => c * u i) = c • u := rfl
  rw [this, semigroupApply, Matrix.mulVec_smul]; rfl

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

lemma normSqPi_semigroupApply_antitone (u : ι → ℝ) {s t : ℝ} (hst : s ≤ t) :
    normSqPi M (semigroupApply M t u) ≤ normSqPi M (semigroupApply M s u) := by
  have hanti : Antitone (fun r : ℝ => normSqPi M (semigroupApply M r u)) := by
    apply antitone_of_deriv_nonpos
    · exact fun r => (hasDerivAt_normSqPi_semigroupApply M u r).differentiableAt
    · intro r
      rw [(hasDerivAt_normSqPi_semigroupApply M u r).deriv]
      linarith [dirichlet_nonneg M (semigroupApply M r u)]
  exact hanti hst

lemma normSqPi_semigroupApply_le (u : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    normSqPi M (semigroupApply M t u) ≤ normSqPi M u := by
  simpa [semigroupApply_zero] using normSqPi_semigroupApply_antitone M u ht

lemma continuous_semigroupApply (u : ι → ℝ) (i : ι) :
    Continuous (fun t : ℝ => semigroupApply M t u i) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_semigroupApply M u i t).continuousAt

lemma normSqPi_sub_semigroupApply_eq_two_integral_dirichlet (u : ι → ℝ) (T : ℝ) :
    normSqPi M u - normSqPi M (semigroupApply M T u) =
      2 * ∫ t in (0 : ℝ)..T, dirichlet M (semigroupApply M t u) := by
  have hcont : Continuous (fun t : ℝ => -2 * dirichlet M (semigroupApply M t u)) := by
    apply continuous_const.mul
    unfold dirichlet
    apply continuous_const.mul
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    refine continuous_const.mul (Continuous.pow ?_ 2)
    exact (continuous_semigroupApply M u j).sub (continuous_semigroupApply M u i)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_normSqPi_semigroupApply M u t) (hcont.intervalIntegrable 0 T)
  rw [semigroupApply_zero, intervalIntegral.integral_const_mul] at hftc
  linarith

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

/-- Public statement #1 (`markov_basic_identities`, Section 2.1). -/
theorem markov_basic_identities_proof :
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
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (psdOf M (centered M f) zg)))) := by
  refine ⟨fun u => ⟨dirichlet_eq_neg_inner M u, dirichlet_nonneg M u⟩,
          ⟨entropyProd_nonneg M, entropyProd_ge_quadratic M⟩,
          fun q z => ⟨skew_pairing_pair M q z, skew_cauchy_schwarz M q z⟩,
          fun ω f hω => ⟨resolvent_exists_unique M hω f, fun zf zg hzf hzg => ?_⟩⟩
  obtain ⟨_, hpeak, hD⟩ := resolvent_shift_and_dirichlet M hω f hzf hzg
  exact ⟨hpeak, hD, abel_laplace_psd_tendsto M hω f hzg⟩

end BasicAlgebra

end ClockBounds
