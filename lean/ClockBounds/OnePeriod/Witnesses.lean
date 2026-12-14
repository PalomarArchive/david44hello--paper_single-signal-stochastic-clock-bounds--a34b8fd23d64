/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ClockBounds.Defs.Core
import ClockBounds.Foundations.MarkovBasic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.UniformSpace.Compact

/-!
# Section 3 & Section 4.1(4): One-Period Witnesses, Clean-Cosine Asymptotics,
# Half-Window Projection Witness, and Clean-Sinusoid Variance Ceiling

Pure-Mathlib proofs of all four Lane B declarations from Section 3 and Section 4.1(4)
of *One Real Signal Reveals the Sharp Thermodynamic Cost of Stochastic Clocks*
1. `thm_2_one_period_witnesses_proof`: nonnegativity of `η, δ` and all three full-period witnesses.
2. `thm_2_clean_cosine_asymptotics_proof`: uniform-in-`V ∈ (0, 1/2]` asymptotic exactness `(2 - o(1)) V ω² / γ`.
3. `prop_3_1_half_window_witness_proof`: half-window past-lag projection witness + normal equations.
4. `clean_sinusoid_variance_ceiling_proof`: explicit finite-`Q` variance ceiling `V ≤ 1 / (2 α²)`.
-/

@[expose] public section

namespace ClockBounds

open scoped BigOperators Matrix RealInnerProductSpace
open MeasureTheory Filter

/-! ### Private Helpers: Compact Markov Pairing & Semigroup Extensions -/

section MarkovHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (M : FiniteMarkovChain ι)

private lemma w_hasDerivAt_const_mul_id (c t : ℝ) : HasDerivAt (fun x : ℝ => c * x) c t := by
  have h := (hasDerivAt_id t).const_mul c
  rwa [mul_one] at h

private lemma w_normSqPi_nonneg (u : ι → ℝ) : 0 ≤ normSqPi M u := by
  unfold normSqPi innerPi
  refine Finset.sum_nonneg fun i _ => ?_
  have : M.pi i * u i * u i = M.pi i * (u i) ^ 2 := by ring
  rw [this]; exact mul_nonneg (M.hpi_pos i).le (sq_nonneg _)

private lemma w_innerPi_cauchy_schwarz (u v : ι → ℝ) :
    (innerPi M u v) ^ 2 ≤ normSqPi M u * normSqPi M v := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i => Real.sqrt (M.pi i) * u i) (fun i => Real.sqrt (M.pi i) * v i)
  have hL : ∑ i : ι, (Real.sqrt (M.pi i) * u i) * (Real.sqrt (M.pi i) * v i) = innerPi M u v := by
    unfold innerPi
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsq := Real.mul_self_sqrt (M.hpi_pos i).le
    calc Real.sqrt (M.pi i) * u i * (Real.sqrt (M.pi i) * v i)
        = (Real.sqrt (M.pi i) * Real.sqrt (M.pi i)) * u i * v i := by ring
      _ = M.pi i * u i * v i := by rw [hsq]
  have hRu : ∑ i : ι, (Real.sqrt (M.pi i) * u i) ^ 2 = normSqPi M u := by
    unfold normSqPi innerPi
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt (M.hpi_pos i).le]; ring
  have hRv : ∑ i : ι, (Real.sqrt (M.pi i) * v i) ^ 2 = normSqPi M v := by
    unfold normSqPi innerPi
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt (M.hpi_pos i).le]; ring
  rw [hL, hRu, hRv] at hcs
  exact hcs

private lemma w_autocov_abs_le (f : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |autocov M f t| ≤ variance M f := by
  unfold autocov variance
  have h1 := w_innerPi_cauchy_schwarz M (centered M f) (semigroupApply M t (centered M f))
  have h2 := normSqPi_semigroupApply_le M (centered M f) ht
  have h3 : normSqPi M (centered M f) * normSqPi M (semigroupApply M t (centered M f)) ≤
      (normSqPi M (centered M f)) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left h2 (w_normSqPi_nonneg M _)
  have habs := Real.abs_le_sqrt (le_trans h1 h3)
  rwa [Real.sqrt_sq (w_normSqPi_nonneg M _)] at habs

private lemma w_semigroupApply_range {t : ℝ} (ht : 0 ≤ t) {u : ι → ℝ} {a b : ℝ}
    (hu : ∀ j, a ≤ u j ∧ u j ≤ b) (i : ι) :
    a ≤ semigroupApply M t u i ∧ semigroupApply M t u i ≤ b := by
  have hlo : a ≤ ∑ j : ι, semigroup M t i j * u j := by
    calc a = ∑ j : ι, semigroup M t i j * a := by
          rw [← Finset.sum_mul, semigroup_row_sum M t i, one_mul]
      _ ≤ ∑ j : ι, semigroup M t i j * u j :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hu j).1 (semigroup_entry_nonneg M ht i j)
  have hhi : ∑ j : ι, semigroup M t i j * u j ≤ b := by
    calc ∑ j : ι, semigroup M t i j * u j
        ≤ ∑ j : ι, semigroup M t i j * b :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hu j).2 (semigroup_entry_nonneg M ht i j)
      _ = b := by rw [← Finset.sum_mul, semigroup_row_sum M t i, one_mul]
  exact ⟨hlo, hhi⟩

private lemma w_innerPi_genSym_eq (u v : ι → ℝ) :
    innerPi M u (genSym M v) =
      -(1 / 4 : ℝ) * ∑ i : ι, ∑ j : ι, traffic M i j * (u j - u i) * (v j - v i) := by
  have h1 : innerPi M u (genSym M v) =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, traffic M i j * u i * (v j - v i) := by
    unfold innerPi genSym
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpi : M.pi i ≠ 0 := ne_of_gt (M.hpi_pos i)
    have hpull : M.pi i * u i * (1 / (2 * M.pi i) * ∑ j : ι, traffic M i j * (v j - v i)) =
        (1 / 2 : ℝ) * (u i * ∑ j : ι, traffic M i j * (v j - v i)) := by field_simp [hpi]
    rw [hpull, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i : ι, ∑ j : ι, traffic M i j * u j * (v j - v i) =
      -(∑ i : ι, ∑ j : ι, traffic M i j * u i * (v j - v i)) := by
    rw [← Finset.sum_neg_distrib]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by rw [traffic_symm M j i]; ring
  have h3 : ∑ i : ι, ∑ j : ι, traffic M i j * (u j - u i) * (v j - v i) =
      -2 * ∑ i : ι, ∑ j : ι, traffic M i j * u i * (v j - v i) := by
    have hident : ∀ i j, traffic M i j * (u j - u i) * (v j - v i) =
        traffic M i j * u j * (v j - v i) - traffic M i j * u i * (v j - v i) := fun _ _ => by ring
    simp_rw [hident, Finset.sum_sub_distrib]
    rw [h2]; ring
  rw [h1, h3]; ring

private lemma w_pair_sym_rotJ_zero (z : ι → ℝ × ℝ) :
    ∑ i : ι, M.pi i * dot2 (rotJ (z i))
      (genSym M (fun j => (z j).1) i, genSym M (fun j => (z j).2) i) = 0 := by
  have h1 : (∑ i : ι, M.pi i * dot2 (rotJ (z i))
        (genSym M (fun j => (z j).1) i, genSym M (fun j => (z j).2) i)) =
      -innerPi M (fun i => (z i).2) (genSym M (fun j => (z j).1)) +
      innerPi M (fun i => (z i).1) (genSym M (fun j => (z j).2)) := by
    unfold innerPi dot2 rotJ
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1, innerPi_genSym_symm M (fun i => (z i).2) (fun i => (z i).1), neg_add_cancel]

private lemma w_pair_skew_const_zero (c : ℝ × ℝ) (z : ι → ℝ × ℝ) :
    ∑ i : ι, M.pi i * dot2 c
      (genSkew M (fun j => (z j).1) i, genSkew M (fun j => (z j).2) i) = 0 := by
  have hreal : ∀ u : ι → ℝ, ∑ i : ι, M.pi i * genSkew M u i = 0 := by
    intro u
    have h1 : ∑ i : ι, M.pi i * genSkew M u i =
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, current M i j * (u j - u i) := by
      unfold genSkew
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpi : M.pi i ≠ 0 := ne_of_gt (M.hpi_pos i)
      have hpull : M.pi i * (1 / (2 * M.pi i) * ∑ j : ι, current M i j * (u j - u i)) =
          (1 / 2 : ℝ) * ∑ j : ι, current M i j * (u j - u i) := by field_simp [hpi]
      rw [hpull]
    rw [h1]
    have hzero : ∑ i : ι, ∑ j : ι, current M i j * (u j - u i) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hA : ∑ i : ι, ∑ j : ι, current M i j * u j = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← Finset.sum_mul]
        have : ∑ i : ι, current M i j = -(∑ i : ι, current M j i) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => current_antisymm M j i
        rw [this, sum_current_eq_zero, neg_zero, zero_mul]
      have hB : ∑ i : ι, ∑ j : ι, current M i j * u i = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← Finset.sum_mul, sum_current_eq_zero, zero_mul]
      rw [hA, hB, sub_self]
    rw [hzero, mul_zero]
  have hsplit : (∑ i : ι, M.pi i * dot2 c
        (genSkew M (fun j => (z j).1) i, genSkew M (fun j => (z j).2) i)) =
      c.1 * (∑ i : ι, M.pi i * genSkew M (fun j => (z j).1) i) +
      c.2 * (∑ i : ι, M.pi i * genSkew M (fun j => (z j).2) i) := by
    unfold dot2
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit, hreal, hreal]; ring

private lemma w_pair_sym_cauchy_schwarz (q z : ι → ℝ × ℝ) :
    |∑ i : ι, M.pi i * dot2 (q i)
      (genSym M (fun j => (z j).1) i, genSym M (fun j => (z j).2) i)| ≤
      Real.sqrt (dirichletPair M q) * Real.sqrt (dirichletPair M z) := by
  have h1 : (∑ i : ι, M.pi i * dot2 (q i)
        (genSym M (fun j => (z j).1) i, genSym M (fun j => (z j).2) i)) =
      -(1 / 4 : ℝ) * ∑ i : ι, ∑ j : ι, traffic M i j * dot2 (q j - q i) (z j - z i) := by
    have hsplit : (∑ i : ι, M.pi i * dot2 (q i)
          (genSym M (fun j => (z j).1) i, genSym M (fun j => (z j).2) i)) =
        innerPi M (fun i => (q i).1) (genSym M (fun j => (z j).1)) +
        innerPi M (fun i => (q i).2) (genSym M (fun j => (z j).2)) := by
      unfold innerPi dot2; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit, w_innerPi_genSym_eq, w_innerPi_genSym_eq, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by simp only [dot2, Prod.fst_sub, Prod.snd_sub]; ring
  rw [h1, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
    (fun p => Real.sqrt (traffic M p.1 p.2) * Real.sqrt (normSq2 (q p.2 - q p.1)))
    (fun p => Real.sqrt (traffic M p.1 p.2) * Real.sqrt (normSq2 (z p.2 - z p.1)))
  have habs_le : |∑ i : ι, ∑ j : ι, traffic M i j * dot2 (q j - q i) (z j - z i)| ≤
      ∑ p : ι × ι, (Real.sqrt (traffic M p.1 p.2) * Real.sqrt (normSq2 (q p.2 - q p.1))) *
        (Real.sqrt (traffic M p.1 p.2) * Real.sqrt (normSq2 (z p.2 - z p.1))) := by
    have hprod_eq : (∑ i : ι, ∑ j : ι, traffic M i j * dot2 (q j - q i) (z j - z i)) =
        ∑ p : ι × ι, traffic M p.1 p.2 * dot2 (q p.2 - q p.1) (z p.2 - z p.1) :=
      (Fintype.sum_prod_type (fun p : ι × ι => traffic M p.1 p.2 * dot2 (q p.2 - q p.1) (z p.2 - z p.1))).symm
    rw [hprod_eq]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
    rw [abs_mul, abs_of_nonneg (traffic_nonneg M p.1 p.2)]
    have hdot : |dot2 (q p.2 - q p.1) (z p.2 - z p.1)| ≤
        Real.sqrt (normSq2 (q p.2 - q p.1)) * Real.sqrt (normSq2 (z p.2 - z p.1)) := by
      rw [← Real.sqrt_mul (by unfold normSq2; positivity)]
      exact Real.abs_le_sqrt (dot2_sq_le _ _)
    have htr : Real.sqrt (traffic M p.1 p.2) * Real.sqrt (traffic M p.1 p.2) = traffic M p.1 p.2 :=
      Real.mul_self_sqrt (traffic_nonneg M p.1 p.2)
    calc traffic M p.1 p.2 * |dot2 (q p.2 - q p.1) (z p.2 - z p.1)|
        ≤ traffic M p.1 p.2 *
            (Real.sqrt (normSq2 (q p.2 - q p.1)) * Real.sqrt (normSq2 (z p.2 - z p.1))) :=
          mul_le_mul_of_nonneg_left hdot (traffic_nonneg M p.1 p.2)
      _ = (Real.sqrt (traffic M p.1 p.2) * Real.sqrt (normSq2 (q p.2 - q p.1))) *
            (Real.sqrt (traffic M p.1 p.2) * Real.sqrt (normSq2 (z p.2 - z p.1))) := by
          conv_lhs => rw [← htr]
          ring
  have hsum_dir : ∀ w : ι → ℝ × ℝ,
      ∑ p : ι × ι, (Real.sqrt (traffic M p.1 p.2) * Real.sqrt (normSq2 (w p.2 - w p.1))) ^ 2 =
      4 * dirichletPair M w := by
    intro w
    rw [Fintype.sum_prod_type]
    unfold dirichletPair dirichlet
    rw [← mul_add, ← Finset.sum_add_distrib]
    have h4 : (4 : ℝ) * ((1 / 4 : ℝ) * ∑ i : ι, ((∑ j : ι, traffic M i j * ((w j).1 - (w i).1) ^ 2) +
        ∑ j : ι, traffic M i j * ((w j).2 - (w i).2) ^ 2)) =
        ∑ i : ι, ((∑ j : ι, traffic M i j * ((w j).1 - (w i).1) ^ 2) +
        ∑ j : ι, traffic M i j * ((w j).2 - (w i).2) ^ 2) := by ring
    rw [h4]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, Real.sq_sqrt (traffic_nonneg M i j), Real.sq_sqrt (by unfold normSq2; positivity)]
    simp only [normSq2, Prod.fst_sub, Prod.snd_sub]; ring
  rw [hsum_dir q, hsum_dir z] at hcs
  have hsqrt_cs : ∑ p : ι × ι, (Real.sqrt (traffic M p.1 p.2) * Real.sqrt (normSq2 (q p.2 - q p.1))) *
      (Real.sqrt (traffic M p.1 p.2) * Real.sqrt (normSq2 (z p.2 - z p.1))) ≤
      4 * (Real.sqrt (dirichletPair M q) * Real.sqrt (dirichletPair M z)) := by
    have hle := Real.le_sqrt_of_sq_le hcs
    have hrew : Real.sqrt (4 * dirichletPair M q * (4 * dirichletPair M z)) =
        4 * (Real.sqrt (dirichletPair M q) * Real.sqrt (dirichletPair M z)) := by
      rw [show 4 * dirichletPair M q * (4 * dirichletPair M z) =
        (4 : ℝ) ^ 2 * (dirichletPair M q * dirichletPair M z) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
        Real.sqrt_mul (dirichletPair_nonneg M q)]
    linarith
  linarith

private lemma w_pair_skew_bound (q z : ι → ℝ × ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hq : ∀ i, normSq2 (q i) ≤ C ^ 2) :
    |∑ i : ι, M.pi i * dot2 (q i)
      (genSkew M (fun j => (z j).1) i, genSkew M (fun j => (z j).2) i)| ≤
      C * Real.sqrt (entropyProd M * dirichletPair M z) := by
  have hcs := skew_cauchy_schwarz M q z
  have hinner_le : (1 / 4 : ℝ) * ∑ i : ι, ∑ j : ι, traffic M i j *
        normSq2 ((1 / 2 : ℝ) • (q i + q j)) * normSq2 (z j - z i) ≤
      C ^ 2 * dirichletPair M z := by
    have hstep : (1 / 4 : ℝ) * ∑ i : ι, ∑ j : ι, traffic M i j *
          normSq2 ((1 / 2 : ℝ) • (q i + q j)) * normSq2 (z j - z i) ≤
        (1 / 4 : ℝ) * ∑ i : ι, ∑ j : ι, traffic M i j * C ^ 2 * normSq2 (z j - z i) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_) (by norm_num)
      have havg : normSq2 ((1 / 2 : ℝ) • (q i + q j)) ≤ C ^ 2 := by
        have h1 : normSq2 ((1 / 2 : ℝ) • (q i + q j)) ≤ (normSq2 (q i) + normSq2 (q j)) / 2 := by
          unfold normSq2
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
          nlinarith [sq_nonneg ((q i).1 - (q j).1), sq_nonneg ((q i).2 - (q j).2)]
        linarith [hq i, hq j]
      have htr : 0 ≤ traffic M i j := traffic_nonneg M i j
      have hnz : 0 ≤ normSq2 (z j - z i) := by unfold normSq2; positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left havg htr) hnz
    refine le_trans hstep (le_of_eq ?_)
    unfold dirichletPair dirichlet
    rw [← mul_add, ← Finset.sum_add_distrib]
    have hrew : C ^ 2 * ((1 / 4 : ℝ) * ∑ i : ι, ((∑ j : ι, traffic M i j * ((z j).1 - (z i).1) ^ 2) +
        ∑ j : ι, traffic M i j * ((z j).2 - (z i).2) ^ 2)) =
        (1 / 4 : ℝ) * ∑ i : ι, C ^ 2 * ((∑ j : ι, traffic M i j * ((z j).1 - (z i).1) ^ 2) +
        ∑ j : ι, traffic M i j * ((z j).2 - (z i).2) ^ 2) := by
      rw [← Finset.mul_sum]; ring
    rw [hrew]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by simp only [normSq2, Prod.fst_sub, Prod.snd_sub]; ring
  have hsqrt : Real.sqrt ((1 / 4 : ℝ) * ∑ i : ι, ∑ j : ι, traffic M i j *
        normSq2 ((1 / 2 : ℝ) • (q i + q j)) * normSq2 (z j - z i)) ≤
      C * Real.sqrt (dirichletPair M z) := by
    calc _ ≤ Real.sqrt (C ^ 2 * dirichletPair M z) := Real.sqrt_le_sqrt hinner_le
      _ = C * Real.sqrt (dirichletPair M z) := by
          rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]
  calc _ ≤ Real.sqrt (entropyProd M) * (C * Real.sqrt (dirichletPair M z)) :=
        le_trans hcs (mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _))
    _ = C * Real.sqrt (entropyProd M * dirichletPair M z) := by
        rw [Real.sqrt_mul (entropyProd_nonneg M)]; ring

/-! ### Finite-Dimensional Markov Path Distribution `pathProb` -/

private noncomputable def pathProb {n : ℕ} (ts : Fin (n + 1) → ℝ)
    (x : Fin (n + 1) → ι) : ℝ :=
  M.pi (x 0) * ∏ k : Fin n, semigroup M (ts k.succ - ts k.castSucc) (x k.castSucc) (x k.succ)

private lemma pathProb_nonneg {n : ℕ} {ts : Fin (n + 1) → ℝ} (hts : Monotone ts)
    (x : Fin (n + 1) → ι) : 0 ≤ pathProb M ts x := by
  unfold pathProb
  refine mul_nonneg (M.hpi_pos _).le (Finset.prod_nonneg fun k _ => ?_)
  exact semigroup_entry_nonneg M (sub_nonneg.mpr (hts (Fin.castSucc_le_succ k))) _ _

private lemma pathProb_snoc {n : ℕ} (ts : Fin (n + 2) → ℝ)
    (y : Fin (n + 1) → ι) (a : ι) :
    pathProb M ts (Fin.snoc (α := fun _ => ι) y a) =
      pathProb M (ts ∘ Fin.castSucc) y *
        semigroup M (ts (Fin.last (n + 1)) - ts (Fin.last n).castSucc) (y (Fin.last n)) a := by
  unfold pathProb
  have h0 : Fin.snoc (α := fun _ => ι) y a 0 = y 0 := by
    change Fin.snoc (α := fun _ => ι) y a (Fin.castSucc 0) = y 0
    exact Fin.snoc_castSucc (α := fun _ => ι) a y 0
  rw [h0, Fin.prod_univ_castSucc]
  have hprod : (∏ k : Fin n,
      semigroup M (ts k.castSucc.succ - ts k.castSucc.castSucc)
        (Fin.snoc (α := fun _ => ι) y a k.castSucc.castSucc)
        (Fin.snoc (α := fun _ => ι) y a k.castSucc.succ)) =
      ∏ k : Fin n, semigroup M ((ts ∘ Fin.castSucc) k.succ - (ts ∘ Fin.castSucc) k.castSucc)
        (y k.castSucc) (y k.succ) := by
    refine Finset.prod_congr rfl fun k _ => ?_
    have h1 : Fin.snoc (α := fun _ => ι) y a k.castSucc.castSucc = y k.castSucc :=
      Fin.snoc_castSucc (α := fun _ => ι) a y k.castSucc
    have h2 : Fin.snoc (α := fun _ => ι) y a k.castSucc.succ = y k.succ := by
      have : k.castSucc.succ = k.succ.castSucc := rfl
      rw [this]; exact Fin.snoc_castSucc (α := fun _ => ι) a y k.succ
    rw [h1, h2]; rfl
  have hlast1 : Fin.snoc (α := fun _ => ι) y a (Fin.last n).castSucc = y (Fin.last n) :=
    Fin.snoc_castSucc (α := fun _ => ι) a y (Fin.last n)
  have hlast2 : Fin.snoc (α := fun _ => ι) y a (Fin.last n).succ = a := by
    have : (Fin.last n).succ = Fin.last (n + 1) := rfl
    rw [this, Fin.snoc_last]
  have hlast_t : (Fin.last n).succ = Fin.last (n + 1) := rfl
  rw [hprod, hlast1, hlast2, hlast_t]
  ring

omit [DecidableEq ι] in
private lemma sum_pathProb_snoc {n : ℕ} (F : (Fin (n + 2) → ι) → ℝ) :
    ∑ x : Fin (n + 2) → ι, F x =
      ∑ y : Fin (n + 1) → ι, ∑ a : ι, F (Fin.snoc (α := fun _ => ι) y a) := by
  let e : ι × (Fin (n + 1) → ι) ≃ (Fin (n + 2) → ι) :=
    Fin.snocEquiv (fun _ : Fin (n + 2) => ι)
  have h1 : ∑ x : Fin (n + 2) → ι, F x = ∑ p : ι × (Fin (n + 1) → ι), F (e p) :=
    (Fintype.sum_equiv e (fun p => F (e p)) F (fun _ => rfl)).symm
  rw [h1, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

private lemma pathProb_expect_single {n : ℕ} (ts : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) (u : ι → ℝ) :
    ∑ x : Fin (n + 1) → ι, pathProb M ts x * u (x k) = expPi M u := by
  induction n generalizing u with
  | zero =>
    have hk : k = 0 := Fin.eq_zero k
    subst hk
    let e : ι ≃ (Fin 1 → ι) := (Equiv.funUnique (Fin 1) ι).symm
    rw [← Fintype.sum_equiv e (fun a => M.pi a * u a) (fun x => pathProb M ts x * u (x 0))]
    · rfl
    · intro a; simp [e, pathProb]
  | succ n ih =>
    rw [sum_pathProb_snoc]
    refine Fin.lastCases ?_ ?_ k
    · have hstep : ∀ y : Fin (n + 1) → ι,
          ∑ a : ι, pathProb M ts (Fin.snoc (α := fun _ => ι) y a) *
            u (Fin.snoc (α := fun _ => ι) y a (Fin.last (n + 1))) =
          pathProb M (ts ∘ Fin.castSucc) y *
            semigroupApply M (ts (Fin.last (n + 1)) - ts (Fin.last n).castSucc) u (y (Fin.last n)) := by
        intro y
        simp_rw [pathProb_snoc, Fin.snoc_last, mul_assoc, ← Finset.mul_sum]
        rfl
      simp_rw [hstep]
      rw [ih (ts ∘ Fin.castSucc) (Fin.last n)
        (semigroupApply M (ts (Fin.last (n + 1)) - ts (Fin.last n).castSucc) u),
        expPi_semigroupApply]
    · intro j
      have hstep : ∀ y : Fin (n + 1) → ι,
          ∑ a : ι, pathProb M ts (Fin.snoc (α := fun _ => ι) y a) *
            u (Fin.snoc (α := fun _ => ι) y a j.castSucc) =
          pathProb M (ts ∘ Fin.castSucc) y * u (y j) := by
        intro y
        simp_rw [pathProb_snoc, Fin.snoc_castSucc]
        have hpull : ∑ a : ι, pathProb M (ts ∘ Fin.castSucc) y *
            semigroup M (ts (Fin.last (n + 1)) - ts (Fin.last n).castSucc) (y (Fin.last n)) a * u (y j) =
            pathProb M (ts ∘ Fin.castSucc) y * u (y j) *
            ∑ a : ι, semigroup M (ts (Fin.last (n + 1)) - ts (Fin.last n).castSucc) (y (Fin.last n)) a := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [hpull, semigroup_row_sum, mul_one]
      simp_rw [hstep]
      exact ih (ts ∘ Fin.castSucc) j u

private lemma pathProb_expect_pair {n : ℕ} (ts : Fin (n + 1) → ℝ)
    {j k : Fin (n + 1)} (hjk : j ≤ k) (u v : ι → ℝ) :
    ∑ x : Fin (n + 1) → ι, pathProb M ts x * u (x j) * v (x k) =
      innerPi M u (semigroupApply M (ts k - ts j) v) := by
  induction n generalizing u v with
  | zero =>
    have hj : j = 0 := Fin.eq_zero j
    have hk : k = 0 := Fin.eq_zero k
    subst hj; subst hk
    rw [sub_self, semigroupApply_zero]
    let e : ι ≃ (Fin 1 → ι) := (Equiv.funUnique (Fin 1) ι).symm
    rw [← Fintype.sum_equiv e (fun a => M.pi a * u a * v a)
      (fun x => pathProb M ts x * u (x 0) * v (x 0))]
    · rfl
    · intro a; simp [e, pathProb]
  | succ n ih =>
    rw [sum_pathProb_snoc]
    refine Fin.lastCases ?_ ?_ k hjk
    · intro hjk'
      refine Fin.lastCases ?_ ?_ j hjk'
      · intro _
        rw [sub_self, semigroupApply_zero]
        have heq : ∑ y : Fin (n + 1) → ι, ∑ a : ι,
            pathProb M ts (Fin.snoc (α := fun _ => ι) y a) *
              u (Fin.snoc (α := fun _ => ι) y a (Fin.last (n + 1))) *
              v (Fin.snoc (α := fun _ => ι) y a (Fin.last (n + 1))) =
            ∑ x : Fin (n + 2) → ι, pathProb M ts x * (fun i => u i * v i) (x (Fin.last (n + 1))) := by
          rw [sum_pathProb_snoc]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => by ring
        rw [heq, pathProb_expect_single M ts (Fin.last (n + 1)) (fun i => u i * v i)]
        unfold expPi innerPi
        refine Finset.sum_congr rfl fun i _ => by ring
      · intro j' _
        have hstep : ∀ y : Fin (n + 1) → ι,
            ∑ a : ι, pathProb M ts (Fin.snoc (α := fun _ => ι) y a) *
              u (Fin.snoc (α := fun _ => ι) y a j'.castSucc) *
              v (Fin.snoc (α := fun _ => ι) y a (Fin.last (n + 1))) =
            pathProb M (ts ∘ Fin.castSucc) y * u (y j') *
              semigroupApply M (ts (Fin.last (n + 1)) - ts (Fin.last n).castSucc) v (y (Fin.last n)) := by
          intro y
          simp_rw [pathProb_snoc, Fin.snoc_castSucc, Fin.snoc_last]
          have hpull : ∑ a : ι, pathProb M (ts ∘ Fin.castSucc) y *
              semigroup M (ts (Fin.last (n + 1)) - ts (Fin.last n).castSucc) (y (Fin.last n)) a *
                u (y j') * v a =
              pathProb M (ts ∘ Fin.castSucc) y * u (y j') *
              ∑ a : ι, semigroup M (ts (Fin.last (n + 1)) - ts (Fin.last n).castSucc) (y (Fin.last n)) a * v a := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
          rw [hpull]; rfl
        simp_rw [hstep]
        rw [ih (ts ∘ Fin.castSucc) (Fin.le_last j') u
          (semigroupApply M (ts (Fin.last (n + 1)) - ts (Fin.last n).castSucc) v)]
        rw [← semigroupApply_add]
        have ht : ((ts ∘ Fin.castSucc) (Fin.last n) - (ts ∘ Fin.castSucc) j') +
            (ts (Fin.last (n + 1)) - ts (Fin.last n).castSucc) =
            ts (Fin.last (n + 1)) - ts j'.castSucc := by
          simp only [Function.comp_apply]; ring
        rw [ht]
    · intro k' hjk'
      obtain ⟨j', rfl⟩ : ∃ j' : Fin (n + 1), j = j'.castSucc := by
        refine ⟨⟨j.val, Nat.lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hjk') k'.isLt⟩, ?_⟩
        ext; rfl
      have hjk'' : j' ≤ k' := Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hjk')
      have hstep : ∀ y : Fin (n + 1) → ι,
          ∑ a : ι, pathProb M ts (Fin.snoc (α := fun _ => ι) y a) *
            u (Fin.snoc (α := fun _ => ι) y a j'.castSucc) *
            v (Fin.snoc (α := fun _ => ι) y a k'.castSucc) =
          pathProb M (ts ∘ Fin.castSucc) y * u (y j') * v (y k') := by
        intro y
        simp_rw [pathProb_snoc, Fin.snoc_castSucc]
        have hpull : ∑ a : ι, pathProb M (ts ∘ Fin.castSucc) y *
            semigroup M (ts (Fin.last (n + 1)) - ts (Fin.last n).castSucc) (y (Fin.last n)) a *
              u (y j') * v (y k') =
            pathProb M (ts ∘ Fin.castSucc) y * u (y j') * v (y k') *
            ∑ a : ι, semigroup M (ts (Fin.last (n + 1)) - ts (Fin.last n).castSucc) (y (Fin.last n)) a := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [hpull, semigroup_row_sum, mul_one]
      simp_rw [hstep]
      exact ih (ts ∘ Fin.castSucc) hjk'' u v

private lemma pathProb_expect_pair_abs {n : ℕ} {ts : Fin (n + 1) → ℝ} (hts : Monotone ts)
    (j k : Fin (n + 1)) (u : ι → ℝ) :
    ∑ x : Fin (n + 1) → ι, pathProb M ts x * u (x j) * u (x k) =
      innerPi M u (semigroupApply M |ts k - ts j| u) := by
  rcases le_total j k with hjk | hkj
  · rw [abs_of_nonneg (sub_nonneg.mpr (hts hjk))]
    exact pathProb_expect_pair M ts hjk u u
  · have hswap : (∑ x : Fin (n + 1) → ι, pathProb M ts x * u (x j) * u (x k)) =
        ∑ x : Fin (n + 1) → ι, pathProb M ts x * u (x k) * u (x j) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hswap, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hts hkj))]
    exact pathProb_expect_pair M ts hkj u u

private lemma pathProb_cond_sq_identity {n : ℕ} (ts : Fin (n + 1) → ℝ)
    (F : (Fin (n + 1) → ι) → ℝ) (A : ι → ℝ)
    (hcond : ∀ h : ι → ℝ, ∑ x : Fin (n + 1) → ι, pathProb M ts x * h (x 0) * F x = innerPi M h A) :
    ∑ x : Fin (n + 1) → ι, pathProb M ts x * (F x - A (x 0)) ^ 2 =
      (∑ x : Fin (n + 1) → ι, pathProb M ts x * (F x) ^ 2) - normSqPi M A := by
  have hexp : ∀ x : Fin (n + 1) → ι,
      pathProb M ts x * (F x - A (x 0)) ^ 2 =
      pathProb M ts x * (F x) ^ 2 - 2 * (pathProb M ts x * A (x 0) * F x) +
        pathProb M ts x * (fun i => A i ^ 2) (x 0) := fun _ => by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hcond A, pathProb_expect_single M ts 0 (fun i => A i ^ 2)]
  have hnorm : expPi M (fun i => A i ^ 2) = normSqPi M A := by
    unfold expPi normSqPi innerPi
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hnorm]
  unfold normSqPi
  ring

private lemma pathProb_cond_sq_le {n : ℕ} {ts : Fin (n + 1) → ℝ} (hts : Monotone ts)
    (F : (Fin (n + 1) → ι) → ℝ) (A : ι → ℝ)
    (hcond : ∀ h : ι → ℝ, ∑ x : Fin (n + 1) → ι, pathProb M ts x * h (x 0) * F x = innerPi M h A) :
    normSqPi M A ≤ ∑ x : Fin (n + 1) → ι, pathProb M ts x * (F x) ^ 2 := by
  have hid := pathProb_cond_sq_identity M ts F A hcond
  have hnn : 0 ≤ ∑ x : Fin (n + 1) → ι, pathProb M ts x * (F x - A (x 0)) ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (pathProb_nonneg M hts x) (sq_nonneg _)
  linarith

end MarkovHelpers

/-! ### Private Helpers: Discrete Trig Orthogonality & Riemann Sums -/

private lemma discrete_trig_orthog {K : ℕ} (hK : 3 ≤ K) :
    (∑ r : Fin K, Real.cos (2 * Real.pi * (r : ℝ) / (K : ℝ)) ^ 2 = (K : ℝ) / 2) ∧
    (∑ r : Fin K, Real.sin (2 * Real.pi * (r : ℝ) / (K : ℝ)) ^ 2 = (K : ℝ) / 2) ∧
    (∑ r : Fin K, Real.cos (2 * Real.pi * (r : ℝ) / (K : ℝ)) *
      Real.sin (2 * Real.pi * (r : ℝ) / (K : ℝ)) = 0) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK0 : (K : ℝ) ≠ 0 := ne_of_gt hKpos
  let ζ : ℂ := Complex.exp (((4 * Real.pi / (K : ℝ) : ℝ) : ℂ) * Complex.I)
  have hζ_ne : ζ ≠ 1 := by
    intro h
    rw [Complex.exp_eq_one_iff] at h
    rcases h with ⟨n, hn⟩
    have hre : 4 * Real.pi / (K : ℝ) = (n : ℝ) * (2 * Real.pi) := by
      have h1 := congrArg (fun z : ℂ => (z / Complex.I).re) hn
      simp only [mul_div_cancel_right₀ _ Complex.I_ne_zero] at h1
      have h2 : ((n : ℂ) * (2 * Real.pi * Complex.I) / Complex.I).re = (n : ℝ) * (2 * Real.pi) := by
        rw [show (n : ℂ) * (2 * Real.pi * Complex.I) / Complex.I = ((n : ℝ) * (2 * Real.pi) : ℝ) by
          push_cast; field_simp [Complex.I_ne_zero]]
        exact Complex.ofReal_re _
      rw [h2, Complex.ofReal_re] at h1
      exact h1
    have hdiv : (2 : ℝ) / (K : ℝ) = (n : ℝ) := by
      have hpi2 : 2 * Real.pi ≠ 0 := by positivity
      apply mul_left_cancel₀ hpi2
      calc 2 * Real.pi * (2 / (K : ℝ)) = 4 * Real.pi / (K : ℝ) := by ring
        _ = (n : ℝ) * (2 * Real.pi) := hre
        _ = 2 * Real.pi * (n : ℝ) := by ring
    have hlt1 : (2 : ℝ) / (K : ℝ) < 1 := by
      rw [div_lt_one hKpos]
      have : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    have hgt0 : (0 : ℝ) < (2 : ℝ) / (K : ℝ) := by positivity
    rw [hdiv] at hlt1 hgt0
    have hn1 : (0 : ℤ) < n := by exact_mod_cast hgt0
    have hn2 : n < (1 : ℤ) := by exact_mod_cast hlt1
    omega
  have hK0C : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζ_pow : ζ ^ K = 1 := by
    simp only [ζ, ← Complex.exp_nat_mul]
    rw [show (K : ℂ) * (((4 * Real.pi / (K : ℝ) : ℝ) : ℂ) * Complex.I) =
      ((2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; field_simp [hK0C]; ring]
    exact Complex.exp_int_mul_two_pi_mul_I 2
  have hgeom : ∑ r : Fin K, ζ ^ (r : ℕ) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun r => ζ ^ r)]
    have h1 := geom_sum_mul ζ K
    rw [hζ_pow, sub_self] at h1
    exact (mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hζ_ne)
  have hcos2 : ∑ r : Fin K, Real.cos (4 * Real.pi * (r : ℝ) / (K : ℝ)) = 0 := by
    have hre := congrArg Complex.re hgeom
    simp only [Complex.zero_re, Complex.re_sum] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [ζ, ← Complex.exp_nat_mul]
    rw [show ((r : ℕ) : ℂ) * (((4 * Real.pi / (K : ℝ) : ℝ) : ℂ) * Complex.I) =
      ((4 * Real.pi * (r : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero]
    ring
  have hsin2 : ∑ r : Fin K, Real.sin (4 * Real.pi * (r : ℝ) / (K : ℝ)) = 0 := by
    have him := congrArg Complex.im hgeom
    simp only [Complex.zero_im, Complex.im_sum] at him
    rw [← him]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [ζ, ← Complex.exp_nat_mul]
    rw [show ((r : ℕ) : ℂ) * (((4 * Real.pi / (K : ℝ) : ℝ) : ℂ) * Complex.I) =
      ((4 * Real.pi * (r : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, zero_mul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ∀ r : Fin K, Real.cos (2 * Real.pi * (r : ℝ) / (K : ℝ)) ^ 2 =
        (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (4 * Real.pi * (r : ℝ) / (K : ℝ)) := by
      intro r
      have h := Real.cos_two_mul (2 * Real.pi * (r : ℝ) / (K : ℝ))
      rw [show 2 * (2 * Real.pi * (r : ℝ) / (K : ℝ)) = 4 * Real.pi * (r : ℝ) / (K : ℝ) by ring] at h
      linarith
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hcos2]
    ring
  · have h1 : ∀ r : Fin K, Real.sin (2 * Real.pi * (r : ℝ) / (K : ℝ)) ^ 2 =
        (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (4 * Real.pi * (r : ℝ) / (K : ℝ)) := by
      intro r
      have h := Real.cos_two_mul (2 * Real.pi * (r : ℝ) / (K : ℝ))
      have h2 := Real.sin_sq_add_cos_sq (2 * Real.pi * (r : ℝ) / (K : ℝ))
      rw [show 2 * (2 * Real.pi * (r : ℝ) / (K : ℝ)) = 4 * Real.pi * (r : ℝ) / (K : ℝ) by ring] at h
      linarith
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hcos2]
    ring
  · have h1 : ∀ r : Fin K, Real.cos (2 * Real.pi * (r : ℝ) / (K : ℝ)) *
        Real.sin (2 * Real.pi * (r : ℝ) / (K : ℝ)) =
        (1 / 2 : ℝ) * Real.sin (4 * Real.pi * (r : ℝ) / (K : ℝ)) := by
      intro r
      have h := Real.sin_two_mul (2 * Real.pi * (r : ℝ) / (K : ℝ))
      rw [show 2 * (2 * Real.pi * (r : ℝ) / (K : ℝ)) = 4 * Real.pi * (r : ℝ) / (K : ℝ) by ring] at h
      linarith
    simp_rw [h1, ← Finset.mul_sum, hsin2, mul_zero]

private lemma riemann_sum_1d_tendsto {T : ℝ} (hT : 0 < T) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc 0 T)) :
    Tendsto (fun K : ℕ => (T / (K : ℝ)) * ∑ r : Fin K, φ ((r : ℝ) * (T / (K : ℝ))))
      atTop (nhds (∫ t in (0 : ℝ)..T, φ t)) := by
  have hunif := isCompact_Icc.uniformContinuousOn_of_continuous hφ
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / (2 * T)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
  refine ⟨max N 1, fun K hK => ?_⟩
  have hKpos_nat : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hK)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos_nat
  have hKN : (N : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left N 1) hK)
  have hstep_lt : T / (K : ℝ) < δ := by
    rw [div_lt_iff₀ hKpos]
    have h1 := (div_lt_iff₀ hδpos).mp hN
    nlinarith
  let pts : ℕ → ℝ := fun r => (r : ℝ) * (T / (K : ℝ))
  have hpts_mem : ∀ r ≤ K, pts r ∈ Set.Icc (0 : ℝ) T := by
    intro r hr
    refine ⟨by positivity, ?_⟩
    have hr' : (r : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hr
    calc (r : ℝ) * (T / (K : ℝ)) ≤ (K : ℝ) * (T / (K : ℝ)) := by gcongr
      _ = T := mul_div_cancel₀ T (ne_of_gt hKpos)
  have hsplit : ∫ t in (0 : ℝ)..T, φ t =
      ∑ r ∈ Finset.range K, ∫ t in pts r..pts (r + 1), φ t := by
    have h0 : pts 0 = 0 := by simp [pts]
    have hK_eq : pts K = T := by simp [pts, mul_div_cancel₀ T (ne_of_gt hKpos)]
    rw [← h0, ← hK_eq]
    symm
    refine intervalIntegral.sum_integral_adjacent_intervals fun r hrK => ?_
    refine (hφ.mono ?_).intervalIntegrable_of_Icc (by
      simp only [pts]; push_cast; nlinarith [div_pos hT hKpos])
    intro x hx
    exact ⟨le_trans (hpts_mem r hrK.le).1 hx.1, le_trans hx.2 (hpts_mem (r + 1) hrK).2⟩
  have hsum_eq : (T / (K : ℝ)) * ∑ r : Fin K, φ ((r : ℝ) * (T / (K : ℝ))) =
      ∑ r ∈ Finset.range K, ∫ _t in pts r..pts (r + 1), φ (pts r) := by
    rw [Fin.sum_univ_eq_sum_range (fun r => φ (pts r)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    simp only [pts]; push_cast; ring
  rw [Real.dist_eq, hsum_eq, hsplit, ← Finset.sum_sub_distrib]
  have hterm : ∀ r ∈ Finset.range K,
      |((∫ _t in pts r..pts (r + 1), φ (pts r)) - ∫ t in pts r..pts (r + 1), φ t)| ≤
        (ε / (2 * T)) * (T / (K : ℝ)) := by
    intro r hr
    have hrK : r < K := Finset.mem_range.mp hr
    have hle : pts r ≤ pts (r + 1) := by simp only [pts]; push_cast; nlinarith [div_pos hT hKpos]
    have hint : IntervalIntegrable φ volume (pts r) (pts (r + 1)) := by
      refine (hφ.mono ?_).intervalIntegrable_of_Icc hle
      intro x hx
      exact ⟨le_trans (hpts_mem r hrK.le).1 hx.1, le_trans hx.2 (hpts_mem (r + 1) hrK).2⟩
    rw [← intervalIntegral.integral_sub intervalIntegrable_const hint, ← Real.norm_eq_abs]
    calc ‖∫ t in pts r..pts (r + 1), (φ (pts r) - φ t)‖
        ≤ (ε / (2 * T)) * |pts (r + 1) - pts r| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
          rw [Set.uIoc_of_le hle] at ht
          have ht_mem : t ∈ Set.Icc (0 : ℝ) T :=
            ⟨le_trans (hpts_mem r hrK.le).1 ht.1.le, le_trans ht.2 (hpts_mem (r + 1) hrK).2⟩
          have hdist : dist (pts r) t < δ := by
            rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
            have hdiff : pts (r + 1) - pts r = T / (K : ℝ) := by simp only [pts]; push_cast; ring
            linarith [ht.2]
          have hlt := hδ (pts r) (hpts_mem r hrK.le) t ht_mem hdist
          rw [Real.dist_eq] at hlt
          exact hlt.le
      _ = (ε / (2 * T)) * (T / (K : ℝ)) := by
          have hdiff : pts (r + 1) - pts r = T / (K : ℝ) := by simp only [pts]; push_cast; ring
          rw [hdiff, abs_of_pos (div_pos hT hKpos)]
  calc |∑ r ∈ Finset.range K,
          ((∫ _t in pts r..pts (r + 1), φ (pts r)) - ∫ t in pts r..pts (r + 1), φ t)|
      ≤ ∑ r ∈ Finset.range K,
          |(∫ _t in pts r..pts (r + 1), φ (pts r)) - ∫ t in pts r..pts (r + 1), φ t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Finset.range K, ((ε / (2 * T)) * (T / (K : ℝ))) := Finset.sum_le_sum hterm
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [ne_of_gt hKpos, ne_of_gt hT]
    _ < ε := by linarith

private lemma riemann_sum_2d_tendsto {T : ℝ} (hT : 0 < T) {ψ : ℝ × ℝ → ℝ}
    (hψ : ContinuousOn ψ (Set.Icc 0 T ×ˢ Set.Icc 0 T)) :
    Tendsto (fun K : ℕ =>
        (T / (K : ℝ)) ^ 2 *
          ∑ r : Fin K, ∑ s : Fin K, ψ ((r : ℝ) * (T / (K : ℝ)), (s : ℝ) * (T / (K : ℝ))))
      atTop (nhds (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, ψ (t, s))) := by
  have hunif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hψ
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / (2 * T ^ 2)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
  refine ⟨max N 1, fun K hK => ?_⟩
  have hKpos_nat : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hK)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos_nat
  have hKN : (N : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left N 1) hK)
  have hstep_lt : T / (K : ℝ) < δ := by
    rw [div_lt_iff₀ hKpos]
    have h1 := (div_lt_iff₀ hδpos).mp hN
    nlinarith
  let pts : ℕ → ℝ := fun r => (r : ℝ) * (T / (K : ℝ))
  have hpts_mem : ∀ r ≤ K, pts r ∈ Set.Icc (0 : ℝ) T := by
    intro r hr
    refine ⟨by positivity, ?_⟩
    have hr' : (r : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hr
    calc (r : ℝ) * (T / (K : ℝ)) ≤ (K : ℝ) * (T / (K : ℝ)) := by gcongr
      _ = T := mul_div_cancel₀ T (ne_of_gt hKpos)
  have hinner_cont : ∀ t ∈ Set.Icc (0 : ℝ) T, ContinuousOn (fun s => ψ (t, s)) (Set.Icc 0 T) :=
    fun t ht => hψ.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs => ⟨ht, hs⟩)
  have houter_cont : ContinuousOn (fun t => ∫ s in (0 : ℝ)..T, ψ (t, s)) (Set.Icc 0 T) := by
    rw [Metric.continuousOn_iff]
    intro t ht η hη
    obtain ⟨δ', hδ'pos, hδ'⟩ := Metric.uniformContinuousOn_iff.mp hunif (η / (T + 1)) (by positivity)
    refine ⟨δ', hδ'pos, fun t' ht' htt' => ?_⟩
    rw [Real.dist_eq, ← intervalIntegral.integral_sub
      ((hinner_cont t' ht').intervalIntegrable_of_Icc hT.le)
      ((hinner_cont t ht).intervalIntegrable_of_Icc hT.le), ← Real.norm_eq_abs]
    have hb : ‖∫ s in (0 : ℝ)..T, (ψ (t', s) - ψ (t, s))‖ ≤ (η / (T + 1)) * T := by
      calc ‖∫ s in (0 : ℝ)..T, (ψ (t', s) - ψ (t, s))‖
          ≤ (η / (T + 1)) * |T - 0| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
            rw [Set.uIoc_of_le hT.le] at hs
            have hs' : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
            have hd : dist (t', s) (t, s) < δ' := by
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact htt'
            have hlt := hδ' (t', s) ⟨ht', hs'⟩ (t, s) ⟨ht, hs'⟩ hd
            rw [Real.dist_eq] at hlt; exact hlt.le
        _ = (η / (T + 1)) * T := by rw [sub_zero, abs_of_pos hT]
    have hlt2 : (η / (T + 1)) * T < η := by
      have h1 : T / (T + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      calc (η / (T + 1)) * T = η * (T / (T + 1)) := by ring
        _ < η * 1 := mul_lt_mul_of_pos_left h1 hη
        _ = η := mul_one η
    exact lt_of_le_of_lt hb hlt2
  have hsplit_out : ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, ψ (t, s) =
      ∑ r ∈ Finset.range K, ∫ t in pts r..pts (r + 1),
        ∑ s ∈ Finset.range K, ∫ u in pts s..pts (s + 1), ψ (t, u) := by
    have h0 : pts 0 = 0 := by simp [pts]
    have hK_eq : pts K = T := by simp [pts, mul_div_cancel₀ T (ne_of_gt hKpos)]
    have hinner_split : ∀ t ∈ Set.Icc (0 : ℝ) T,
        ∫ u in (0 : ℝ)..T, ψ (t, u) =
        ∑ s ∈ Finset.range K, ∫ u in pts s..pts (s + 1), ψ (t, u) := by
      intro t ht
      rw [← h0, ← hK_eq]
      symm
      refine intervalIntegral.sum_integral_adjacent_intervals fun s hsK => ?_
      refine ((hinner_cont t ht).mono ?_).intervalIntegrable_of_Icc (by
        simp only [pts]; push_cast; nlinarith [div_pos hT hKpos])
      intro x hx
      exact ⟨le_trans (hpts_mem s hsK.le).1 hx.1, le_trans hx.2 (hpts_mem (s + 1) hsK).2⟩
    have hout : ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, ψ (t, s) =
        ∑ r ∈ Finset.range K, ∫ t in pts r..pts (r + 1), ∫ u in (0 : ℝ)..T, ψ (t, u) := by
      have h0T : ∫ t in pts 0..pts K, ∫ s in (0 : ℝ)..T, ψ (t, s) =
          ∑ r ∈ Finset.range K, ∫ t in pts r..pts (r + 1), ∫ u in (0 : ℝ)..T, ψ (t, u) := by
        symm
        refine intervalIntegral.sum_integral_adjacent_intervals fun r hrK => ?_
        refine (houter_cont.mono ?_).intervalIntegrable_of_Icc (by
          simp only [pts]; push_cast; nlinarith [div_pos hT hKpos])
        intro x hx
        exact ⟨le_trans (hpts_mem r hrK.le).1 hx.1, le_trans hx.2 (hpts_mem (r + 1) hrK).2⟩
      rwa [h0, hK_eq] at h0T
    rw [hout]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrK : r < K := Finset.mem_range.mp hr
    have hle : pts r ≤ pts (r + 1) := by simp only [pts]; push_cast; nlinarith [div_pos hT hKpos]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hle] at ht
    exact hinner_split t ⟨le_trans (hpts_mem r hrK.le).1 ht.1, le_trans ht.2 (hpts_mem (r + 1) hrK).2⟩
  have hsum_eq : (T / (K : ℝ)) ^ 2 *
        ∑ r : Fin K, ∑ s : Fin K, ψ ((r : ℝ) * (T / (K : ℝ)), (s : ℝ) * (T / (K : ℝ))) =
      ∑ r ∈ Finset.range K, ∫ _t in pts r..pts (r + 1),
        ∑ s ∈ Finset.range K, ∫ _u in pts s..pts (s + 1), ψ (pts r, pts s) := by
    rw [Fin.sum_univ_eq_sum_range (fun r => ∑ s : Fin K, ψ (pts r, pts s)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fin.sum_univ_eq_sum_range (fun s => ψ (pts r, pts s))]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hdiff : pts (r + 1) - pts r = T / (K : ℝ) := by simp only [pts]; push_cast; ring
    rw [hdiff, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hdiffs : pts (s + 1) - pts s = T / (K : ℝ) := by simp only [pts]; push_cast; ring
    rw [hdiffs]; ring
  rw [Real.dist_eq, hsum_eq, hsplit_out, ← Finset.sum_sub_distrib]
  have hterm : ∀ r ∈ Finset.range K,
      |(∫ _t in pts r..pts (r + 1),
          ∑ s ∈ Finset.range K, ∫ _u in pts s..pts (s + 1), ψ (pts r, pts s)) -
        (∫ t in pts r..pts (r + 1),
          ∑ s ∈ Finset.range K, ∫ u in pts s..pts (s + 1), ψ (t, u))| ≤
      (ε / (2 * T ^ 2)) * T * (T / (K : ℝ)) := by
    intro r hr
    have hrK : r < K := Finset.mem_range.mp hr
    have hle : pts r ≤ pts (r + 1) := by simp only [pts]; push_cast; nlinarith [div_pos hT hKpos]
    have hint_t : IntervalIntegrable
        (fun t => ∑ s ∈ Finset.range K, ∫ u in pts s..pts (s + 1), ψ (t, u))
        volume (pts r) (pts (r + 1)) := by
      have heq_f : Set.EqOn
          (fun t => ∑ s ∈ Finset.range K, ∫ u in pts s..pts (s + 1), ψ (t, u))
          (fun t => ∫ u in (0 : ℝ)..T, ψ (t, u)) (Set.Icc (pts r) (pts (r + 1))) := by
        intro t ht
        have ht0 : t ∈ Set.Icc (0 : ℝ) T :=
          ⟨le_trans (hpts_mem r hrK.le).1 ht.1, le_trans ht.2 (hpts_mem (r + 1) hrK).2⟩
        have h0 : pts 0 = 0 := by simp [pts]
        have hK_eq : pts K = T := by simp [pts, mul_div_cancel₀ T (ne_of_gt hKpos)]
        rw [← h0, ← hK_eq]
        refine intervalIntegral.sum_integral_adjacent_intervals fun s hsK => ?_
        refine ((hinner_cont t ht0).mono ?_).intervalIntegrable_of_Icc (by
          simp only [pts]; push_cast; nlinarith [div_pos hT hKpos])
        intro x hx
        exact ⟨le_trans (hpts_mem s hsK.le).1 hx.1, le_trans hx.2 (hpts_mem (s + 1) hsK).2⟩
      have hcont_sub : ContinuousOn (fun t => ∫ u in (0 : ℝ)..T, ψ (t, u))
          (Set.Icc (pts r) (pts (r + 1))) :=
        houter_cont.mono fun x hx =>
          ⟨le_trans (hpts_mem r hrK.le).1 hx.1, le_trans hx.2 (hpts_mem (r + 1) hrK).2⟩
      exact (hcont_sub.congr heq_f).intervalIntegrable_of_Icc hle
    rw [← intervalIntegral.integral_sub intervalIntegrable_const hint_t, ← Real.norm_eq_abs]
    calc ‖∫ t in pts r..pts (r + 1),
            ((∑ s ∈ Finset.range K, ∫ _u in pts s..pts (s + 1), ψ (pts r, pts s)) -
             (∑ s ∈ Finset.range K, ∫ u in pts s..pts (s + 1), ψ (t, u)))‖
        ≤ ((ε / (2 * T ^ 2)) * T) * |pts (r + 1) - pts r| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
          rw [Set.uIoc_of_le hle] at ht
          have ht_mem : t ∈ Set.Icc (0 : ℝ) T :=
            ⟨le_trans (hpts_mem r hrK.le).1 ht.1.le, le_trans ht.2 (hpts_mem (r + 1) hrK).2⟩
          rw [← Finset.sum_sub_distrib, Real.norm_eq_abs]
          calc |∑ s ∈ Finset.range K,
                  ((∫ _u in pts s..pts (s + 1), ψ (pts r, pts s)) -
                    ∫ u in pts s..pts (s + 1), ψ (t, u))|
              ≤ ∑ s ∈ Finset.range K,
                  |(∫ _u in pts s..pts (s + 1), ψ (pts r, pts s)) -
                    ∫ u in pts s..pts (s + 1), ψ (t, u)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _s ∈ Finset.range K, ((ε / (2 * T ^ 2)) * (T / (K : ℝ))) := by
                refine Finset.sum_le_sum fun s hs => ?_
                have hsK : s < K := Finset.mem_range.mp hs
                have hles : pts s ≤ pts (s + 1) := by
                  simp only [pts]; push_cast; nlinarith [div_pos hT hKpos]
                have hint_s : IntervalIntegrable (fun u => ψ (t, u)) volume (pts s) (pts (s + 1)) := by
                  refine ((hinner_cont t ht_mem).mono ?_).intervalIntegrable_of_Icc hles
                  intro x hx
                  exact ⟨le_trans (hpts_mem s hsK.le).1 hx.1, le_trans hx.2 (hpts_mem (s + 1) hsK).2⟩
                rw [← intervalIntegral.integral_sub intervalIntegrable_const hint_s, ← Real.norm_eq_abs]
                calc ‖∫ u in pts s..pts (s + 1), (ψ (pts r, pts s) - ψ (t, u))‖
                    ≤ (ε / (2 * T ^ 2)) * |pts (s + 1) - pts s| := by
                      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
                      rw [Set.uIoc_of_le hles] at hu
                      have hu_mem : u ∈ Set.Icc (0 : ℝ) T :=
                        ⟨le_trans (hpts_mem s hsK.le).1 hu.1.le,
                         le_trans hu.2 (hpts_mem (s + 1) hsK).2⟩
                      have hd1 : dist (pts r) t < δ := by
                        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
                        have hdiff : pts (r + 1) - pts r = T / (K : ℝ) := by
                          simp only [pts]; push_cast; ring
                        linarith [ht.2]
                      have hd2 : dist (pts s) u < δ := by
                        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
                        have hdiff : pts (s + 1) - pts s = T / (K : ℝ) := by
                          simp only [pts]; push_cast; ring
                        linarith [hu.2]
                      have hd : dist (pts r, pts s) (t, u) < δ := by
                        rw [Prod.dist_eq]; exact max_lt hd1 hd2
                      have hlt := hδ (pts r, pts s) ⟨hpts_mem r hrK.le, hpts_mem s hsK.le⟩
                        (t, u) ⟨ht_mem, hu_mem⟩ hd
                      rw [Real.dist_eq] at hlt; exact hlt.le
                  _ = (ε / (2 * T ^ 2)) * (T / (K : ℝ)) := by
                      have hdiff : pts (s + 1) - pts s = T / (K : ℝ) := by
                        simp only [pts]; push_cast; ring
                      rw [hdiff, abs_of_pos (div_pos hT hKpos)]
            _ = (ε / (2 * T ^ 2)) * T := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                field_simp [ne_of_gt hKpos]
      _ = (ε / (2 * T ^ 2)) * T * (T / (K : ℝ)) := by
          have hdiff : pts (r + 1) - pts r = T / (K : ℝ) := by simp only [pts]; push_cast; ring
          rw [hdiff, abs_of_pos (div_pos hT hKpos)]
  calc |∑ r ∈ Finset.range K,
          ((∫ _t in pts r..pts (r + 1),
              ∑ s ∈ Finset.range K, ∫ _u in pts s..pts (s + 1), ψ (pts r, pts s)) -
           (∫ t in pts r..pts (r + 1),
              ∑ s ∈ Finset.range K, ∫ u in pts s..pts (s + 1), ψ (t, u)))|
      ≤ ∑ r ∈ Finset.range K,
          |(∫ _t in pts r..pts (r + 1),
              ∑ s ∈ Finset.range K, ∫ _u in pts s..pts (s + 1), ψ (pts r, pts s)) -
           (∫ t in pts r..pts (r + 1),
              ∑ s ∈ Finset.range K, ∫ u in pts s..pts (s + 1), ψ (t, u))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Finset.range K, ((ε / (2 * T ^ 2)) * T * (T / (K : ℝ))) := Finset.sum_le_sum hterm
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [ne_of_gt hKpos, ne_of_gt hT]
    _ < ε := by linarith

/-! ### Private Helpers: Unit-Disk Projection, Overshoot Integral, & Weighted Hölder -/

private lemma unit_disk_proj_nonexpansive (u v : ℝ × ℝ) :
    let ru := Real.sqrt (normSq2 u)
    let rv := Real.sqrt (normSq2 v)
    let pu : ℝ × ℝ := (1 / max 1 ru) • u
    let pv : ℝ × ℝ := (1 / max 1 rv) • v
    normSq2 (pv - pu) ≤ normSq2 (v - u) := by
  intro ru rv pu pv
  have hru_sq : ru ^ 2 = normSq2 u := Real.sq_sqrt (by unfold normSq2; positivity)
  have hrv_sq : rv ^ 2 = normSq2 v := Real.sq_sqrt (by unfold normSq2; positivity)
  have hdot_le : dot2 u v ≤ ru * rv := by
    have h1 := Real.le_sqrt_of_sq_le (dot2_sq_le u v)
    rwa [Real.sqrt_mul (by unfold normSq2; positivity)] at h1
  set su := 1 / max 1 ru
  set sv := 1 / max 1 rv
  have hsu_le1 : su ≤ 1 := div_le_one_of_le₀ (le_max_left 1 ru) (by positivity)
  have hsv_le1 : sv ≤ 1 := div_le_one_of_le₀ (le_max_left 1 rv) (by positivity)
  have hsu_pos : 0 < su := by positivity
  have hsv_pos : 0 < sv := by positivity
  have hdiff : normSq2 (v - u) - normSq2 (pv - pu) =
      (1 - sv ^ 2) * rv ^ 2 + (1 - su ^ 2) * ru ^ 2 - 2 * (1 - su * sv) * dot2 u v := by
    rw [hru_sq, hrv_sq]
    unfold normSq2 dot2
    simp only [pu, pv, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [← sub_nonneg, hdiff]
  have h1ms : 0 ≤ 1 - su * sv := by nlinarith
  have h2 : (1 - sv ^ 2) * rv ^ 2 + (1 - su ^ 2) * ru ^ 2 - 2 * (1 - su * sv) * dot2 u v ≥
      (1 - sv ^ 2) * rv ^ 2 + (1 - su ^ 2) * ru ^ 2 - 2 * (1 - su * sv) * (ru * rv) := by
    nlinarith
  have h3 : (1 - sv ^ 2) * rv ^ 2 + (1 - su ^ 2) * ru ^ 2 - 2 * (1 - su * sv) * (ru * rv) =
      (rv - ru) ^ 2 - (sv * rv - su * ru) ^ 2 := by ring
  rw [h3] at h2
  have hmin_u : su * ru = min 1 ru := by
    rcases le_or_gt ru 1 with h | h
    · simp only [su, max_eq_left h, min_eq_right h, div_one, one_mul]
    · simp only [su, max_eq_right h.le, min_eq_left h.le]
      field_simp [ne_of_gt (lt_trans zero_lt_one h)]
  have hmin_v : sv * rv = min 1 rv := by
    rcases le_or_gt rv 1 with h | h
    · simp only [sv, max_eq_left h, min_eq_right h, div_one, one_mul]
    · simp only [sv, max_eq_right h.le, min_eq_left h.le]
      field_simp [ne_of_gt (lt_trans zero_lt_one h)]
  rw [hmin_u, hmin_v] at h2
  have hlip : (min 1 rv - min 1 ru) ^ 2 ≤ (rv - ru) ^ 2 := by
    rcases le_total rv 1 with hv | hv <;> rcases le_total ru 1 with hu | hu
    · rw [min_eq_right hv, min_eq_right hu]
    · rw [min_eq_right hv, min_eq_left hu]; nlinarith
    · rw [min_eq_left hv, min_eq_right hu]; nlinarith
    · rw [min_eq_left hv, min_eq_left hu]; nlinarith
  linarith

private lemma overshoot_trig_lower {ϱ : ℝ} (hϱ : 1 < ϱ) :
    let v := (ϱ - 1) / ϱ
    (16 * Real.sqrt 2 / (15 * Real.pi)) * ϱ ^ 2 * v ^ ((5 : ℝ) / 2) ≤
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (max 0 (ϱ * |Real.cos θ| - 1)) ^ 2 := by
  intro v
  have hϱ_pos : 0 < ϱ := lt_trans zero_lt_one hϱ
  have hv_pos : 0 < v := div_pos (by linarith) hϱ_pos
  have hv_lt1 : v < 1 := (div_lt_one hϱ_pos).mpr (by linarith)
  set a := Real.sqrt (2 * v)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = 2 * v := Real.sq_sqrt (by positivity)
  have ha_lt_pi2 : a < Real.pi / 2 := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h1 : a ^ 2 < (3 / 2 : ℝ) ^ 2 := by rw [ha_sq]; nlinarith
    have h2 : a < 3 / 2 := by nlinarith
    linarith
  have hcont : Continuous (fun θ : ℝ => (max 0 (ϱ * |Real.cos θ| - 1)) ^ 2) :=
    ((continuous_const.max ((continuous_const.mul (continuous_abs.comp Real.continuous_cos)).sub
      continuous_const)).pow 2)
  have hq1 : ∫ θ in (0 : ℝ)..(Real.pi / 2), (max 0 (ϱ * |Real.cos θ| - 1)) ^ 2 =
      ∫ θ in (Real.pi / 2)..Real.pi, (max 0 (ϱ * |Real.cos θ| - 1)) ^ 2 := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun θ => (max 0 (ϱ * |Real.cos θ| - 1)) ^ 2) Real.pi (a := 0) (b := Real.pi / 2)
    have hrew : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    rw [sub_zero, hrew] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [Real.cos_pi_sub, abs_neg]
  have hq2 : ∫ θ in (0 : ℝ)..Real.pi, (max 0 (ϱ * |Real.cos θ| - 1)) ^ 2 =
      ∫ θ in Real.pi..(2 * Real.pi), (max 0 (ϱ * |Real.cos θ| - 1)) ^ 2 := by
    have hsub := intervalIntegral.integral_comp_add_right
      (fun θ => (max 0 (ϱ * |Real.cos θ| - 1)) ^ 2) Real.pi (a := 0) (b := Real.pi)
    rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [Real.cos_add_pi, abs_neg]
  have hfour : ∫ θ in (0 : ℝ)..(2 * Real.pi), (max 0 (ϱ * |Real.cos θ| - 1)) ^ 2 =
      4 * ∫ θ in (0 : ℝ)..(Real.pi / 2), (max 0 (ϱ * |Real.cos θ| - 1)) ^ 2 := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 Real.pi)
      (hcont.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
      (hcont.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)
    linarith
  rw [hfour]
  have hsplit_a : ∫ θ in (0 : ℝ)..a, (max 0 (ϱ * |Real.cos θ| - 1)) ^ 2 ≤
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (max 0 (ϱ * |Real.cos θ| - 1)) ^ 2 := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 a)
      (hcont.intervalIntegrable (μ := volume) a (Real.pi / 2))
    have hnn : 0 ≤ ∫ θ in a..(Real.pi / 2), (max 0 (ϱ * |Real.cos θ| - 1)) ^ 2 :=
      intervalIntegral.integral_nonneg ha_lt_pi2.le (fun _ _ => sq_nonneg _)
    linarith
  have hcos_lb : ∀ θ : ℝ, 0 ≤ θ → 1 - θ ^ 2 / 2 ≤ Real.cos θ := by
    intro θ hθ
    have hderiv : ∀ u, HasDerivAt (fun t => Real.cos t - (1 - t ^ 2 / 2)) (u - Real.sin u) u := by
      intro u
      have h1 := (Real.hasDerivAt_cos u).sub
        ((hasDerivAt_const u 1).sub ((hasDerivAt_pow 2 u).div_const 2))
      convert h1 using 1; ring
    have hm : MonotoneOn (fun t => Real.cos t - (1 - t ^ 2 / 2)) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (Real.continuous_cos.sub (continuous_const.sub ((continuous_id.pow 2).div_const 2))).continuousOn
        (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt)
        (fun u hu => by rw [(hderiv u).deriv]; linarith [Real.sin_le (Set.mem_Ici.mp (interior_subset hu))])
    have := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hθ) hθ
    simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, sub_zero, sub_self] at this
    linarith
  have hpoly_le : ∫ θ in (0 : ℝ)..a, ((ϱ - 1) - ϱ * θ ^ 2 / 2) ^ 2 ≤
      ∫ θ in (0 : ℝ)..a, (max 0 (ϱ * |Real.cos θ| - 1)) ^ 2 := by
    refine intervalIntegral.integral_mono_on ha_pos.le
      (((continuous_const.sub ((continuous_const.mul (continuous_id.pow 2)).div_const 2)).pow 2).intervalIntegrable 0 a)
      (hcont.intervalIntegrable 0 a) fun θ hθ => ?_
    have hcos_nn : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], le_trans hθ.2 ha_lt_pi2.le⟩
    have harg_nn : 0 ≤ (ϱ - 1) - ϱ * θ ^ 2 / 2 := by
      have hsq : θ ^ 2 ≤ 2 * v := by rw [← ha_sq]; nlinarith [hθ.1, hθ.2]
      have hrv : ϱ * v = ϱ - 1 := mul_div_cancel₀ (ϱ - 1) (ne_of_gt hϱ_pos)
      nlinarith
    have harg_le : (ϱ - 1) - ϱ * θ ^ 2 / 2 ≤ ϱ * |Real.cos θ| - 1 := by
      rw [abs_of_nonneg hcos_nn]
      nlinarith [hcos_lb θ hθ.1]
    have hmax_ge : (ϱ - 1) - ϱ * θ ^ 2 / 2 ≤ max 0 (ϱ * |Real.cos θ| - 1) :=
      le_trans harg_le (le_max_right _ _)
    nlinarith
  have hpoly_val : ∫ θ in (0 : ℝ)..a, ((ϱ - 1) - ϱ * θ ^ 2 / 2) ^ 2 =
      (8 * Real.sqrt 2 / 15) * ϱ ^ 2 * v ^ ((5 : ℝ) / 2) := by
    let F : ℝ → ℝ := fun θ =>
      (ϱ - 1) ^ 2 * θ - (ϱ - 1) * ϱ * θ ^ 3 / 3 + ϱ ^ 2 * θ ^ 5 / 20
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) a,
        HasDerivAt F (((ϱ - 1) - ϱ * θ ^ 2 / 2) ^ 2) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => (ϱ - 1) ^ 2 * t) ((ϱ - 1) ^ 2) θ :=
        w_hasDerivAt_const_mul_id ((ϱ - 1) ^ 2) θ
      have h2 : HasDerivAt (fun t : ℝ => (ϱ - 1) * ϱ * t ^ 3 / 3)
          ((ϱ - 1) * ϱ * (3 * θ ^ 2) / 3) θ :=
        (((hasDerivAt_pow 3 θ).const_mul ((ϱ - 1) * ϱ)).div_const 3)
      have h3 : HasDerivAt (fun t : ℝ => ϱ ^ 2 * t ^ 5 / 20)
          (ϱ ^ 2 * (5 * θ ^ 4) / 20) θ :=
        (((hasDerivAt_pow 5 θ).const_mul (ϱ ^ 2)).div_const 20)
      have h4 := (h1.sub h2).add h3
      have hval : (ϱ - 1) ^ 2 - (ϱ - 1) * ϱ * (3 * θ ^ 2) / 3 + ϱ ^ 2 * (5 * θ ^ 4) / 20 =
          ((ϱ - 1) - ϱ * θ ^ 2 / 2) ^ 2 := by ring
      rwa [hval] at h4
    have hint : IntervalIntegrable (fun θ => ((ϱ - 1) - ϱ * θ ^ 2 / 2) ^ 2) volume 0 a :=
      ((continuous_const.sub ((continuous_const.mul (continuous_id.pow 2)).div_const 2)).pow 2).intervalIntegrable 0 a
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, sub_zero, add_zero]
    have hrv : ϱ - 1 = ϱ * v := (mul_div_cancel₀ (ϱ - 1) (ne_of_gt hϱ_pos)).symm
    have ha3 : a ^ 3 = 2 * v * a := by rw [pow_succ, ha_sq]
    have ha5 : a ^ 5 = 4 * v ^ 2 * a := by
      calc a ^ 5 = (a ^ 2) ^ 2 * a := by ring
        _ = (2 * v) ^ 2 * a := by rw [ha_sq]
        _ = 4 * v ^ 2 * a := by ring
    have hv52 : v ^ ((5 : ℝ) / 2) * Real.sqrt 2 = v ^ 2 * a := by
      have h1 : a = Real.sqrt 2 * Real.sqrt v := Real.sqrt_mul (by norm_num) v
      rw [h1, Real.sqrt_eq_rpow v]
      have h2 : v ^ (2 : ℕ) * v ^ ((1 : ℝ) / 2) = v ^ ((5 : ℝ) / 2) := by
        rw [← Real.rpow_natCast v 2, ← Real.rpow_add hv_pos]; norm_num
      calc v ^ ((5 : ℝ) / 2) * Real.sqrt 2
          = (v ^ 2 * v ^ ((1 : ℝ) / 2)) * Real.sqrt 2 := by rw [← h2]
        _ = v ^ 2 * (Real.sqrt 2 * v ^ ((1 : ℝ) / 2)) := by ring
    rw [ha3, ha5, hrv]
    calc (ϱ * v) ^ 2 * a - ϱ * v * ϱ * (2 * v * a) / 3 + ϱ ^ 2 * (4 * v ^ 2 * a) / 20
        = (8 / 15 : ℝ) * ϱ ^ 2 * (v ^ 2 * a) := by ring
      _ = (8 / 15 : ℝ) * ϱ ^ 2 * (v ^ ((5 : ℝ) / 2) * Real.sqrt 2) := by rw [← hv52]
      _ = (8 * Real.sqrt 2 / 15) * ϱ ^ 2 * v ^ ((5 : ℝ) / 2) := by ring
  have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  calc (16 * Real.sqrt 2 / (15 * Real.pi)) * ϱ ^ 2 * v ^ ((5 : ℝ) / 2)
      = (1 / (2 * Real.pi)) * (4 * ((8 * Real.sqrt 2 / 15) * ϱ ^ 2 * v ^ ((5 : ℝ) / 2))) := by
        field_simp [hpi0]; ring
    _ = (1 / (2 * Real.pi)) * (4 * ∫ θ in (0 : ℝ)..a, ((ϱ - 1) - ϱ * θ ^ 2 / 2) ^ 2) := by
        rw [hpoly_val]
    _ ≤ (1 / (2 * Real.pi)) * (4 * ∫ θ in (0 : ℝ)..(Real.pi / 2), (max 0 (ϱ * |Real.cos θ| - 1)) ^ 2) := by
        gcongr; exact le_trans hpoly_le hsplit_a

private lemma finite_weighted_holder_5_2 {ι : Type*} [Fintype ι]
    (w a : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i) :
    ∑ i : ι, w i * a i ≤
      (∑ i : ι, w i * (a i) ^ ((5 : ℝ) / 2)) ^ ((2 : ℝ) / 5) *
        (∑ i : ι, w i) ^ ((3 : ℝ) / 5) := by
  set A := ∑ i : ι, w i * (a i) ^ ((5 : ℝ) / 2)
  set B := ∑ i : ι, w i
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw i) (Real.rpow_nonneg (ha i) _)
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun i _ => hw i
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hzero : ∀ i : ι, w i * a i = 0 := by
      intro i
      have hterm0 : w i * (a i) ^ ((5 : ℝ) / 2) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          mul_nonneg (hw j) (Real.rpow_nonneg (ha j) _)).mp hA0.symm i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hterm0 with hwi | hai
      · rw [hwi, zero_mul]
      · have : a i = 0 := by
          by_contra hne
          have hpos : 0 < a i := lt_of_le_of_ne (ha i) (Ne.symm hne)
          linarith [Real.rpow_pos_of_pos hpos ((5 : ℝ) / 2)]
        rw [this, mul_zero]
    rw [Finset.sum_eq_zero fun i _ => hzero i]
    positivity
  rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
  · have hzero : ∀ i : ι, w i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hw j).mp hB0.symm i (Finset.mem_univ i)
    simp [hzero]; positivity
  have hstep : ∀ i : ι, w i * (a i / (A ^ ((2 : ℝ) / 5) / B ^ ((2 : ℝ) / 5))) ≤
      (2 / 5 : ℝ) * (w i * (a i) ^ ((5 : ℝ) / 2) / (A / B)) + (3 / 5 : ℝ) * w i := by
    intro i
    have hy := Real.geom_mean_le_arith_mean2_weighted
      (w₁ := 2 / 5) (w₂ := 3 / 5) (p₁ := (a i) ^ ((5 : ℝ) / 2) / (A / B)) (p₂ := 1)
      (by norm_num) (by norm_num)
      (div_nonneg (Real.rpow_nonneg (ha i) _) (div_pos hA_pos hB_pos).le) zero_le_one (by norm_num)
    have hpow : ((a i) ^ ((5 : ℝ) / 2) / (A / B)) ^ ((2 : ℝ) / 5) =
        a i / (A ^ ((2 : ℝ) / 5) / B ^ ((2 : ℝ) / 5)) := by
      rw [Real.div_rpow (Real.rpow_nonneg (ha i) _) (div_pos hA_pos hB_pos).le,
        Real.div_rpow hA_pos.le hB_pos.le, ← Real.rpow_mul (ha i)]
      norm_num
    rw [hpow, Real.one_rpow, mul_one, mul_one] at hy
    have hmul := mul_le_mul_of_nonneg_left hy (hw i)
    have hrew : w i * ((2 / 5 : ℝ) * (a i ^ ((5 : ℝ) / 2) / (A / B)) + 3 / 5) =
        (2 / 5 : ℝ) * (w i * (a i) ^ ((5 : ℝ) / 2) / (A / B)) + (3 / 5 : ℝ) * w i := by ring
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hL : ∑ i : ι, w i * (a i / (A ^ ((2 : ℝ) / 5) / B ^ ((2 : ℝ) / 5))) =
      (∑ i : ι, w i * a i) / (A ^ ((2 : ℝ) / 5) / B ^ ((2 : ℝ) / 5)) := by
    simp_rw [div_eq_mul_inv]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hR1 : ∑ i : ι, w i * (a i) ^ ((5 : ℝ) / 2) / (A / B) = B := by
    have hdiv : ∑ i : ι, w i * (a i) ^ ((5 : ℝ) / 2) / (A / B) = A / (A / B) := by
      have h1 : ∀ i : ι, w i * (a i) ^ ((5 : ℝ) / 2) / (A / B) =
          (w i * (a i) ^ ((5 : ℝ) / 2)) * (A / B)⁻¹ := fun _ => div_eq_mul_inv _ _
      simp_rw [h1, ← Finset.sum_mul, ← div_eq_mul_inv]
      rfl
    rw [hdiv]
    field_simp [ne_of_gt hA_pos, ne_of_gt hB_pos]
  rw [hL, hR1] at hsum
  have hsum2 : (∑ i : ι, w i * a i) / (A ^ ((2 : ℝ) / 5) / B ^ ((2 : ℝ) / 5)) ≤ B := by linarith
  have hdiv_pos : 0 < A ^ ((2 : ℝ) / 5) / B ^ ((2 : ℝ) / 5) := by positivity
  have hmul := (div_le_iff₀ hdiv_pos).mp hsum2
  have hB_pow : B * (A ^ ((2 : ℝ) / 5) / B ^ ((2 : ℝ) / 5)) =
      A ^ ((2 : ℝ) / 5) * B ^ ((3 : ℝ) / 5) := by
    have h1 : B / B ^ ((2 : ℝ) / 5) = B ^ ((3 : ℝ) / 5) := by
      conv_lhs => arg 1; rw [← Real.rpow_one B]
      rw [← Real.rpow_sub hB_pos]
      norm_num
    calc B * (A ^ ((2 : ℝ) / 5) / B ^ ((2 : ℝ) / 5))
        = A ^ ((2 : ℝ) / 5) * (B / B ^ ((2 : ℝ) / 5)) := by ring
      _ = A ^ ((2 : ℝ) / 5) * B ^ ((3 : ℝ) / 5) := by rw [h1]
  linarith

/-! ### Private Helpers: Period Integrals & Continuous Bessel Identity -/

private lemma interval_cos_period_zero {ω : ℝ} (hω : 0 < ω) (φ : ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / ω), Real.cos (ω * t + φ) = 0 := by
  set T := 2 * Real.pi / ω
  have hω0 : ω ≠ 0 := ne_of_gt hω
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun x : ℝ => (1 / ω) * Real.sin (ω * x + φ)) (Real.cos (ω * t + φ)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => ω * x + φ) ω t := by
      have := (w_hasDerivAt_const_mul_id ω t).add (hasDerivAt_const t φ)
      rwa [add_zero] at this
    have h2 := ((Real.hasDerivAt_sin (ω * t + φ)).comp t h1).const_mul (1 / ω)
    have hv : (1 / ω) * (Real.cos (ω * t + φ) * ω) = Real.cos (ω * t + φ) := by
      field_simp [hω0]
    rwa [hv] at h2
  have hint : IntervalIntegrable (fun t => Real.cos (ω * t + φ)) volume 0 T :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hper : ω * T + φ = (ω * 0 + φ) + 2 * Real.pi := by
    simp only [T]; field_simp [hω0]; ring
  rw [hper, Real.sin_add_two_pi, sub_self]

private lemma interval_abs_cos_half_period {ω : ℝ} (hω : 0 < ω) (φ : ℝ) :
    ∫ t in (0 : ℝ)..(Real.pi / ω), |Real.cos (ω * t + φ)| = 2 / ω := by
  set U := Real.pi / ω
  have hω0 : ω ≠ 0 := ne_of_gt hω
  have hsub := intervalIntegral.integral_comp_mul_add
    (f := fun x => |Real.cos x|) (a := 0) (b := U) hω0 φ
  have h0 : ω * 0 + φ = φ := by ring
  have h1 : ω * U + φ = φ + Real.pi := by simp only [U]; field_simp [hω0]; ring
  rw [h0, h1, smul_eq_mul] at hsub
  have hper : Function.Periodic (fun x => |Real.cos x|) Real.pi := by
    intro x; simp [Real.cos_add_pi]
  have hpi := hper.intervalIntegral_add_eq φ 0
  rw [zero_add] at hpi
  have hzero_pi : ∫ x in (0 : ℝ)..Real.pi, |Real.cos x| = 2 := by
    have hcont : Continuous (fun x => |Real.cos x|) := continuous_abs.comp Real.continuous_cos
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
      (hcont.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)
    have hI1 : ∫ x in (0 : ℝ)..(Real.pi / 2), |Real.cos x| = 1 := by
      have heq : ∫ x in (0 : ℝ)..(Real.pi / 2), |Real.cos x| =
          ∫ x in (0 : ℝ)..(Real.pi / 2), Real.cos x := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le (by positivity)] at hx
        exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩)
      rw [heq, integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
    have hI2 : ∫ x in (Real.pi / 2)..Real.pi, |Real.cos x| = 1 := by
      have heq : ∫ x in (Real.pi / 2)..Real.pi, |Real.cos x| =
          ∫ x in (Real.pi / 2)..Real.pi, -Real.cos x := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
        exact abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le hx.1 (by linarith [hx.2, Real.pi_pos]))
      rw [heq, intervalIntegral.integral_neg, integral_cos, Real.sin_pi, Real.sin_pi_div_two]
      ring
    linarith
  rw [hpi, hzero_pi] at hsub
  rw [hsub]; ring

private lemma interval_abs_cos_full_period {ω : ℝ} (hω : 0 < ω) (φ : ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / ω), |Real.cos (ω * t + φ)| = 4 / ω := by
  set U := Real.pi / ω
  set T := 2 * Real.pi / ω
  have hcont : Continuous (fun t => |Real.cos (ω * t + φ)|) :=
    continuous_abs.comp (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 U) (hcont.intervalIntegrable (μ := volume) U T)
  have h2nd : ∫ t in U..T, |Real.cos (ω * t + φ)| = ∫ t in (0 : ℝ)..U, |Real.cos (ω * t + φ)| := by
    have hsub := intervalIntegral.integral_comp_add_right (fun t => |Real.cos (ω * t + φ)|) U (a := 0) (b := U)
    rw [zero_add, show U + U = T by simp only [U, T]; ring] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have harg : ω * (t + U) + φ = (ω * t + φ) + Real.pi := by
      simp only [U]; field_simp [ne_of_gt hω]; ring
    rw [harg, Real.cos_add_pi, abs_neg]
  rw [h2nd, interval_abs_cos_half_period hω φ] at hsplit
  have h4 : 2 / ω + 2 / ω = 4 / ω := by ring
  linarith

private lemma trig_bessel_interval {L ω : ℝ} (hL : 0 < L) (hω : 0 < ω)
    (hL_eq : L = Real.pi / ω ∨ L = 2 * Real.pi / ω)
    {h : ℝ → ℝ} (hh : Continuous h) :
    let a := (2 / L) * ∫ t in (0 : ℝ)..L, Real.cos (ω * t) * h t
    let b := -(2 / L) * ∫ t in (0 : ℝ)..L, Real.sin (ω * t) * h t
    (1 / L) * ∫ t in (0 : ℝ)..L, (h t - (a * Real.cos (ω * t) - b * Real.sin (ω * t))) ^ 2 =
      (1 / L) * (∫ t in (0 : ℝ)..L, (h t) ^ 2) - (a ^ 2 + b ^ 2) / 2 := by
  intro a b
  have hL0 : L ≠ 0 := ne_of_gt hL
  have hω0 : ω ≠ 0 := ne_of_gt hω
  have hsin2L : Real.sin (2 * ω * L) = 0 := by
    rcases hL_eq with rfl | rfl
    · rw [show 2 * ω * (Real.pi / ω) = 2 * Real.pi by field_simp [hω0], Real.sin_two_pi]
    · rw [show 2 * ω * (2 * Real.pi / ω) = 0 + ((2 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; field_simp [hω0]; ring]
      rw [Real.sin_add_int_mul_two_pi, Real.sin_zero]
  have hcos2L : Real.cos (2 * ω * L) = 1 := by
    rcases hL_eq with rfl | rfl
    · rw [show 2 * ω * (Real.pi / ω) = 2 * Real.pi by field_simp [hω0], Real.cos_two_pi]
    · rw [show 2 * ω * (2 * Real.pi / ω) = 0 + ((2 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; field_simp [hω0]; ring]
      rw [Real.cos_add_int_mul_two_pi, Real.cos_zero]
  have hcos_sq : ∫ t in (0 : ℝ)..L, Real.cos (ω * t) ^ 2 = L / 2 := by
    have hpt : ∀ t, Real.cos (ω * t) ^ 2 = (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * ω * t) := by
      intro t; have := Real.cos_two_mul (ω * t); rw [show 2 * (ω * t) = 2 * ω * t by ring] at this; linarith
    simp_rw [hpt]
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt (fun x : ℝ => (1 / (4 * ω)) * Real.sin (2 * ω * x)) ((1 / 2 : ℝ) * Real.cos (2 * ω * t)) t := by
      intro t _
      have h2 := ((Real.hasDerivAt_sin (2 * ω * t)).comp t (w_hasDerivAt_const_mul_id (2 * ω) t)).const_mul (1 / (4 * ω))
      have hv : (1 / (4 * ω)) * (Real.cos (2 * ω * t) * (2 * ω)) = (1 / 2 : ℝ) * Real.cos (2 * ω * t) := by
        field_simp [hω0]; ring
      rwa [hv] at h2
    have hi : IntervalIntegrable (fun t => (1 / 2 : ℝ) * Real.cos (2 * ω * t)) volume 0 L :=
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 L
    rw [intervalIntegral.integral_add intervalIntegrable_const hi, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,
      hsin2L, mul_zero, mul_zero, Real.sin_zero]
    ring
  have hsin_sq : ∫ t in (0 : ℝ)..L, Real.sin (ω * t) ^ 2 = L / 2 := by
    have hpt : ∀ t, Real.sin (ω * t) ^ 2 = 1 - Real.cos (ω * t) ^ 2 := fun t => by
      linarith [Real.sin_sq_add_cos_sq (ω * t)]
    have hc_int : IntervalIntegrable (fun t => Real.cos (ω * t) ^ 2) volume 0 L :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable 0 L
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub intervalIntegrable_const hc_int,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, hcos_sq]
    ring
  have hcs : ∫ t in (0 : ℝ)..L, Real.cos (ω * t) * Real.sin (ω * t) = 0 := by
    have hpt : ∀ t, Real.cos (ω * t) * Real.sin (ω * t) = (1 / 2 : ℝ) * Real.sin (2 * ω * t) := by
      intro t; have := Real.sin_two_mul (ω * t); rw [show 2 * (ω * t) = 2 * ω * t by ring] at this; linarith
    simp_rw [hpt]
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt (fun x : ℝ => -(1 / (4 * ω)) * Real.cos (2 * ω * x)) ((1 / 2 : ℝ) * Real.sin (2 * ω * t)) t := by
      intro t _
      have h2 := ((Real.hasDerivAt_cos (2 * ω * t)).comp t (w_hasDerivAt_const_mul_id (2 * ω) t)).const_mul (-(1 / (4 * ω)))
      have hv : -(1 / (4 * ω)) * (-Real.sin (2 * ω * t) * (2 * ω)) = (1 / 2 : ℝ) * Real.sin (2 * ω * t) := by
        field_simp [hω0]; ring
      rwa [hv] at h2
    have hi : IntervalIntegrable (fun t => (1 / 2 : ℝ) * Real.sin (2 * ω * t)) volume 0 L :=
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 L
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, hcos2L, mul_zero, Real.cos_zero]
    ring
  have hexp : ∀ t, (h t - (a * Real.cos (ω * t) - b * Real.sin (ω * t))) ^ 2 =
      ((h t) ^ 2 + (-2 * a) * (Real.cos (ω * t) * h t) + (2 * b) * (Real.sin (ω * t) * h t)) +
      (a ^ 2 * Real.cos (ω * t) ^ 2 + b ^ 2 * Real.sin (ω * t) ^ 2 +
        (-2 * a * b) * (Real.cos (ω * t) * Real.sin (ω * t))) := fun _ => by ring
  simp_rw [hexp]
  have hc1 : Continuous (fun t => (h t) ^ 2) := hh.pow 2
  have hc2 : Continuous (fun t => (-2 * a) * (Real.cos (ω * t) * h t)) :=
    continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hh)
  have hc3 : Continuous (fun t => (2 * b) * (Real.sin (ω * t) * h t)) :=
    continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hh)
  have hc4 : Continuous (fun t => a ^ 2 * Real.cos (ω * t) ^ 2) :=
    continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2)
  have hc5 : Continuous (fun t => b ^ 2 * Real.sin (ω * t) ^ 2) :=
    continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2)
  have hc6 : Continuous (fun t => (-2 * a * b) * (Real.cos (ω * t) * Real.sin (ω * t))) :=
    continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  have hi12 : IntervalIntegrable (fun t => (h t) ^ 2 + (-2 * a) * (Real.cos (ω * t) * h t)) volume 0 L :=
    (hc1.add hc2).intervalIntegrable 0 L
  have hi123 : IntervalIntegrable
      (fun t => (h t) ^ 2 + (-2 * a) * (Real.cos (ω * t) * h t) + (2 * b) * (Real.sin (ω * t) * h t)) volume 0 L :=
    ((hc1.add hc2).add hc3).intervalIntegrable 0 L
  have hi45 : IntervalIntegrable (fun t => a ^ 2 * Real.cos (ω * t) ^ 2 + b ^ 2 * Real.sin (ω * t) ^ 2) volume 0 L :=
    (hc4.add hc5).intervalIntegrable 0 L
  have hi456 : IntervalIntegrable
      (fun t => a ^ 2 * Real.cos (ω * t) ^ 2 + b ^ 2 * Real.sin (ω * t) ^ 2 +
        (-2 * a * b) * (Real.cos (ω * t) * Real.sin (ω * t))) volume 0 L :=
    ((hc4.add hc5).add hc6).intervalIntegrable 0 L
  rw [intervalIntegral.integral_add hi123 hi456,
    intervalIntegral.integral_add hi12 (hc3.intervalIntegrable 0 L),
    intervalIntegral.integral_add (hc1.intervalIntegrable 0 L) (hc2.intervalIntegrable 0 L),
    intervalIntegral.integral_add hi45 (hc6.intervalIntegrable 0 L),
    intervalIntegral.integral_add (hc4.intervalIntegrable 0 L) (hc5.intervalIntegrable 0 L),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hcos_sq, hsin_sq, hcs]
  have ha_int : ∫ t in (0 : ℝ)..L, Real.cos (ω * t) * h t = (L / 2) * a := by
    simp only [a]; field_simp [hL0]
  have hb_int : ∫ t in (0 : ℝ)..L, Real.sin (ω * t) * h t = -(L / 2) * b := by
    simp only [b]; field_simp [hL0]
  rw [ha_int, hb_int]
  field_simp [hL0]; ring

private lemma trig_bessel_le {L ω : ℝ} (hL : 0 < L) (hω : 0 < ω)
    (hL_eq : L = Real.pi / ω ∨ L = 2 * Real.pi / ω)
    {h : ℝ → ℝ} (hh : Continuous h) :
    ((2 / L) * ∫ t in (0 : ℝ)..L, Real.cos (ω * t) * h t) ^ 2 +
    (-(2 / L) * ∫ t in (0 : ℝ)..L, Real.sin (ω * t) * h t) ^ 2 ≤
      (2 / L) * ∫ t in (0 : ℝ)..L, (h t) ^ 2 := by
  have hid := trig_bessel_interval hL hω hL_eq hh
  dsimp only at hid
  have hnn : 0 ≤ (1 / L) * ∫ t in (0 : ℝ)..L,
      (h t - (((2 / L) * ∫ s in (0 : ℝ)..L, Real.cos (ω * s) * h s) * Real.cos (ω * t) -
        (-(2 / L) * ∫ s in (0 : ℝ)..L, Real.sin (ω * s) * h s) * Real.sin (ω * t))) ^ 2 :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hL.le fun _ _ => sq_nonneg _)
  have h2 : 0 ≤ 2 * ((1 / L) * (∫ t in (0 : ℝ)..L, (h t) ^ 2) -
      (((2 / L) * ∫ t in (0 : ℝ)..L, Real.cos (ω * t) * h t) ^ 2 +
       (-(2 / L) * ∫ t in (0 : ℝ)..L, Real.sin (ω * t) * h t) ^ 2) / 2) := by
    linarith
  have hrew : 2 * ((1 / L) * (∫ t in (0 : ℝ)..L, (h t) ^ 2)) = (2 / L) * ∫ t in (0 : ℝ)..L, (h t) ^ 2 := by ring
  linarith

/-! ### Private Helpers: Factored One-Period Core Estimates -/

section OnePeriodCore

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (M : FiniteMarkovChain ι)

private lemma onePeriod_path_estimates
    (f : ι → ℝ) (ω : ℝ) (hω : 0 < ω) (hV : 0 < variance M f) :
    let g := centered M f
    let V := variance M f
    let C := autocov M f
    let T := 2 * Real.pi / ω
    let η := onePeriodEta C V T
    let τ := onePeriodTau η
    let δ := onePeriodDelta C V ω T
    let K0 := onePeriodK0 C V ω T
    let X : ι → ℝ := fun i => (2 / T) * ∫ t in (0 : ℝ)..T, Real.cos (ω * t) * semigroupApply M t g i
    let Y : ι → ℝ := fun i => -(2 / T) * ∫ t in (0 : ℝ)..T, Real.sin (ω * t) * semigroupApply M t g i
    let E := normSqPi M X + normSqPi M Y
    (0 ≤ η ∧ 0 ≤ δ) ∧
    (E ≤ 2 * V) ∧
    (2 * V * (1 - δ - 2 * η) ≤ E) ∧
    (0 < η → η < 1 → 2 * V * (1 - δ - τ) ≤ E) ∧
    (0 < η → η < 1 → |V * K0 - innerPi M (fun i => -Y i) (fun i => semigroupApply M T g i - g i)| ≤
      Real.sqrt 2 * V * τ) ∧
    (∑ i : ι, M.pi i * ((1 / T) * ∫ t in (0 : ℝ)..T,
      (semigroupApply M t g i - (X i * Real.cos (ω * t) - Y i * Real.sin (ω * t))) ^ 2) ≤ V * δ) := by
  intro g V C T η τ δ K0 X Y E
  have hT : 0 < T := div_pos (by positivity) hω
  have hT0 : T ≠ 0 := ne_of_gt hT
  have hV0 : V ≠ 0 := ne_of_gt hV
  have hω0 : ω ≠ 0 := ne_of_gt hω
  have hωT : ω * T = 2 * Real.pi := by simp only [T]; field_simp [hω0]
  have hη_nn : 0 ≤ η := by
    have hCT : |C T| ≤ V := w_autocov_abs_le M f hT.le
    have hle : C T / V ≤ 1 := (div_le_one hV).mpr (le_trans (le_abs_self _) hCT)
    unfold η onePeriodEta; linarith
  have hPT_ge_2η : V - normSqPi M (semigroupApply M T g) ≤ 2 * V * η := by
    rcases le_or_gt η 1 with hη1 | hη1
    · have hCT : C T = V * (1 - η) := by unfold η onePeriodEta; field_simp [hV0]; ring
      have hcs := w_innerPi_cauchy_schwarz M g (semigroupApply M T g)
      have hCeq : innerPi M g (semigroupApply M T g) = C T := rfl
      have hVeq : normSqPi M g = V := rfl
      rw [hCeq, hCT, hVeq] at hcs
      have hPT_ge : V * (1 - η) ^ 2 ≤ normSqPi M (semigroupApply M T g) := by nlinarith
      nlinarith [sq_nonneg η]
    · nlinarith [w_normSqPi_nonneg M (semigroupApply M T g)]
  have hPT_ge_τ : 0 < η → η < 1 → V - normSqPi M (semigroupApply M T g) ≤ V * τ := by
    intro _ _
    have hCT : C T = V * (1 - η) := by unfold η onePeriodEta; field_simp [hV0]; ring
    have hcs := w_innerPi_cauchy_schwarz M g (semigroupApply M T g)
    have hCeq : innerPi M g (semigroupApply M T g) = C T := rfl
    have hVeq : normSqPi M g = V := rfl
    rw [hCeq, hCT, hVeq] at hcs
    have hPT_ge : V * (1 - η) ^ 2 ≤ normSqPi M (semigroupApply M T g) := by nlinarith
    unfold τ onePeriodTau; nlinarith
  -- Riemann-sum grid tsK on [0, T]
  let tsK : (K : ℕ) → Fin (K + 1) → ℝ := fun K r => (r : ℝ) * (T / (K : ℝ))
  have htsK_mono : ∀ K : ℕ, Monotone (tsK K) := fun K r s hrs =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hrs) (div_nonneg hT.le (Nat.cast_nonneg K))
  let X0K : (K : ℕ) → (Fin (K + 1) → ι) → ℝ := fun K x =>
    (2 / (K : ℝ)) * ∑ r : Fin K, Real.cos (ω * tsK K r.castSucc) * g (x r.castSucc)
  let Y0K : (K : ℕ) → (Fin (K + 1) → ι) → ℝ := fun K x =>
    -(2 / (K : ℝ)) * ∑ r : Fin K, Real.sin (ω * tsK K r.castSucc) * g (x r.castSucc)
  let XK : (K : ℕ) → ι → ℝ := fun K i =>
    (2 / (K : ℝ)) * ∑ r : Fin K, Real.cos (ω * tsK K r.castSucc) * semigroupApply M (tsK K r.castSucc) g i
  let YK : (K : ℕ) → ι → ℝ := fun K i =>
    -(2 / (K : ℝ)) * ∑ r : Fin K, Real.sin (ω * tsK K r.castSucc) * semigroupApply M (tsK K r.castSucc) g i
  have hcond_X : ∀ K : ℕ, ∀ h : ι → ℝ,
      ∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x * h (x 0) * X0K K x = innerPi M h (XK K) := by
    intro K h
    have hL : (∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x * h (x 0) * X0K K x) =
        (2 / (K : ℝ)) * ∑ r : Fin K, Real.cos (ω * tsK K r.castSucc) *
          ∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x * h (x 0) * g (x r.castSucc) := by
      simp only [X0K]
      have h1 : ∀ x : Fin (K + 1) → ι, pathProb M (tsK K) x * h (x 0) *
            ((2 / (K : ℝ)) * ∑ r : Fin K, Real.cos (ω * tsK K r.castSucc) * g (x r.castSucc)) =
          ∑ r : Fin K, (2 / (K : ℝ)) * (Real.cos (ω * tsK K r.castSucc) *
            (pathProb M (tsK K) x * h (x 0) * g (x r.castSucc))) := by
        intro x; rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hL]
    have hpair : ∀ r : Fin K,
        ∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x * h (x 0) * g (x r.castSucc) =
        innerPi M h (semigroupApply M (tsK K r.castSucc) g) := fun r => by
      have h0 : tsK K 0 = 0 := by simp [tsK]
      simpa [h0] using pathProb_expect_pair M (tsK K) (Fin.zero_le r.castSucc) h g
    simp_rw [hpair, innerPi]
    have hR : (2 / (K : ℝ)) * ∑ r : Fin K, Real.cos (ω * tsK K r.castSucc) *
          ∑ i : ι, M.pi i * h i * semigroupApply M (tsK K r.castSucc) g i =
        ∑ r : Fin K, ∑ i : ι, M.pi i * h i *
          ((2 / (K : ℝ)) * (Real.cos (ω * tsK K r.castSucc) * semigroupApply M (tsK K r.castSucc) g i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [XK]; rw [Finset.mul_sum, Finset.mul_sum]
  have hcond_Y : ∀ K : ℕ, ∀ h : ι → ℝ,
      ∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x * h (x 0) * Y0K K x = innerPi M h (YK K) := by
    intro K h
    have hL : (∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x * h (x 0) * Y0K K x) =
        -(2 / (K : ℝ)) * ∑ r : Fin K, Real.sin (ω * tsK K r.castSucc) *
          ∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x * h (x 0) * g (x r.castSucc) := by
      simp only [Y0K]
      have h1 : ∀ x : Fin (K + 1) → ι, pathProb M (tsK K) x * h (x 0) *
            (-(2 / (K : ℝ)) * ∑ r : Fin K, Real.sin (ω * tsK K r.castSucc) * g (x r.castSucc)) =
          ∑ r : Fin K, -(2 / (K : ℝ)) * (Real.sin (ω * tsK K r.castSucc) *
            (pathProb M (tsK K) x * h (x 0) * g (x r.castSucc))) := by
        intro x; rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hL]
    have hpair : ∀ r : Fin K,
        ∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x * h (x 0) * g (x r.castSucc) =
        innerPi M h (semigroupApply M (tsK K r.castSucc) g) := fun r => by
      have h0 : tsK K 0 = 0 := by simp [tsK]
      simpa [h0] using pathProb_expect_pair M (tsK K) (Fin.zero_le r.castSucc) h g
    simp_rw [hpair, innerPi]
    have hR : -(2 / (K : ℝ)) * ∑ r : Fin K, Real.sin (ω * tsK K r.castSucc) *
          ∑ i : ι, M.pi i * h i * semigroupApply M (tsK K r.castSucc) g i =
        ∑ r : Fin K, ∑ i : ι, M.pi i * h i *
          (-(2 / (K : ℝ)) * (Real.sin (ω * tsK K r.castSucc) * semigroupApply M (tsK K r.castSucc) g i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [YK]; rw [Finset.mul_sum, Finset.mul_sum]
  have hdisc_proj : ∀ {K : ℕ}, 3 ≤ K → ∀ y : Fin K → ℝ,
      let a := (2 / (K : ℝ)) * ∑ r : Fin K, Real.cos (ω * tsK K r.castSucc) * y r
      let b := -(2 / (K : ℝ)) * ∑ r : Fin K, Real.sin (ω * tsK K r.castSucc) * y r
      (1 / (K : ℝ)) * ∑ r : Fin K,
          (y r - (a * Real.cos (ω * tsK K r.castSucc) - b * Real.sin (ω * tsK K r.castSucc))) ^ 2 =
        (1 / (K : ℝ)) * (∑ r : Fin K, (y r) ^ 2) - (a ^ 2 + b ^ 2) / 2 := by
    intro K hK y a b
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hK0 : (K : ℝ) ≠ 0 := ne_of_gt hKpos
    have harg : ∀ r : Fin K, ω * tsK K r.castSucc = 2 * Real.pi * (r : ℝ) / (K : ℝ) := by
      intro r; simp only [tsK, Fin.val_castSucc, T]; field_simp [hω0, hK0]
    have ⟨hc2, hs2, hcs⟩ := discrete_trig_orthog hK
    have hc2' : ∑ r : Fin K, Real.cos (ω * tsK K r.castSucc) ^ 2 = (K : ℝ) / 2 := by
      simp_rw [harg]; exact hc2
    have hs2' : ∑ r : Fin K, Real.sin (ω * tsK K r.castSucc) ^ 2 = (K : ℝ) / 2 := by
      simp_rw [harg]; exact hs2
    have hcs' : ∑ r : Fin K, Real.cos (ω * tsK K r.castSucc) * Real.sin (ω * tsK K r.castSucc) = 0 := by
      simp_rw [harg]; exact hcs
    have hexp : ∀ r : Fin K,
        (y r - (a * Real.cos (ω * tsK K r.castSucc) - b * Real.sin (ω * tsK K r.castSucc))) ^ 2 =
        ((y r) ^ 2 + (-2 * a) * (Real.cos (ω * tsK K r.castSucc) * y r) +
          (2 * b) * (Real.sin (ω * tsK K r.castSucc) * y r)) +
        (a ^ 2 * Real.cos (ω * tsK K r.castSucc) ^ 2 +
          b ^ 2 * Real.sin (ω * tsK K r.castSucc) ^ 2 +
          (-2 * a * b) * (Real.cos (ω * tsK K r.castSucc) * Real.sin (ω * tsK K r.castSucc))) :=
      fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hc2', hs2', hcs']
    have ha_s : ∑ r : Fin K, Real.cos (ω * tsK K r.castSucc) * y r = ((K : ℝ) / 2) * a := by
      simp only [a]; field_simp [hK0]
    have hb_s : ∑ r : Fin K, Real.sin (ω * tsK K r.castSucc) * y r = -((K : ℝ) / 2) * b := by
      simp only [b]; field_simp [hK0]
    rw [ha_s, hb_s]
    field_simp [hK0]; ring
  have hE0K : ∀ K : ℕ, 3 ≤ K →
      ∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x * (X0K K x ^ 2 + Y0K K x ^ 2) =
      (4 / (K : ℝ) ^ 2) * ∑ r : Fin K, ∑ s : Fin K,
        Real.cos (ω * (tsK K r.castSucc - tsK K s.castSucc)) *
          C |tsK K r.castSucc - tsK K s.castSucc| := by
    intro K _
    have hstep : ∀ x : Fin (K + 1) → ι,
        pathProb M (tsK K) x * (X0K K x ^ 2 + Y0K K x ^ 2) =
        ∑ r : Fin K, ∑ s : Fin K, (4 / (K : ℝ) ^ 2) *
          (Real.cos (ω * (tsK K r.castSucc - tsK K s.castSucc)) *
            (pathProb M (tsK K) x * g (x r.castSucc) * g (x s.castSucc))) := by
      intro x
      have hxy : X0K K x ^ 2 + Y0K K x ^ 2 =
          (4 / (K : ℝ) ^ 2) * ∑ r : Fin K, ∑ s : Fin K,
            Real.cos (ω * (tsK K r.castSucc - tsK K s.castSucc)) * g (x r.castSucc) * g (x s.castSucc) := by
        simp only [X0K, Y0K]
        rw [mul_pow, mul_pow, neg_sq, ← mul_add, show (2 / (K : ℝ)) ^ 2 = 4 / (K : ℝ) ^ 2 by ring]
        congr 1
        rw [sq, sq, Finset.sum_mul, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hcos := Real.cos_sub (ω * tsK K r.castSucc) (ω * tsK K s.castSucc)
        rw [show ω * tsK K r.castSucc - ω * tsK K s.castSucc =
          ω * (tsK K r.castSucc - tsK K s.castSucc) by ring] at hcos
        rw [hcos]; ring
      rw [hxy, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    have hsw2 : ∀ r : Fin K,
        ∑ x : Fin (K + 1) → ι, ∑ s : Fin K, (4 / (K : ℝ) ^ 2) *
          (Real.cos (ω * (tsK K r.castSucc - tsK K s.castSucc)) *
            (pathProb M (tsK K) x * g (x r.castSucc) * g (x s.castSucc))) =
        (4 / (K : ℝ) ^ 2) * ∑ s : Fin K,
          Real.cos (ω * (tsK K r.castSucc - tsK K s.castSucc)) *
            ∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x * g (x r.castSucc) * g (x s.castSucc) := by
      intro r
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    simp_rw [hsw2, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [pathProb_expect_pair_abs M (htsK_mono K) r.castSucc s.castSucc g, abs_sub_comm]
    rfl
  have hE0K_tend : Tendsto (fun K : ℕ =>
      (4 / (K : ℝ) ^ 2) * ∑ r : Fin K, ∑ s : Fin K,
        Real.cos (ω * (tsK K r.castSucc - tsK K s.castSucc)) *
          C |tsK K r.castSucc - tsK K s.castSucc|)
      atTop (nhds (2 * V * (1 - δ))) := by
    have hψ : ContinuousOn (fun p : ℝ × ℝ => Real.cos (ω * (p.1 - p.2)) * C |p.1 - p.2|)
        (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
      ((Real.continuous_cos.comp (continuous_const.mul (continuous_fst.sub continuous_snd))).mul
        ((autocov_continuous M f).comp (continuous_abs.comp (continuous_fst.sub continuous_snd)))).continuousOn
    have hr := (riemann_sum_2d_tendsto hT hψ).const_mul (4 / T ^ 2)
    have hlim : (4 / T ^ 2) * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T,
        Real.cos (ω * (t - s)) * C |t - s| = 2 * V * (1 - δ) := by
      unfold δ onePeriodDelta; field_simp [hV0, hT0]; ring
    rw [hlim] at hr
    refine Tendsto.congr' ?_ hr
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [tsK, Fin.val_castSucc, ← mul_assoc]
    congr 1; field_simp [hT0, hK0]
  have hXK_tend : ∀ i : ι, Tendsto (fun K : ℕ => XK K i) atTop (nhds (X i)) := by
    intro i
    have hφ : ContinuousOn (fun t => Real.cos (ω * t) * semigroupApply M t g i) (Set.Icc 0 T) :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (continuous_semigroupApply M g i)).continuousOn
    have hr := (riemann_sum_1d_tendsto hT hφ).const_mul (2 / T)
    refine Tendsto.congr' ?_ hr
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [XK, tsK, Fin.val_castSucc, ← mul_assoc]
    congr 1; field_simp [hT0, hK0]
  have hYK_tend : ∀ i : ι, Tendsto (fun K : ℕ => YK K i) atTop (nhds (Y i)) := by
    intro i
    have hφ : ContinuousOn (fun t => Real.sin (ω * t) * semigroupApply M t g i) (Set.Icc 0 T) :=
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
        (continuous_semigroupApply M g i)).continuousOn
    have hr := (riemann_sum_1d_tendsto hT hφ).const_mul (-(2 / T))
    refine Tendsto.congr' ?_ hr
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [YK, tsK, Fin.val_castSucc, ← mul_assoc]
    congr 1; field_simp [hT0, hK0]
  have hEK_tend : Tendsto (fun K : ℕ => normSqPi M (XK K) + normSqPi M (YK K)) atTop (nhds E) := by
    unfold E normSqPi innerPi
    refine Tendsto.add ?_ ?_
    · exact tendsto_finsetSum _ fun i _ => ((hXK_tend i).const_mul (M.pi i)).mul (hXK_tend i)
    · exact tendsto_finsetSum _ fun i _ => ((hYK_tend i).const_mul (M.pi i)).mul (hYK_tend i)
  have havg_g2 : ∀ K : ℕ, 1 ≤ K →
      ∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x *
        ((1 / (K : ℝ)) * ∑ r : Fin K, g (x r.castSucc) ^ 2) = V := by
    intro K hK
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : ∀ x : Fin (K + 1) → ι, pathProb M (tsK K) x *
          ((1 / (K : ℝ)) * ∑ r : Fin K, g (x r.castSucc) ^ 2) =
        ∑ r : Fin K, (1 / (K : ℝ)) * (pathProb M (tsK K) x * (fun i => g i ^ 2) (x r.castSucc)) := by
      intro x; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ r : Fin K,
        ∑ x : Fin (K + 1) → ι, (1 / (K : ℝ)) * (pathProb M (tsK K) x * (fun i => g i ^ 2) (x r.castSucc)) =
        (1 / (K : ℝ)) * V := by
      intro r
      rw [← Finset.mul_sum, pathProb_expect_single M (tsK K) r.castSucc (fun i => g i ^ 2)]
      congr 1; unfold V variance normSqPi innerPi expPi
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hK0]
  -- (a) 0 ≤ δ
  have hδ_nn : 0 ≤ δ := by
    have hK_le : ∀ K : ℕ, 3 ≤ K →
        (4 / (K : ℝ) ^ 2) * ∑ r : Fin K, ∑ s : Fin K,
          Real.cos (ω * (tsK K r.castSucc - tsK K s.castSucc)) *
            C |tsK K r.castSucc - tsK K s.castSucc| ≤ 2 * V := by
      intro K hK
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      rw [← hE0K K hK]
      have hpt : ∀ x : Fin (K + 1) → ι,
          X0K K x ^ 2 + Y0K K x ^ 2 ≤ 2 * ((1 / (K : ℝ)) * ∑ r : Fin K, g (x r.castSucc) ^ 2) := by
        intro x
        have hid := hdisc_proj hK (fun r => g (x r.castSucc))
        dsimp only at hid
        have hnn : 0 ≤ (1 / (K : ℝ)) * ∑ r : Fin K,
            (g (x r.castSucc) - (X0K K x * Real.cos (ω * tsK K r.castSucc) -
              Y0K K x * Real.sin (ω * tsK K r.castSucc))) ^ 2 :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        linarith
      have hsum : ∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x * (X0K K x ^ 2 + Y0K K x ^ 2) ≤
          2 * ∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x *
            ((1 / (K : ℝ)) * ∑ r : Fin K, g (x r.castSucc) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        have := mul_le_mul_of_nonneg_left (hpt x) (pathProb_nonneg M (htsK_mono K) x)
        linarith
      rw [havg_g2 K (by omega)] at hsum
      exact hsum
    have hlim_le : 2 * V * (1 - δ) ≤ 2 * V :=
      le_of_tendsto hE0K_tend (eventually_atTop.mpr ⟨3, hK_le⟩)
    nlinarith
  -- (b) E ≤ 2 V
  have hE_le : E ≤ 2 * V := by
    have hpt : ∀ i : ι, X i ^ 2 + Y i ^ 2 ≤ (2 / T) * ∫ t in (0 : ℝ)..T, (semigroupApply M t g i) ^ 2 :=
      fun i => trig_bessel_le hT hω (Or.inr rfl) (continuous_semigroupApply M g i)
    have hsum : E ≤ ∑ i : ι, M.pi i * ((2 / T) * ∫ t in (0 : ℝ)..T, (semigroupApply M t g i) ^ 2) := by
      unfold E normSqPi innerPi; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := mul_le_mul_of_nonneg_left (hpt i) (M.hpi_pos i).le
      linarith
    have hR : ∑ i : ι, M.pi i * ((2 / T) * ∫ t in (0 : ℝ)..T, (semigroupApply M t g i) ^ 2) =
        (2 / T) * ∫ t in (0 : ℝ)..T, normSqPi M (semigroupApply M t g) := by
      have h1 : ∀ i : ι, M.pi i * ((2 / T) * ∫ t in (0 : ℝ)..T, (semigroupApply M t g i) ^ 2) =
          (2 / T) * ∫ t in (0 : ℝ)..T, M.pi i * (semigroupApply M t g i) ^ 2 := fun i => by
        rw [intervalIntegral.integral_const_mul]; ring
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      have hfi : ∀ i ∈ (Finset.univ : Finset ι),
          IntervalIntegrable (fun t => M.pi i * (semigroupApply M t g i) ^ 2) volume 0 T := fun i _ =>
        (continuous_const.mul ((continuous_semigroupApply M g i).pow 2)).intervalIntegrable 0 T
      rw [← intervalIntegral.integral_finsetSum hfi]
      congr 1; ext t; unfold normSqPi innerPi
      refine Finset.sum_congr rfl fun i _ => by ring
    have hmono : ∫ t in (0 : ℝ)..T, normSqPi M (semigroupApply M t g) ≤ ∫ _t in (0 : ℝ)..T, V := by
      refine intervalIntegral.integral_mono_on hT.le ?_ intervalIntegrable_const fun t ht =>
        normSqPi_semigroupApply_le M g ht.1
      unfold normSqPi innerPi
      exact (continuous_finsetSum _ fun i _ =>
        (continuous_const.mul (continuous_semigroupApply M g i)).mul
          (continuous_semigroupApply M g i)).intervalIntegrable 0 T
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have hle : (2 / T) * ∫ t in (0 : ℝ)..T, normSqPi M (semigroupApply M t g) ≤ 2 * V := by
      calc (2 / T) * ∫ t in (0 : ℝ)..T, normSqPi M (semigroupApply M t g)
          ≤ (2 / T) * (T * V) := by gcongr
        _ = 2 * V := by field_simp [hT0]
    linarith
  -- (c) Energy loss bound on K ≥ 3
  have hloss_K : ∀ K : ℕ, 3 ≤ K →
      ∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x *
          ((X0K K x - XK K (x 0)) ^ 2 + (Y0K K x - YK K (x 0)) ^ 2) ≤
        2 * (V - normSqPi M (semigroupApply M T g)) := by
    intro K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hK0 : (K : ℝ) ≠ 0 := ne_of_gt hKpos
    have hpt : ∀ x : Fin (K + 1) → ι,
        (X0K K x - XK K (x 0)) ^ 2 + (Y0K K x - YK K (x 0)) ^ 2 ≤
        (2 / (K : ℝ)) * ∑ r : Fin K, (g (x r.castSucc) - semigroupApply M (tsK K r.castSucc) g (x 0)) ^ 2 := by
      intro x
      have hid := hdisc_proj hK (fun r => g (x r.castSucc) - semigroupApply M (tsK K r.castSucc) g (x 0))
      dsimp only at hid
      have ha_eq : (2 / (K : ℝ)) * ∑ r : Fin K, Real.cos (ω * tsK K r.castSucc) *
            (g (x r.castSucc) - semigroupApply M (tsK K r.castSucc) g (x 0)) = X0K K x - XK K (x 0) := by
        simp only [X0K, XK, mul_sub, Finset.sum_sub_distrib]
      have hb_eq : -(2 / (K : ℝ)) * ∑ r : Fin K, Real.sin (ω * tsK K r.castSucc) *
            (g (x r.castSucc) - semigroupApply M (tsK K r.castSucc) g (x 0)) = Y0K K x - YK K (x 0) := by
        simp only [Y0K, YK, mul_sub, Finset.sum_sub_distrib]
      have hnn : 0 ≤ (1 / (K : ℝ)) * ∑ r : Fin K,
          ((g (x r.castSucc) - semigroupApply M (tsK K r.castSucc) g (x 0)) -
            ((X0K K x - XK K (x 0)) * Real.cos (ω * tsK K r.castSucc) -
              (Y0K K x - YK K (x 0)) * Real.sin (ω * tsK K r.castSucc))) ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [ha_eq, hb_eq] at hid
      have h2 : 0 ≤ 2 * ((1 / (K : ℝ)) * (∑ r : Fin K,
            (g (x r.castSucc) - semigroupApply M (tsK K r.castSucc) g (x 0)) ^ 2) -
          ((X0K K x - XK K (x 0)) ^ 2 + (Y0K K x - YK K (x 0)) ^ 2) / 2) := by linarith
      have hrew : 2 * ((1 / (K : ℝ)) * ∑ r : Fin K,
            (g (x r.castSucc) - semigroupApply M (tsK K r.castSucc) g (x 0)) ^ 2) =
          (2 / (K : ℝ)) * ∑ r : Fin K,
            (g (x r.castSucc) - semigroupApply M (tsK K r.castSucc) g (x 0)) ^ 2 := by ring
      linarith
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hpt x) (pathProb_nonneg M (htsK_mono K) x)
    refine le_trans hsum ?_
    have hsw : (∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x *
          ((2 / (K : ℝ)) * ∑ r : Fin K,
            (g (x r.castSucc) - semigroupApply M (tsK K r.castSucc) g (x 0)) ^ 2)) =
        (2 / (K : ℝ)) * ∑ r : Fin K,
          ∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x *
            (g (x r.castSucc) - semigroupApply M (tsK K r.castSucc) g (x 0)) ^ 2 := by
      have h1 : ∀ x : Fin (K + 1) → ι, pathProb M (tsK K) x *
            ((2 / (K : ℝ)) * ∑ r : Fin K,
              (g (x r.castSucc) - semigroupApply M (tsK K r.castSucc) g (x 0)) ^ 2) =
          ∑ r : Fin K, (2 / (K : ℝ)) * (pathProb M (tsK K) x *
            (g (x r.castSucc) - semigroupApply M (tsK K r.castSucc) g (x 0)) ^ 2) := by
        intro x; rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
    rw [hsw]
    have hterm : ∀ r : Fin K,
        ∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x *
            (g (x r.castSucc) - semigroupApply M (tsK K r.castSucc) g (x 0)) ^ 2 =
          V - normSqPi M (semigroupApply M (tsK K r.castSucc) g) := by
      intro r
      have hid := pathProb_cond_sq_identity M (tsK K) (fun x => g (x r.castSucc))
        (semigroupApply M (tsK K r.castSucc) g) (fun h => by
          have h0 : tsK K 0 = 0 := by simp [tsK]
          simpa [h0] using pathProb_expect_pair M (tsK K) (Fin.zero_le r.castSucc) h g)
      rw [hid]
      congr 1
      have hsq := pathProb_expect_single M (tsK K) r.castSucc (fun i => g i ^ 2)
      rw [hsq]; unfold V variance normSqPi innerPi expPi
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hterm]
    have hbound : ∑ r : Fin K, (V - normSqPi M (semigroupApply M (tsK K r.castSucc) g)) ≤
        ∑ _r : Fin K, (V - normSqPi M (semigroupApply M T g)) := by
      refine Finset.sum_le_sum fun r _ => ?_
      have hleT : tsK K r.castSucc ≤ T := by
        simp only [tsK, Fin.val_castSucc]
        have hr : (r : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (le_of_lt r.isLt)
        calc (r : ℝ) * (T / (K : ℝ)) ≤ (K : ℝ) * (T / (K : ℝ)) := by gcongr
          _ = T := mul_div_cancel₀ T hK0
      linarith [normSqPi_semigroupApply_antitone M g hleT]
    calc (2 / (K : ℝ)) * ∑ r : Fin K, (V - normSqPi M (semigroupApply M (tsK K r.castSucc) g))
        ≤ (2 / (K : ℝ)) * ∑ _r : Fin K, (V - normSqPi M (semigroupApply M T g)) := by gcongr
      _ = 2 * (V - normSqPi M (semigroupApply M T g)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hK0]
  have hE_diff_le : 2 * V * (1 - δ) - E ≤ 2 * (V - normSqPi M (semigroupApply M T g)) := by
    have hK_le : ∀ K : ℕ, 3 ≤ K →
        ((4 / (K : ℝ) ^ 2) * ∑ r : Fin K, ∑ s : Fin K,
            Real.cos (ω * (tsK K r.castSucc - tsK K s.castSucc)) *
              C |tsK K r.castSucc - tsK K s.castSucc|) -
          (normSqPi M (XK K) + normSqPi M (YK K)) ≤
        2 * (V - normSqPi M (semigroupApply M T g)) := by
      intro K hK
      rw [← hE0K K hK]
      have hx := pathProb_cond_sq_identity M (tsK K) (X0K K) (XK K) (hcond_X K)
      have hy := pathProb_cond_sq_identity M (tsK K) (Y0K K) (YK K) (hcond_Y K)
      have hcomb : ∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x *
            ((X0K K x - XK K (x 0)) ^ 2 + (Y0K K x - YK K (x 0)) ^ 2) =
          (∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x * (X0K K x ^ 2 + Y0K K x ^ 2)) -
            (normSqPi M (XK K) + normSqPi M (YK K)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [hx, hy]; ring
      linarith [hloss_K K hK]
    exact le_of_tendsto (hE0K_tend.sub hEK_tend) (eventually_atTop.mpr ⟨3, hK_le⟩)
  -- (d) Endpoint covariance bound for Theorem 2(3)
  have hK0_cov : 0 < η → η < 1 →
      |V * K0 - innerPi M (fun i => -Y i) (fun i => semigroupApply M T g i - g i)| ≤
        Real.sqrt 2 * V * τ := by
    intro hη1 hη2
    have hτ_le := hPT_ge_τ hη1 hη2
    have hτ_nn : 0 ≤ τ := by unfold τ onePeriodTau; nlinarith
    have hK_cov : ∀ K : ℕ, 3 ≤ K →
        |(2 / (K : ℝ)) * ∑ r : Fin K, Real.sin (ω * tsK K r.castSucc) *
            (C (T - tsK K r.castSucc) - C (tsK K r.castSucc)) -
          innerPi M (fun i => -YK K i) (fun i => semigroupApply M T g i - g i)| ≤
        Real.sqrt 2 * V * τ := by
      intro K hK
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      have hK0' : (K : ℝ) ≠ 0 := ne_of_gt hKpos
      have hts_last : tsK K (Fin.last K) = T := by
        simp only [tsK, Fin.val_last]; exact mul_div_cancel₀ T hK0'
      have hts_zero : tsK K 0 = 0 := by simp [tsK]
      have hE_path : ∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x *
            (-Y0K K x) * (g (x (Fin.last K)) - g (x 0)) =
          (2 / (K : ℝ)) * ∑ r : Fin K, Real.sin (ω * tsK K r.castSucc) *
            (C (T - tsK K r.castSucc) - C (tsK K r.castSucc)) := by
        have h1 : ∀ x : Fin (K + 1) → ι, pathProb M (tsK K) x *
              (-Y0K K x) * (g (x (Fin.last K)) - g (x 0)) =
            ∑ r : Fin K, (2 / (K : ℝ)) * (Real.sin (ω * tsK K r.castSucc) *
              (pathProb M (tsK K) x * g (x r.castSucc) * g (x (Fin.last K)) -
               pathProb M (tsK K) x * g (x 0) * g (x r.castSucc))) := by
          intro x; simp only [Y0K, neg_mul, neg_neg]
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by ring
        simp_rw [h1]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
          pathProb_expect_pair M (tsK K) (Fin.le_last r.castSucc) g g,
          pathProb_expect_pair M (tsK K) (Fin.zero_le r.castSucc) g g,
          hts_last, hts_zero, sub_zero]
        rfl
      have hdiff_eq :
          (2 / (K : ℝ)) * ∑ r : Fin K, Real.sin (ω * tsK K r.castSucc) *
              (C (T - tsK K r.castSucc) - C (tsK K r.castSucc)) -
            innerPi M (fun i => -YK K i) (fun i => semigroupApply M T g i - g i) =
          ∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x *
            (-(Y0K K x - YK K (x 0))) * (g (x (Fin.last K)) - semigroupApply M T g (x 0)) := by
        rw [← hE_path]
        have hcross1 : ∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x *
              (-YK K (x 0)) * (g (x (Fin.last K)) - g (x 0)) =
            innerPi M (fun i => -YK K i) (fun i => semigroupApply M T g i - g i) := by
          have hex : ∀ x : Fin (K + 1) → ι,
              pathProb M (tsK K) x * (-YK K (x 0)) * (g (x (Fin.last K)) - g (x 0)) =
              pathProb M (tsK K) x * (-YK K (x 0)) * g (x (Fin.last K)) -
              pathProb M (tsK K) x * (-YK K (x 0)) * g (x 0) := fun _ => by ring
          simp_rw [hex, Finset.sum_sub_distrib]
          rw [pathProb_expect_pair M (tsK K) (Fin.zero_le (Fin.last K)) (fun i => -YK K i) g,
            pathProb_expect_pair M (tsK K) (le_refl 0) (fun i => -YK K i) g,
            hts_last, hts_zero, sub_zero, sub_self, semigroupApply_zero]
          unfold innerPi; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        have hcross2 : ∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x *
              (-(Y0K K x - YK K (x 0))) * (semigroupApply M T g (x 0) - g (x 0)) = 0 := by
          have hex : ∀ x : Fin (K + 1) → ι,
              pathProb M (tsK K) x * (-(Y0K K x - YK K (x 0))) *
                (semigroupApply M T g (x 0) - g (x 0)) =
              -(pathProb M (tsK K) x * (semigroupApply M T g (x 0) - g (x 0)) * Y0K K x) +
              pathProb M (tsK K) x * (fun i => (semigroupApply M T g i - g i) * YK K i) (x 0) :=
            fun _ => by ring
          simp_rw [hex, Finset.sum_add_distrib, Finset.sum_neg_distrib]
          rw [hcond_Y K (fun i => semigroupApply M T g i - g i),
            pathProb_expect_single M (tsK K) 0 (fun i => (semigroupApply M T g i - g i) * YK K i)]
          unfold innerPi expPi
          have : ∑ i : ι, M.pi i * ((semigroupApply M T g i - g i) * YK K i) =
              ∑ i : ι, M.pi i * (semigroupApply M T g i - g i) * YK K i :=
            Finset.sum_congr rfl fun i _ => by ring
          rw [this, neg_add_cancel]
        rw [← hcross1]
        have hsub0 : ∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x * (-Y0K K x) * (g (x (Fin.last K)) - g (x 0)) -
            ∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x * (-YK K (x 0)) * (g (x (Fin.last K)) - g (x 0)) =
            (∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x * (-Y0K K x) * (g (x (Fin.last K)) - g (x 0))) -
            (∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x * (-YK K (x 0)) * (g (x (Fin.last K)) - g (x 0))) -
            (∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x * (-(Y0K K x - YK K (x 0))) *
              (semigroupApply M T g (x 0) - g (x 0))) := by rw [hcross2, sub_zero]
        rw [hsub0, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hdiff_eq]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (K + 1) → ι))
        (fun x => Real.sqrt (pathProb M (tsK K) x) * (-(Y0K K x - YK K (x 0))))
        (fun x => Real.sqrt (pathProb M (tsK K) x) * (g (x (Fin.last K)) - semigroupApply M T g (x 0)))
      have hL : ∑ x : Fin (K + 1) → ι,
            (Real.sqrt (pathProb M (tsK K) x) * (-(Y0K K x - YK K (x 0)))) *
            (Real.sqrt (pathProb M (tsK K) x) * (g (x (Fin.last K)) - semigroupApply M T g (x 0))) =
          ∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x * (-(Y0K K x - YK K (x 0))) *
            (g (x (Fin.last K)) - semigroupApply M T g (x 0)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hsq := Real.mul_self_sqrt (pathProb_nonneg M (htsK_mono K) x)
        calc Real.sqrt (pathProb M (tsK K) x) * -(Y0K K x - YK K (x 0)) *
              (Real.sqrt (pathProb M (tsK K) x) * (g (x (Fin.last K)) - semigroupApply M T g (x 0)))
            = (Real.sqrt (pathProb M (tsK K) x) * Real.sqrt (pathProb M (tsK K) x)) *
              (-(Y0K K x - YK K (x 0))) * (g (x (Fin.last K)) - semigroupApply M T g (x 0)) := by ring
          _ = _ := by rw [hsq]
      have hR1 : ∑ x : Fin (K + 1) → ι,
            (Real.sqrt (pathProb M (tsK K) x) * (-(Y0K K x - YK K (x 0)))) ^ 2 ≤
          2 * V * τ := by
        have h1 : ∑ x : Fin (K + 1) → ι,
              (Real.sqrt (pathProb M (tsK K) x) * (-(Y0K K x - YK K (x 0)))) ^ 2 ≤
            ∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x *
              ((X0K K x - XK K (x 0)) ^ 2 + (Y0K K x - YK K (x 0)) ^ 2) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [mul_pow, Real.sq_sqrt (pathProb_nonneg M (htsK_mono K) x), neg_sq]
          nlinarith [pathProb_nonneg M (htsK_mono K) x, sq_nonneg (X0K K x - XK K (x 0))]
        linarith [hloss_K K hK]
      have hR2 : ∑ x : Fin (K + 1) → ι,
            (Real.sqrt (pathProb M (tsK K) x) * (g (x (Fin.last K)) - semigroupApply M T g (x 0))) ^ 2 ≤
          V * τ := by
        have heq : ∑ x : Fin (K + 1) → ι,
              (Real.sqrt (pathProb M (tsK K) x) * (g (x (Fin.last K)) - semigroupApply M T g (x 0))) ^ 2 =
            ∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x *
              (g (x (Fin.last K)) - semigroupApply M T g (x 0)) ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [mul_pow, Real.sq_sqrt (pathProb_nonneg M (htsK_mono K) x)]
        rw [heq]
        have hid := pathProb_cond_sq_identity M (tsK K) (fun x => g (x (Fin.last K)))
          (semigroupApply M T g) (fun h => by
            simpa [hts_last, hts_zero] using
              pathProb_expect_pair M (tsK K) (Fin.zero_le (Fin.last K)) h g)
        rw [hid]
        have hsq : ∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x * g (x (Fin.last K)) ^ 2 = V := by
          rw [pathProb_expect_single M (tsK K) (Fin.last K) (fun i => g i ^ 2)]
          unfold V variance normSqPi innerPi expPi
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsq]; exact hτ_le
      rw [hL] at hcs
      have hsq_le : (∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x * (-(Y0K K x - YK K (x 0))) *
            (g (x (Fin.last K)) - semigroupApply M T g (x 0))) ^ 2 ≤
          (Real.sqrt 2 * V * τ) ^ 2 := by
        calc _ ≤ (∑ x, (Real.sqrt (pathProb M (tsK K) x) * (-(Y0K K x - YK K (x 0)))) ^ 2) *
                 (∑ x, (Real.sqrt (pathProb M (tsK K) x) *
                   (g (x (Fin.last K)) - semigroupApply M T g (x 0))) ^ 2) := hcs
          _ ≤ (2 * V * τ) * (V * τ) :=
              mul_le_mul hR1 hR2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
          _ = (Real.sqrt 2 * V * τ) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
      have habs := Real.abs_le_sqrt hsq_le
      rwa [Real.sqrt_sq (by positivity)] at habs
    have hK0_tend : Tendsto (fun K : ℕ =>
        (2 / (K : ℝ)) * ∑ r : Fin K, Real.sin (ω * tsK K r.castSucc) *
          (C (T - tsK K r.castSucc) - C (tsK K r.castSucc))) atTop (nhds (V * K0)) := by
      have hφ : ContinuousOn (fun t => Real.sin (ω * t) * (C (T - t) - C t)) (Set.Icc 0 T) :=
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
          (((autocov_continuous M f).comp (continuous_const.sub continuous_id)).sub
            (autocov_continuous M f))).continuousOn
      have hr := (riemann_sum_1d_tendsto hT hφ).const_mul (2 / T)
      have hlim : (2 / T) * ∫ t in (0 : ℝ)..T, Real.sin (ω * t) * (C (T - t) - C t) = V * K0 := by
        have hsub_int : ∫ t in (0 : ℝ)..T, Real.sin (ω * t) * C (T - t) =
            -(∫ t in (0 : ℝ)..T, Real.sin (ω * t) * C t) := by
          have hs := intervalIntegral.integral_comp_sub_left
            (fun t => Real.sin (ω * t) * C t) T (a := 0) (b := T)
          rw [sub_zero, sub_self] at hs
          rw [← hs, ← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun t _ => ?_
          have harg : ω * (T - t) = 2 * Real.pi - ω * t := by rw [mul_sub, hωT]
          rw [harg, Real.sin_two_pi_sub]; ring
        have h1 : IntervalIntegrable (fun t => Real.sin (ω * t) * C (T - t)) volume 0 T :=
          ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
            ((autocov_continuous M f).comp (continuous_const.sub continuous_id))).intervalIntegrable 0 T
        have h2 : IntervalIntegrable (fun t => Real.sin (ω * t) * C t) volume 0 T :=
          ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
            (autocov_continuous M f)).intervalIntegrable 0 T
        have hrew : (fun t => Real.sin (ω * t) * (C (T - t) - C t)) =
            fun t => Real.sin (ω * t) * C (T - t) - Real.sin (ω * t) * C t := by ext t; ring
        rw [hrew, intervalIntegral.integral_sub h1 h2, hsub_int]
        unfold K0 onePeriodK0; field_simp [hV0, hT0]; ring
      rw [hlim] at hr
      refine Tendsto.congr' ?_ hr
      filter_upwards [eventually_ge_atTop 1] with K hK
      have hK0' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [tsK, Fin.val_castSucc, ← mul_assoc]
      congr 1; field_simp [hT0, hK0']
    have hinner_tend : Tendsto (fun K : ℕ =>
        innerPi M (fun i => -YK K i) (fun i => semigroupApply M T g i - g i))
        atTop (nhds (innerPi M (fun i => -Y i) (fun i => semigroupApply M T g i - g i))) := by
      unfold innerPi
      exact tendsto_finsetSum _ fun i _ => (((hYK_tend i).neg).const_mul (M.pi i)).mul_const _
    exact le_of_tendsto (hK0_tend.sub hinner_tend).abs (eventually_atTop.mpr ⟨3, hK_cov⟩)
  -- (e) Statewise residual bound ≤ V * δ
  have hresid_le : ∑ i : ι, M.pi i * ((1 / T) * ∫ t in (0 : ℝ)..T,
      (semigroupApply M t g i - (X i * Real.cos (ω * t) - Y i * Real.sin (ω * t))) ^ 2) ≤ V * δ := by
    have hK_res : ∀ K : ℕ, 3 ≤ K →
        ∑ i : ι, M.pi i * ((1 / (K : ℝ)) * ∑ r : Fin K,
            (semigroupApply M (tsK K r.castSucc) g i -
              (XK K i * Real.cos (ω * tsK K r.castSucc) -
                YK K i * Real.sin (ω * tsK K r.castSucc))) ^ 2) ≤
          V - (2 / (K : ℝ) ^ 2) * ∑ r : Fin K, ∑ s : Fin K,
            Real.cos (ω * (tsK K r.castSucc - tsK K s.castSucc)) *
              C |tsK K r.castSucc - tsK K s.castSucc| := by
      intro K hK
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      have hstep : ∀ r : Fin K,
          normSqPi M (fun i => semigroupApply M (tsK K r.castSucc) g i -
              (XK K i * Real.cos (ω * tsK K r.castSucc) - YK K i * Real.sin (ω * tsK K r.castSucc))) ≤
          ∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x *
            (g (x r.castSucc) - (X0K K x * Real.cos (ω * tsK K r.castSucc) -
              Y0K K x * Real.sin (ω * tsK K r.castSucc))) ^ 2 := by
        intro r
        refine pathProb_cond_sq_le M (htsK_mono K) _ _ fun h => ?_
        have hex : ∀ x : Fin (K + 1) → ι,
            pathProb M (tsK K) x * h (x 0) *
              (g (x r.castSucc) - (X0K K x * Real.cos (ω * tsK K r.castSucc) -
                Y0K K x * Real.sin (ω * tsK K r.castSucc))) =
            pathProb M (tsK K) x * h (x 0) * g (x r.castSucc) -
            Real.cos (ω * tsK K r.castSucc) * (pathProb M (tsK K) x * h (x 0) * X0K K x) +
            Real.sin (ω * tsK K r.castSucc) * (pathProb M (tsK K) x * h (x 0) * Y0K K x) :=
          fun _ => by ring
        simp_rw [hex, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have h0 : tsK K 0 = 0 := by simp [tsK]
        rw [show ∑ x, pathProb M (tsK K) x * h (x 0) * g (x r.castSucc) =
              innerPi M h (semigroupApply M (tsK K r.castSucc) g) by
            simpa [h0] using pathProb_expect_pair M (tsK K) (Fin.zero_le r.castSucc) h g,
          hcond_X K h, hcond_Y K h]
        unfold innerPi
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hsum_r := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hstep r
      have hL_eq : (1 / (K : ℝ)) * ∑ r : Fin K,
            normSqPi M (fun i => semigroupApply M (tsK K r.castSucc) g i -
              (XK K i * Real.cos (ω * tsK K r.castSucc) -
                YK K i * Real.sin (ω * tsK K r.castSucc))) =
          ∑ i : ι, M.pi i * ((1 / (K : ℝ)) * ∑ r : Fin K,
            (semigroupApply M (tsK K r.castSucc) g i -
              (XK K i * Real.cos (ω * tsK K r.castSucc) -
                YK K i * Real.sin (ω * tsK K r.castSucc))) ^ 2) := by
        unfold normSqPi innerPi
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      have hR_eq : (1 / (K : ℝ)) * ∑ r : Fin K,
            ∑ x : Fin (K + 1) → ι, pathProb M (tsK K) x *
              (g (x r.castSucc) - (X0K K x * Real.cos (ω * tsK K r.castSucc) -
                Y0K K x * Real.sin (ω * tsK K r.castSucc))) ^ 2 =
          V - (2 / (K : ℝ) ^ 2) * ∑ r : Fin K, ∑ s : Fin K,
            Real.cos (ω * (tsK K r.castSucc - tsK K s.castSucc)) *
              C |tsK K r.castSucc - tsK K s.castSucc| := by
        rw [Finset.sum_comm, Finset.mul_sum]
        have hpt : ∀ x : Fin (K + 1) → ι,
            (1 / (K : ℝ)) * ∑ r : Fin K, pathProb M (tsK K) x *
              (g (x r.castSucc) - (X0K K x * Real.cos (ω * tsK K r.castSucc) -
                Y0K K x * Real.sin (ω * tsK K r.castSucc))) ^ 2 =
            pathProb M (tsK K) x * ((1 / (K : ℝ)) * ∑ r : Fin K, g (x r.castSucc) ^ 2) -
            (1 / 2 : ℝ) * (pathProb M (tsK K) x * (X0K K x ^ 2 + Y0K K x ^ 2)) := by
          intro x
          rw [← Finset.mul_sum]
          have hid := hdisc_proj hK (fun r => g (x r.castSucc))
          dsimp only at hid
          have h1 : (1 / (K : ℝ)) * (pathProb M (tsK K) x * ∑ r : Fin K,
                (g (x r.castSucc) - (X0K K x * Real.cos (ω * tsK K r.castSucc) -
                  Y0K K x * Real.sin (ω * tsK K r.castSucc))) ^ 2) =
              pathProb M (tsK K) x * ((1 / (K : ℝ)) * ∑ r : Fin K,
                (g (x r.castSucc) - (X0K K x * Real.cos (ω * tsK K r.castSucc) -
                  Y0K K x * Real.sin (ω * tsK K r.castSucc))) ^ 2) := by ring
          rw [h1, hid]; ring
        simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hE0K K hK, havg_g2 K (by omega)]; ring
      have hmul := mul_le_mul_of_nonneg_left hsum_r (by positivity : (0 : ℝ) ≤ 1 / (K : ℝ))
      linarith
    have hL_tend : Tendsto (fun K : ℕ =>
        ∑ i : ι, M.pi i * ((1 / (K : ℝ)) * ∑ r : Fin K,
          (semigroupApply M (tsK K r.castSucc) g i -
            (XK K i * Real.cos (ω * tsK K r.castSucc) -
              YK K i * Real.sin (ω * tsK K r.castSucc))) ^ 2))
        atTop (nhds (∑ i : ι, M.pi i * ((1 / T) * ∫ t in (0 : ℝ)..T,
          (semigroupApply M t g i - (X i * Real.cos (ω * t) - Y i * Real.sin (ω * t))) ^ 2))) := by
      refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul (M.pi i) ?_
      rw [trig_bessel_interval hT hω (Or.inr rfl) (continuous_semigroupApply M g i)]
      have hsq_tend : Tendsto (fun K : ℕ =>
          (1 / (K : ℝ)) * ∑ r : Fin K, (semigroupApply M (tsK K r.castSucc) g i) ^ 2)
          atTop (nhds ((1 / T) * ∫ t in (0 : ℝ)..T, (semigroupApply M t g i) ^ 2)) := by
        have hφ : ContinuousOn (fun t => (semigroupApply M t g i) ^ 2) (Set.Icc 0 T) :=
          ((continuous_semigroupApply M g i).pow 2).continuousOn
        have hr := (riemann_sum_1d_tendsto hT hφ).const_mul (1 / T)
        refine Tendsto.congr' ?_ hr
        filter_upwards [eventually_ge_atTop 1] with K hK
        have hK0' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [tsK, Fin.val_castSucc, ← mul_assoc]
        congr 1; field_simp [hT0, hK0']
      have hdiff_tend := hsq_tend.sub ((((hXK_tend i).pow 2).add ((hYK_tend i).pow 2)).div_const 2)
      refine Tendsto.congr' ?_ hdiff_tend
      filter_upwards [eventually_ge_atTop 3] with K hK
      have hid := hdisc_proj hK (fun r => semigroupApply M (tsK K r.castSucc) g i)
      dsimp only at hid
      exact hid.symm
    have hR_tend : Tendsto (fun K : ℕ =>
        V - (2 / (K : ℝ) ^ 2) * ∑ r : Fin K, ∑ s : Fin K,
          Real.cos (ω * (tsK K r.castSucc - tsK K s.castSucc)) *
            C |tsK K r.castSucc - tsK K s.castSucc|)
        atTop (nhds (V * δ)) := by
      have h1 := (tendsto_const_nhds (x := V)).sub (hE0K_tend.div_const 2)
      have hlim : V - 2 * V * (1 - δ) / 2 = V * δ := by ring
      rw [hlim] at h1
      refine h1.congr fun K => by ring
    exact le_of_tendsto_of_tendsto hL_tend hR_tend (eventually_atTop.mpr ⟨3, hK_res⟩)
  exact ⟨⟨hη_nn, hδ_nn⟩, hE_le, by linarith, fun h1 h2 => by linarith [hPT_ge_τ h1 h2], hK0_cov, hresid_le⟩

private lemma onePeriod_overshoot_estimate
    (f : ι → ℝ) (hf : ∀ i, |f i| ≤ 1) (ω : ℝ) (hω : 0 < ω) (hV : 0 < variance M f)
    (hδ_nn : 0 ≤ onePeriodDelta (autocov M f) (variance M f) ω (2 * Real.pi / ω))
    (hE_le : normSqPi M (fun i => (2 / (2 * Real.pi / ω)) *
        ∫ t in (0 : ℝ)..(2 * Real.pi / ω), Real.cos (ω * t) * semigroupApply M t (centered M f) i) +
      normSqPi M (fun i => -(2 / (2 * Real.pi / ω)) *
        ∫ t in (0 : ℝ)..(2 * Real.pi / ω), Real.sin (ω * t) * semigroupApply M t (centered M f) i) ≤
      2 * variance M f)
    (hresid_le : ∑ i : ι, M.pi i * ((1 / (2 * Real.pi / ω)) * ∫ t in (0 : ℝ)..(2 * Real.pi / ω),
        (semigroupApply M t (centered M f) i -
          (((2 / (2 * Real.pi / ω)) * ∫ s in (0 : ℝ)..(2 * Real.pi / ω),
              Real.cos (ω * s) * semigroupApply M s (centered M f) i) * Real.cos (ω * t) -
           (-(2 / (2 * Real.pi / ω)) * ∫ s in (0 : ℝ)..(2 * Real.pi / ω),
              Real.sin (ω * s) * semigroupApply M s (centered M f) i) * Real.sin (ω * t))) ^ 2) ≤
      variance M f * onePeriodDelta (autocov M f) (variance M f) ω (2 * Real.pi / ω)) :
    let g := centered M f
    let T := 2 * Real.pi / ω
    let X : ι → ℝ := fun i => (2 / T) * ∫ t in (0 : ℝ)..T, Real.cos (ω * t) * semigroupApply M t g i
    let Y : ι → ℝ := fun i => -(2 / T) * ∫ t in (0 : ℝ)..T, Real.sin (ω * t) * semigroupApply M t g i
    let Z : ι → ℝ × ℝ := fun i => (X i, Y i)
    ∑ i : ι, M.pi i * Real.sqrt (normSq2 (Z i)) * max 0 (Real.sqrt (normSq2 (Z i)) - 1) ≤
      2 * variance M f * betaClip (onePeriodDelta (autocov M f) (variance M f) ω T) := by
  intro g T X Y Z
  set V := variance M f
  set δ := onePeriodDelta (autocov M f) V ω T
  set E := normSqPi M X + normSqPi M Y
  have hT : 0 < T := div_pos (by positivity) hω
  have hω0 : ω ≠ 0 := ne_of_gt hω
  let ϱ : ι → ℝ := fun i => Real.sqrt (normSq2 (Z i))
  let v : ι → ℝ := fun i => if 1 < ϱ i then (ϱ i - 1) / ϱ i else 0
  have hϱ_sq : ∀ i, ϱ i ^ 2 = normSq2 (Z i) := fun i => Real.sq_sqrt (by unfold normSq2; positivity)
  have hv_nn : ∀ i, 0 ≤ v i := fun i => by
    simp only [v]; split_ifs with h
    · exact div_nonneg (by linarith) (by linarith)
    · exact le_refl 0
  have hstate_lb : ∀ i : ι,
      (16 * Real.sqrt 2 / (15 * Real.pi)) * ϱ i ^ 2 * v i ^ ((5 : ℝ) / 2) ≤
      (1 / T) * ∫ t in (0 : ℝ)..T,
        (semigroupApply M t g i - (X i * Real.cos (ω * t) - Y i * Real.sin (ω * t))) ^ 2 := by
    intro i
    by_cases h1 : 1 < ϱ i
    · simp only [v, h1, ite_true]
      set U := T / 2
      have hU : 0 < U := by positivity
      have hU_eq : ω * U = Real.pi := by simp only [U, T]; field_simp [hω0]
      let y : ℝ → ℝ := fun t => semigroupApply M t g i
      let c : ℝ → ℝ := fun t => X i * Real.cos (ω * t) - Y i * Real.sin (ω * t)
      have hcont_c : Continuous c :=
        (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).sub
          (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
      have hcont_yc : Continuous (fun t => (y t - c t) ^ 2) :=
        ((continuous_semigroupApply M g i).sub hcont_c).pow 2
      have hcont_y2 : Continuous (fun t => (y (t + U) + c t) ^ 2) :=
        (((continuous_semigroupApply M g i).comp (continuous_id.add continuous_const)).add hcont_c).pow 2
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hcont_yc.intervalIntegrable (μ := volume) 0 U)
        (hcont_yc.intervalIntegrable (μ := volume) U T)
      have h2nd : ∫ t in U..T, (y t - c t) ^ 2 = ∫ t in (0 : ℝ)..U, (y (t + U) + c t) ^ 2 := by
        have hs := intervalIntegral.integral_comp_add_right (fun t => (y t - c t) ^ 2) U (a := 0) (b := U)
        rw [zero_add, show U + U = T by simp only [U]; ring] at hs
        rw [← hs]
        refine intervalIntegral.integral_congr fun t _ => ?_
        have hc_anti : c (t + U) = -c t := by
          simp only [c, mul_add, hU_eq, Real.cos_add_pi, Real.sin_add_pi]; ring
        rw [hc_anti]; ring
      rw [h2nd, ← intervalIntegral.integral_add (hcont_yc.intervalIntegrable 0 U)
        (hcont_y2.intervalIntegrable 0 U)] at hsplit
      have hpair_ge : ∀ t ∈ Set.Icc (0 : ℝ) U,
          2 * (max 0 (|c t| - 1)) ^ 2 ≤ (y t - c t) ^ 2 + (y (t + U) + c t) ^ 2 := by
        intro t ht
        have hg_range : ∀ j, -1 - expPi M f ≤ g j ∧ g j ≤ 1 - expPi M f := fun j => by
          have := abs_le.mp (hf j); unfold g centered; constructor <;> linarith
        have hr1 := w_semigroupApply_range M ht.1 hg_range i
        have hr2 := w_semigroupApply_range M (add_nonneg ht.1 hU.le) hg_range i
        have hdiff_le2 : |y t - y (t + U)| ≤ 2 := by
          rw [abs_le]; constructor <;> linarith [hr1.1, hr1.2, hr2.1, hr2.2]
        have hconv : (1 / 2 : ℝ) * ((y t - y (t + U)) - 2 * c t) ^ 2 ≤
            (y t - c t) ^ 2 + (y (t + U) + c t) ^ 2 := by
          nlinarith [sq_nonneg ((y t - c t) + (y (t + U) + c t))]
        have hlow : 2 * (max 0 (|c t| - 1)) ^ 2 ≤ (1 / 2 : ℝ) * ((y t - y (t + U)) - 2 * c t) ^ 2 := by
          rcases le_or_gt |c t| 1 with hc1 | hc1
          · rw [max_eq_left (by linarith), zero_pow (by norm_num), mul_zero]
            exact mul_nonneg (by norm_num) (sq_nonneg _)
          · rw [max_eq_right (by linarith)]
            have habs : 2 * (|c t| - 1) ≤ |(y t - y (t + U)) - 2 * c t| := by
              have htri := abs_sub_abs_le_abs_sub (2 * c t) (y t - y (t + U))
              rw [abs_sub_comm (2 * c t), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
              linarith [hdiff_le2]
            have hsq : (2 * (|c t| - 1)) ^ 2 ≤ ((y t - y (t + U)) - 2 * c t) ^ 2 :=
              sq_le_sq.mpr (by rw [abs_of_pos (by linarith : 0 < 2 * (|c t| - 1))]; exact habs)
            linarith
        exact le_trans hlow hconv
      have hϱ_pos : 0 < ϱ i := lt_trans zero_lt_one h1
      have hunit : (X i / ϱ i) ^ 2 + (Y i / ϱ i) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← add_div, hϱ_sq i]
        have hns : normSq2 (Z i) = X i ^ 2 + Y i ^ 2 := rfl
        have hns_pos : 0 < normSq2 (Z i) := by rw [← hϱ_sq i]; exact sq_pos_of_pos hϱ_pos
        rw [← hns]; exact div_self (ne_of_gt hns_pos)
      let zC : ℂ := ((X i / ϱ i : ℝ) : ℂ) + ((Y i / ϱ i : ℝ) : ℂ) * Complex.I
      have hz_norm : ‖zC‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp only [zC, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero,
          Complex.add_im, Complex.mul_im, mul_one, zero_add]
        rw [← sq, ← sq, hunit, Real.sqrt_one]
      let φ : ℝ := Complex.arg zC
      have hcos_φ : Real.cos φ = X i / ϱ i := by
        have h := Complex.cos_arg (x := zC)
          (by intro hz; rw [hz, norm_zero] at hz_norm; norm_num at hz_norm)
        simp only [zC, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
          hz_norm, div_one] at h
        exact h
      have hsin_φ : Real.sin φ = Y i / ϱ i := by
        have h := Complex.sin_arg zC
        simp only [zC, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero, zero_add,
          hz_norm, div_one] at h
        exact h
      have hc_polar : ∀ t, c t = ϱ i * Real.cos (ω * t + φ) := fun t => by
        rw [Real.cos_add, hcos_φ, hsin_φ]
        simp only [c]; field_simp [ne_of_gt hϱ_pos]
      have hint_c : (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (max 0 (ϱ i * |Real.cos θ| - 1)) ^ 2 =
          (1 / T) * ∫ t in (0 : ℝ)..U, 2 * (max 0 (|c t| - 1)) ^ 2 := by
        have hper : Function.Periodic (fun θ => (max 0 (ϱ i * |Real.cos θ| - 1)) ^ 2) Real.pi := by
          intro θ; simp [Real.cos_add_pi]
        have hcont_m : Continuous (fun θ => (max 0 (ϱ i * |Real.cos θ| - 1)) ^ 2) :=
          (continuous_const.max ((continuous_const.mul (continuous_abs.comp Real.continuous_cos)).sub
            continuous_const)).pow 2
        have h2pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), (max 0 (ϱ i * |Real.cos θ| - 1)) ^ 2 =
            2 * ∫ θ in (0 : ℝ)..Real.pi, (max 0 (ϱ i * |Real.cos θ| - 1)) ^ 2 := by
          have hs := intervalIntegral.integral_add_adjacent_intervals
            (hcont_m.intervalIntegrable (μ := volume) 0 Real.pi)
            (hcont_m.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
          have hsh := hper.intervalIntegral_add_eq Real.pi 0
          rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at hsh
          linarith
        have hshift := hper.intervalIntegral_add_eq φ 0
        rw [zero_add] at hshift
        have hsub := intervalIntegral.integral_comp_mul_add
          (f := fun θ => (max 0 (ϱ i * |Real.cos θ| - 1)) ^ 2) (a := 0) (b := U) hω0 φ
        rw [mul_zero, zero_add, hU_eq, add_comm Real.pi φ, smul_eq_mul] at hsub
        have hc_eq : ∫ t in (0 : ℝ)..U, (max 0 (|c t| - 1)) ^ 2 =
            ∫ t in (0 : ℝ)..U, (max 0 (ϱ i * |Real.cos (ω * t + φ)| - 1)) ^ 2 := by
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [hc_polar t, abs_mul, abs_of_pos hϱ_pos]
        rw [intervalIntegral.integral_const_mul, hc_eq, hsub, hshift, h2pi]
        simp only [T]; field_simp [hω0, ne_of_gt Real.pi_pos]
      have hmono : ∫ t in (0 : ℝ)..U, 2 * (max 0 (|c t| - 1)) ^ 2 ≤
          ∫ t in (0 : ℝ)..U, ((y t - c t) ^ 2 + (y (t + U) + c t) ^ 2) := by
        refine intervalIntegral.integral_mono_on hU.le ?_
          ((hcont_yc.add hcont_y2).intervalIntegrable 0 U) hpair_ge
        exact (continuous_const.mul ((continuous_const.max ((continuous_abs.comp hcont_c).sub
          continuous_const)).pow 2)).intervalIntegrable 0 U
      calc (16 * Real.sqrt 2 / (15 * Real.pi)) * ϱ i ^ 2 * ((ϱ i - 1) / ϱ i) ^ ((5 : ℝ) / 2)
          ≤ (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              (max 0 (ϱ i * |Real.cos θ| - 1)) ^ 2 := overshoot_trig_lower h1
        _ = (1 / T) * ∫ t in (0 : ℝ)..U, 2 * (max 0 (|c t| - 1)) ^ 2 := hint_c
        _ ≤ (1 / T) * ∫ t in (0 : ℝ)..T, (y t - c t) ^ 2 := by rw [← hsplit]; gcongr
    · simp only [v, h1, ite_false, Real.zero_rpow (by norm_num : ((5 : ℝ) / 2) ≠ 0), mul_zero]
      exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hT.le fun _ _ => sq_nonneg _)
  have hsum_v : ∑ i : ι, (M.pi i * ϱ i ^ 2) * v i ^ ((5 : ℝ) / 2) ≤
      (15 * Real.pi / (16 * Real.sqrt 2)) * (V * δ) := by
    have hresid' : ∑ i : ι, M.pi i * ((1 / T) * ∫ t in (0 : ℝ)..T,
        (semigroupApply M t g i - (X i * Real.cos (ω * t) - Y i * Real.sin (ω * t))) ^ 2) ≤ V * δ :=
      hresid_le
    have h1 : (16 * Real.sqrt 2 / (15 * Real.pi)) *
          ∑ i : ι, (M.pi i * ϱ i ^ 2) * v i ^ ((5 : ℝ) / 2) ≤ V * δ := by
      refine le_trans ?_ hresid'
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hmul := mul_le_mul_of_nonneg_left (hstate_lb i) (M.hpi_pos i).le
      have hre : (16 * Real.sqrt 2 / (15 * Real.pi)) * (M.pi i * ϱ i ^ 2 * v i ^ ((5 : ℝ) / 2)) =
          M.pi i * ((16 * Real.sqrt 2 / (15 * Real.pi)) * ϱ i ^ 2 * v i ^ ((5 : ℝ) / 2)) := by ring
      linarith
    have hinv : (15 * Real.pi / (16 * Real.sqrt 2)) * (16 * Real.sqrt 2 / (15 * Real.pi)) = 1 := by
      field_simp [ne_of_gt Real.pi_pos, ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 15 * Real.pi / (16 * Real.sqrt 2))
    rw [← mul_assoc, hinv, one_mul] at hmul
    exact hmul
  have hholder := finite_weighted_holder_5_2 (fun i => M.pi i * ϱ i ^ 2) v
    (fun i => mul_nonneg (M.hpi_pos i).le (sq_nonneg _)) hv_nn
  have hL_eq : ∑ i : ι, M.pi i * ϱ i * max 0 (ϱ i - 1) = ∑ i : ι, (M.pi i * ϱ i ^ 2) * v i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [v]
    split_ifs with h1
    · rw [max_eq_right (by linarith)]
      have hϱ0 : ϱ i ≠ 0 := ne_of_gt (lt_trans zero_lt_one h1)
      field_simp [hϱ0]
    · push Not at h1
      rw [max_eq_left (by linarith)]; ring
  have hsum_w : ∑ i : ι, M.pi i * ϱ i ^ 2 = E := by
    unfold E normSqPi innerPi
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hϱ_sq i]; unfold normSq2; ring
  rw [hL_eq]
  rw [hsum_w] at hholder
  have hbound1 : (∑ i : ι, (M.pi i * ϱ i ^ 2) * v i ^ ((5 : ℝ) / 2)) ^ ((2 : ℝ) / 5) ≤
      ((15 * Real.pi / (16 * Real.sqrt 2)) * (V * δ)) ^ ((2 : ℝ) / 5) :=
    Real.rpow_le_rpow
      (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (M.hpi_pos i).le (sq_nonneg _))
        (Real.rpow_nonneg (hv_nn i) _)) hsum_v (by norm_num)
  have hbound2 : E ^ ((3 : ℝ) / 5) ≤ (2 * V) ^ ((3 : ℝ) / 5) :=
    Real.rpow_le_rpow (add_nonneg (w_normSqPi_nonneg M _) (w_normSqPi_nonneg M _)) hE_le (by norm_num)
  have hprod_eq : ((15 * Real.pi / (16 * Real.sqrt 2)) * (V * δ)) ^ ((2 : ℝ) / 5) *
      (2 * V) ^ ((3 : ℝ) / 5) = 2 * V * betaClip δ := by
    unfold betaClip
    have harg_eq : (15 * Real.pi / (16 * Real.sqrt 2)) * (V * δ) =
        (2 * V) * ((15 * Real.pi * δ) / (32 * Real.sqrt 2)) := by ring
    rw [harg_eq, Real.mul_rpow (by positivity) (by positivity)]
    calc (2 * V) ^ ((2 : ℝ) / 5) * (15 * Real.pi * δ / (32 * Real.sqrt 2)) ^ ((2 : ℝ) / 5) *
          (2 * V) ^ ((3 : ℝ) / 5)
        = ((2 * V) ^ ((2 : ℝ) / 5) * (2 * V) ^ ((3 : ℝ) / 5)) *
          (15 * Real.pi * δ / (32 * Real.sqrt 2)) ^ ((2 : ℝ) / 5) := by ring
      _ = (2 * V) ^ ((2 : ℝ) / 5 + (3 : ℝ) / 5) *
          (15 * Real.pi * δ / (32 * Real.sqrt 2)) ^ ((2 : ℝ) / 5) := by
          rw [← Real.rpow_add (by positivity)]
      _ = 2 * V * (15 * Real.pi * δ / (32 * Real.sqrt 2)) ^ ((2 : ℝ) / 5) := by
          norm_num
  calc ∑ i : ι, (M.pi i * ϱ i ^ 2) * v i
      ≤ (∑ i : ι, (M.pi i * ϱ i ^ 2) * v i ^ ((5 : ℝ) / 2)) ^ ((2 : ℝ) / 5) * E ^ ((3 : ℝ) / 5) :=
        hholder
    _ ≤ ((15 * Real.pi / (16 * Real.sqrt 2)) * (V * δ)) ^ ((2 : ℝ) / 5) * (2 * V) ^ ((3 : ℝ) / 5) :=
        mul_le_mul hbound1 hbound2 (Real.rpow_nonneg (add_nonneg (w_normSqPi_nonneg M _)
          (w_normSqPi_nonneg M _)) _) (Real.rpow_nonneg (by positivity) _)
    _ = 2 * V * betaClip δ := hprod_eq

private lemma onePeriod_sup_dirichlet_ibp
    (f : ι → ℝ) (hf : ∀ i, |f i| ≤ 1) (ω : ℝ) (hω : 0 < ω) :
    let g := centered M f
    let T := 2 * Real.pi / ω
    let X : ι → ℝ := fun i => (2 / T) * ∫ t in (0 : ℝ)..T, Real.cos (ω * t) * semigroupApply M t g i
    let Y : ι → ℝ := fun i => -(2 / T) * ∫ t in (0 : ℝ)..T, Real.sin (ω * t) * semigroupApply M t g i
    let Z : ι → ℝ × ℝ := fun i => (X i, Y i)
    (∀ i : ι, normSq2 (Z i) ≤ (4 / Real.pi) ^ 2) ∧
    (dirichletPair M Z ≤ (variance M f - normSqPi M (semigroupApply M T g)) / T) ∧
    ((∀ i, gen M X i = -ω * Y i + (2 / T) * (semigroupApply M T g i - g i)) ∧
     (∀ i, gen M Y i = ω * X i)) := by
  intro g T X Y Z
  have hT : 0 < T := div_pos (by positivity) hω
  have hω0 : ω ≠ 0 := ne_of_gt hω
  have hωT : ω * T = 2 * Real.pi := by simp only [T]; field_simp [hω0]
  -- (a) Sup-norm bound ‖Z i‖ ≤ 4 / π
  have hZ_sup : ∀ i : ι, normSq2 (Z i) ≤ (4 / Real.pi) ^ 2 := by
    intro i
    set r := Real.sqrt (normSq2 (Z i))
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (normSq2 (Z i))) with hr0 | hrpos
    · have h0 : normSq2 (Z i) = 0 := by
        have := Real.sq_sqrt (by unfold normSq2; positivity : 0 ≤ normSq2 (Z i))
        rw [← hr0] at this; linarith
      rw [h0]; positivity
    · have hunit : (X i / r) ^ 2 + (Y i / r) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (by unfold normSq2; positivity)]
        have hns_pos : 0 < normSq2 (Z i) := by
          have := Real.sq_sqrt (by unfold normSq2; positivity : 0 ≤ normSq2 (Z i))
          nlinarith
        exact div_self (ne_of_gt hns_pos)
      let zC : ℂ := ((X i / r : ℝ) : ℂ) + ((Y i / r : ℝ) : ℂ) * Complex.I
      have hz_norm : ‖zC‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp only [zC, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero,
          Complex.add_im, Complex.mul_im, mul_one, zero_add]
        rw [← sq, ← sq, hunit, Real.sqrt_one]
      let φ : ℝ := Complex.arg zC
      have hcos_φ : Real.cos φ = X i / r := by
        have h := Complex.cos_arg (x := zC)
          (by intro hz; rw [hz, norm_zero] at hz_norm; norm_num at hz_norm)
        simp only [zC, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
          hz_norm, div_one] at h
        exact h
      have hsin_φ : Real.sin φ = Y i / r := by
        have h := Complex.sin_arg zC
        simp only [zC, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero, zero_add,
          hz_norm, div_one] at h
        exact h
      have hr_eq : r = (2 / T) * ∫ t in (0 : ℝ)..T, Real.cos (ω * t + φ) * semigroupApply M t f i := by
        have hshift : ∀ t, semigroupApply M t g i = semigroupApply M t f i - expPi M f := by
          intro t
          have hg_eq : g = fun j => f j + (-expPi M f) := by ext j; unfold g centered; ring
          rw [hg_eq, semigroupApply_linear_add, semigroupApply_const]; ring
        have hc_int : IntervalIntegrable (fun t => Real.cos (ω * t) * semigroupApply M t g i) volume 0 T :=
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
            (continuous_semigroupApply M g i)).intervalIntegrable 0 T
        have hs_int : IntervalIntegrable (fun t => Real.sin (ω * t) * semigroupApply M t g i) volume 0 T :=
          ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
            (continuous_semigroupApply M g i)).intervalIntegrable 0 T
        have hcomb : (X i / r) * X i + (Y i / r) * Y i =
            (2 / T) * ∫ t in (0 : ℝ)..T, Real.cos (ω * t + φ) * semigroupApply M t g i := by
          simp only [X, Y]
          rw [← hcos_φ, ← hsin_φ]
          have h1 : Real.cos φ * ((2 / T) * ∫ t in (0 : ℝ)..T, Real.cos (ω * t) * semigroupApply M t g i) +
              Real.sin φ * (-(2 / T) * ∫ t in (0 : ℝ)..T, Real.sin (ω * t) * semigroupApply M t g i) =
              (2 / T) * ((∫ t in (0 : ℝ)..T, Real.cos φ * (Real.cos (ω * t) * semigroupApply M t g i)) -
                (∫ t in (0 : ℝ)..T, Real.sin φ * (Real.sin (ω * t) * semigroupApply M t g i))) := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
          rw [h1, ← intervalIntegral.integral_sub (hc_int.const_mul _) (hs_int.const_mul _)]
          congr 1; refine intervalIntegral.integral_congr fun t _ => ?_
          rw [Real.cos_add]; ring
        have hL : (X i / r) * X i + (Y i / r) * Y i = r := by
          have h1 : (X i / r) * X i + (Y i / r) * Y i = normSq2 (Z i) / r := by unfold normSq2; ring
          have hsq : normSq2 (Z i) = r ^ 2 := (Real.sq_sqrt (by unfold normSq2; positivity)).symm
          rw [h1, hsq]; field_simp [ne_of_gt hrpos]
        rw [← hL, hcomb]
        congr 1
        simp_rw [hshift, mul_sub]
        have hf_int : IntervalIntegrable (fun t => Real.cos (ω * t + φ) * semigroupApply M t f i) volume 0 T :=
          ((Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)).mul
            (continuous_semigroupApply M f i)).intervalIntegrable 0 T
        have hconst_int : IntervalIntegrable (fun t => Real.cos (ω * t + φ) * expPi M f) volume 0 T :=
          ((Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)).mul
            continuous_const).intervalIntegrable 0 T
        rw [intervalIntegral.integral_sub hf_int hconst_int, intervalIntegral.integral_mul_const,
          interval_cos_period_zero hω φ, zero_mul, sub_zero]
      have hr_le : r ≤ 4 / Real.pi := by
        rw [hr_eq]
        have hle : ∫ t in (0 : ℝ)..T, Real.cos (ω * t + φ) * semigroupApply M t f i ≤
            ∫ t in (0 : ℝ)..T, |Real.cos (ω * t + φ)| := by
          refine intervalIntegral.integral_mono_on hT.le
            (((Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)).mul
              (continuous_semigroupApply M f i)).intervalIntegrable 0 T)
            ((continuous_abs.comp (Real.continuous_cos.comp
              ((continuous_const.mul continuous_id).add continuous_const))).intervalIntegrable 0 T)
            fun t ht => ?_
          calc Real.cos (ω * t + φ) * semigroupApply M t f i
              ≤ |Real.cos (ω * t + φ) * semigroupApply M t f i| := le_abs_self _
            _ = |Real.cos (ω * t + φ)| * |semigroupApply M t f i| := abs_mul _ _
            _ ≤ |Real.cos (ω * t + φ)| * 1 := by
                gcongr; exact semigroupApply_bound M ht.1 hf i
            _ = |Real.cos (ω * t + φ)| := mul_one _
        calc (2 / T) * ∫ t in (0 : ℝ)..T, Real.cos (ω * t + φ) * semigroupApply M t f i
            ≤ (2 / T) * ∫ t in (0 : ℝ)..T, |Real.cos (ω * t + φ)| := by gcongr
          _ = (2 / T) * (4 / ω) := by rw [interval_abs_cos_full_period hω φ]
          _ = 4 / Real.pi := by simp only [T]; field_simp [hω0, ne_of_gt Real.pi_pos]
      have hsq := Real.sq_sqrt (by unfold normSq2; positivity : 0 ≤ normSq2 (Z i))
      nlinarith
  -- (b) Dirichlet energy bound
  have hDZ_le : dirichletPair M Z ≤ (variance M f - normSqPi M (semigroupApply M T g)) / T := by
    have hpt : ∀ i j : ι, (X j - X i) ^ 2 + (Y j - Y i) ^ 2 ≤
        (2 / T) * ∫ t in (0 : ℝ)..T, (semigroupApply M t g j - semigroupApply M t g i) ^ 2 := by
      intro i j
      have h := trig_bessel_le hT hω (Or.inr rfl)
        (h := fun t => semigroupApply M t g j - semigroupApply M t g i)
        ((continuous_semigroupApply M g j).sub (continuous_semigroupApply M g i))
      have hXc : (2 / T) * ∫ t in (0 : ℝ)..T, Real.cos (ω * t) *
            (semigroupApply M t g j - semigroupApply M t g i) = X j - X i := by
        have hi1 : IntervalIntegrable (fun t => Real.cos (ω * t) * semigroupApply M t g j) volume 0 T :=
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
            (continuous_semigroupApply M g j)).intervalIntegrable 0 T
        have hi2 : IntervalIntegrable (fun t => Real.cos (ω * t) * semigroupApply M t g i) volume 0 T :=
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
            (continuous_semigroupApply M g i)).intervalIntegrable 0 T
        simp only [X, mul_sub]
        rw [intervalIntegral.integral_sub hi1 hi2]; ring
      have hYs : -(2 / T) * ∫ t in (0 : ℝ)..T, Real.sin (ω * t) *
            (semigroupApply M t g j - semigroupApply M t g i) = Y j - Y i := by
        have hi1 : IntervalIntegrable (fun t => Real.sin (ω * t) * semigroupApply M t g j) volume 0 T :=
          ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
            (continuous_semigroupApply M g j)).intervalIntegrable 0 T
        have hi2 : IntervalIntegrable (fun t => Real.sin (ω * t) * semigroupApply M t g i) volume 0 T :=
          ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
            (continuous_semigroupApply M g i)).intervalIntegrable 0 T
        simp only [Y, mul_sub]
        rw [intervalIntegral.integral_sub hi1 hi2]; ring
      rwa [hXc, hYs] at h
    have hsum : dirichletPair M Z ≤ (2 / T) * ∫ t in (0 : ℝ)..T, dirichlet M (semigroupApply M t g) := by
      unfold dirichletPair dirichlet
      rw [← mul_add, ← Finset.sum_add_distrib]
      have h1 : (1 / 4 : ℝ) * ∑ i : ι, ((∑ j : ι, traffic M i j * (X j - X i) ^ 2) +
            ∑ j : ι, traffic M i j * (Y j - Y i) ^ 2) ≤
          (1 / 4 : ℝ) * ∑ i : ι, ∑ j : ι, traffic M i j *
            ((2 / T) * ∫ t in (0 : ℝ)..T, (semigroupApply M t g j - semigroupApply M t g i) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have hmul := mul_le_mul_of_nonneg_left (hpt i j) (traffic_nonneg M i j)
        linarith
      refine le_trans h1 (le_of_eq ?_)
      have hpull_int : ∫ t in (0 : ℝ)..T,
            (1 / 4 : ℝ) * ∑ i : ι, ∑ j : ι, traffic M i j *
              (semigroupApply M t g j - semigroupApply M t g i) ^ 2 =
          (1 / 4 : ℝ) * ∑ i : ι, ∑ j : ι, traffic M i j *
            ∫ t in (0 : ℝ)..T, (semigroupApply M t g j - semigroupApply M t g i) ^ 2 := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        have hfi : ∀ i ∈ (Finset.univ : Finset ι),
            IntervalIntegrable (fun t => ∑ j : ι, traffic M i j *
              (semigroupApply M t g j - semigroupApply M t g i) ^ 2) volume 0 T := fun i _ =>
          (continuous_finsetSum _ fun j _ => continuous_const.mul
            (((continuous_semigroupApply M g j).sub (continuous_semigroupApply M g i)).pow 2)).intervalIntegrable 0 T
        rw [intervalIntegral.integral_finsetSum hfi]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hfj : ∀ j ∈ (Finset.univ : Finset ι),
            IntervalIntegrable (fun t => traffic M i j *
              (semigroupApply M t g j - semigroupApply M t g i) ^ 2) volume 0 T := fun j _ =>
          (continuous_const.mul
            (((continuous_semigroupApply M g j).sub (continuous_semigroupApply M g i)).pow 2)).intervalIntegrable 0 T
        rw [intervalIntegral.integral_finsetSum hfj]
        refine Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
      rw [hpull_int]
      have hcomm : (2 / T) * ((1 / 4 : ℝ) * ∑ i : ι, ∑ j : ι, traffic M i j *
            ∫ t in (0 : ℝ)..T, (semigroupApply M t g j - semigroupApply M t g i) ^ 2) =
          (1 / 4 : ℝ) * ∑ i : ι, ∑ j : ι, traffic M i j *
            ((2 / T) * ∫ t in (0 : ℝ)..T, (semigroupApply M t g j - semigroupApply M t g i) ^ 2) := by
        rw [show (2 / T) * ((1 / 4 : ℝ) * ∑ i : ι, ∑ j : ι, traffic M i j *
              ∫ t in (0 : ℝ)..T, (semigroupApply M t g j - semigroupApply M t g i) ^ 2) =
            (1 / 4 : ℝ) * ((2 / T) * ∑ i : ι, ∑ j : ι, traffic M i j *
              ∫ t in (0 : ℝ)..T, (semigroupApply M t g j - semigroupApply M t g i) ^ 2) by ring]
        congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      exact hcomm.symm
    have hftc := normSqPi_sub_semigroupApply_eq_two_integral_dirichlet M g T
    have hrew : (2 / T) * ∫ t in (0 : ℝ)..T, dirichlet M (semigroupApply M t g) =
        (variance M f - normSqPi M (semigroupApply M T g)) / T := by
      have hVeq : normSqPi M g = variance M f := rfl
      rw [show (2 / T) * ∫ t in (0 : ℝ)..T, dirichlet M (semigroupApply M t g) =
        (2 * ∫ t in (0 : ℝ)..T, dirichlet M (semigroupApply M t g)) / T by ring, ← hftc, hVeq]
    linarith
  -- (c) Generator IBP
  have hIBP : (∀ i, gen M X i = -ω * Y i + (2 / T) * (semigroupApply M T g i - g i)) ∧
      (∀ i, gen M Y i = ω * X i) := by
    have hgen_int : ∀ (φ : ℝ → ℝ), Continuous φ → ∀ i : ι,
        gen M (fun j => ∫ t in (0 : ℝ)..T, φ t * semigroupApply M t g j) i =
        ∫ t in (0 : ℝ)..T, φ t * gen M (semigroupApply M t g) i := by
      intro φ hφ i
      unfold gen
      have h1 : ∑ j : ι, M.k i j *
            ((∫ t in (0 : ℝ)..T, φ t * semigroupApply M t g j) -
             (∫ t in (0 : ℝ)..T, φ t * semigroupApply M t g i)) =
          ∑ j : ι, ∫ t in (0 : ℝ)..T, M.k i j * (φ t * (semigroupApply M t g j - semigroupApply M t g i)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hi1 : IntervalIntegrable (fun t => φ t * semigroupApply M t g j) volume 0 T :=
          (hφ.mul (continuous_semigroupApply M g j)).intervalIntegrable 0 T
        have hi2 : IntervalIntegrable (fun t => φ t * semigroupApply M t g i) volume 0 T :=
          (hφ.mul (continuous_semigroupApply M g i)).intervalIntegrable 0 T
        rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_const_mul]
        congr 1; ext t; ring
      have hfj : ∀ j ∈ (Finset.univ : Finset ι),
          IntervalIntegrable (fun t => M.k i j * (φ t * (semigroupApply M t g j - semigroupApply M t g i)))
            volume 0 T := fun j _ =>
        (continuous_const.mul (hφ.mul ((continuous_semigroupApply M g j).sub
          (continuous_semigroupApply M g i)))).intervalIntegrable 0 T
      rw [h1, ← intervalIntegral.integral_finsetSum hfj]
      congr 1; ext t; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    constructor
    · intro i
      have hX_pull : gen M X i = (2 / T) * gen M (fun j => ∫ t in (0 : ℝ)..T, Real.cos (ω * t) * semigroupApply M t g j) i := by
        unfold gen X; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hX_pull, hgen_int (fun t => Real.cos (ω * t)) (Real.continuous_cos.comp (continuous_const.mul continuous_id)) i]
      have hgen_cont : Continuous (fun t => gen M (semigroupApply M t g) i) := by
        unfold gen; exact continuous_finsetSum _ fun j _ =>
          continuous_const.mul ((continuous_semigroupApply M g j).sub (continuous_semigroupApply M g i))
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := fun t => Real.cos (ω * t)) (v := fun t => semigroupApply M t g i)
        (u' := fun t => -ω * Real.sin (ω * t)) (v' := fun t => gen M (semigroupApply M t g) i)
        (a := 0) (b := T)
        (fun t _ => by
          have h2 := (Real.hasDerivAt_cos (ω * t)).comp t (w_hasDerivAt_const_mul_id ω t)
          have hv : -Real.sin (ω * t) * ω = -ω * Real.sin (ω * t) := by ring
          rwa [hv] at h2)
        (fun t _ => hasDerivAt_semigroupApply M g i t)
        ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 T)
        (hgen_cont.intervalIntegrable 0 T)
      rw [hibp, hωT, Real.cos_two_pi, mul_zero, Real.cos_zero, semigroupApply_zero]
      have hpull_neg : ∫ t in (0 : ℝ)..T, -ω * Real.sin (ω * t) * semigroupApply M t g i =
          (-ω) * ∫ t in (0 : ℝ)..T, Real.sin (ω * t) * semigroupApply M t g i := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
      rw [hpull_neg]; simp only [Y]; ring
    · intro i
      have hY_pull : gen M Y i = -(2 / T) * gen M (fun j => ∫ t in (0 : ℝ)..T, Real.sin (ω * t) * semigroupApply M t g j) i := by
        unfold gen Y; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hY_pull, hgen_int (fun t => Real.sin (ω * t)) (Real.continuous_sin.comp (continuous_const.mul continuous_id)) i]
      have hgen_cont : Continuous (fun t => gen M (semigroupApply M t g) i) := by
        unfold gen; exact continuous_finsetSum _ fun j _ =>
          continuous_const.mul ((continuous_semigroupApply M g j).sub (continuous_semigroupApply M g i))
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := fun t => Real.sin (ω * t)) (v := fun t => semigroupApply M t g i)
        (u' := fun t => ω * Real.cos (ω * t)) (v' := fun t => gen M (semigroupApply M t g) i)
        (a := 0) (b := T)
        (fun t _ => by
          have h2 := (Real.hasDerivAt_sin (ω * t)).comp t (w_hasDerivAt_const_mul_id ω t)
          have hv : Real.cos (ω * t) * ω = ω * Real.cos (ω * t) := by ring
          rwa [hv] at h2)
        (fun t _ => hasDerivAt_semigroupApply M g i t)
        ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 T)
        (hgen_cont.intervalIntegrable 0 T)
      rw [hibp, hωT, Real.sin_two_pi, mul_zero, Real.sin_zero]
      have hpull_pos : ∫ t in (0 : ℝ)..T, ω * Real.cos (ω * t) * semigroupApply M t g i =
          ω * ∫ t in (0 : ℝ)..T, Real.cos (ω * t) * semigroupApply M t g i := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
      rw [hpull_pos]; simp only [X]; ring
  exact ⟨hZ_sup, hDZ_le, hIBP⟩

end OnePeriodCore

/-! ### Theorem 2: Three Full-Period Clean-Clock Witnesses -/

set_option maxHeartbeats 400000 in
theorem thm_2_one_period_witnesses_proof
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
      improvedWitnessRHS C V ω ≤ entropyProd M) := by
  intro V C T η δ
  obtain ⟨hnn, hE_le, hE_ge_2η, hE_ge_τ, hK0_cov, hresid_le⟩ :=
    onePeriod_path_estimates M f ω hω hV
  have hovershoot := onePeriod_overshoot_estimate M f hf ω hω hV hnn.2 hE_le hresid_le
  obtain ⟨hZ_sup, hDZ_le, ⟨hLX, hLY⟩⟩ := onePeriod_sup_dirichlet_ibp M f hf ω hω
  refine ⟨hnn, fun hη0 hη1 => ?_⟩
  set g := centered M f
  set τ := onePeriodTau η
  set K0 := onePeriodK0 C V ω T
  set X : ι → ℝ := fun i => (2 / T) * ∫ t in (0 : ℝ)..T, Real.cos (ω * t) * semigroupApply M t g i
  set Y : ι → ℝ := fun i => -(2 / T) * ∫ t in (0 : ℝ)..T, Real.sin (ω * t) * semigroupApply M t g i
  set Z : ι → ℝ × ℝ := fun i => (X i, Y i)
  set E := normSqPi M X + normSqPi M Y
  have hT : 0 < T := div_pos (by positivity) hω
  have hT0 : T ≠ 0 := ne_of_gt hT
  have hV0 : V ≠ 0 := ne_of_gt hV
  have hσ_nn : 0 ≤ entropyProd M := entropyProd_nonneg M
  have hDZ_nn : 0 ≤ dirichletPair M Z := dirichletPair_nonneg M Z
  have hτ_pos : 0 < τ := by unfold τ onePeriodTau; nlinarith
  have hCT : C T = V * (1 - η) := by unfold η onePeriodEta; field_simp [hV0]; ring
  have hPT_le_V : normSqPi M (semigroupApply M T g) ≤ V := normSqPi_semigroupApply_le M g hT.le
  have hPT_diff_τ : V - normSqPi M (semigroupApply M T g) ≤ V * τ := by
    have hcs := w_innerPi_cauchy_schwarz M g (semigroupApply M T g)
    have hCeq : innerPi M g (semigroupApply M T g) = C T := rfl
    have hVeq : normSqPi M g = V := rfl
    rw [hCeq, hCT, hVeq] at hcs
    have hPT_ge : V * (1 - η) ^ 2 ≤ normSqPi M (semigroupApply M T g) := by nlinarith
    unfold τ onePeriodTau; nlinarith
  have hDZ_τ : dirichletPair M Z ≤ V * τ / T := le_trans hDZ_le (by gcongr)
  have hDZ_2η : dirichletPair M Z ≤ 2 * V * η / T := by
    refine le_trans hDZ_τ ?_
    unfold τ onePeriodTau
    have : V * (2 * η - η ^ 2) ≤ 2 * V * η := by nlinarith [sq_nonneg η]
    gcongr
  have hPT_sub_g : normSqPi M (fun i => semigroupApply M T g i - g i) ≤ 2 * V * η := by
    have hexp : normSqPi M (fun i => semigroupApply M T g i - g i) =
        normSqPi M (semigroupApply M T g) + V - 2 * C T := by
      unfold V variance C autocov normSqPi innerPi
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, hCT]; linarith
  -- (1) Clipped witness
  have hclip : clippedWitnessRHS C V ω ≤ entropyProd M := by
    unfold clippedWitnessRHS; dsimp only
    set arg := ω * T * (1 - (δ + 2 * η) - betaClip δ) - 2 * Real.sqrt η - η
    rcases le_or_gt arg 0 with harg0 | harg_pos
    · rw [max_eq_left harg0]; simp [hσ_nn]
    · rw [max_eq_right harg_pos.le]
      let ϱ : ι → ℝ := fun i => Real.sqrt (normSq2 (Z i))
      let q : ι → ℝ × ℝ := fun i => (1 / max 1 (ϱ i)) • rotJ (Z i)
      have hq_norm : ∀ i, normSq2 (q i) ≤ 1 ^ 2 := by
        intro i
        simp only [q, normSq2, rotJ, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, one_pow]
        have h1 : (1 / max 1 (ϱ i) * -(Z i).2) ^ 2 + (1 / max 1 (ϱ i) * (Z i).1) ^ 2 =
            normSq2 (Z i) / (max 1 (ϱ i)) ^ 2 := by unfold normSq2; ring
        rw [h1, ← Real.sq_sqrt (by unfold normSq2; positivity : 0 ≤ normSq2 (Z i))]
        exact div_le_one_of_le₀ (by nlinarith [le_max_right 1 (ϱ i), Real.sqrt_nonneg (normSq2 (Z i))]) (by positivity)
      have hDq_le : dirichletPair M q ≤ dirichletPair M Z := by
        unfold dirichletPair dirichlet
        rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have hnonexp := unit_disk_proj_nonexpansive (rotJ (Z i)) (rotJ (Z j))
        dsimp only at hnonexp
        have hrot_norm : ∀ u : ℝ × ℝ, normSq2 (rotJ u) = normSq2 u := fun u => by
          unfold normSq2 rotJ; ring
        have hrot_sub : rotJ (Z j) - rotJ (Z i) = rotJ (Z j - Z i) := by
          ext
          · simp [rotJ]; ring
          · simp [rotJ]
        have hq_eq : ∀ k : ι, (1 / max 1 (Real.sqrt (normSq2 (rotJ (Z k))))) • rotJ (Z k) = q k := fun k => by
          simp only [q, ϱ, hrot_norm]
        simp only [hq_eq, hrot_sub] at hnonexp
        rw [hrot_norm] at hnonexp
        have hmul := mul_le_mul_of_nonneg_left hnonexp (traffic_nonneg M i j)
        have hL : traffic M i j * ((q j).1 - (q i).1) ^ 2 + traffic M i j * ((q j).2 - (q i).2) ^ 2 =
            traffic M i j * normSq2 (q j - q i) := by unfold normSq2; simp; ring
        have hR : traffic M i j * ((Z j).1 - (Z i).1) ^ 2 + traffic M i j * ((Z j).2 - (Z i).2) ^ 2 =
            traffic M i j * normSq2 (Z j - Z i) := by unfold normSq2; simp; ring
        linarith
      have hupper : ∑ i : ι, M.pi i * dot2 (q i) (gen M X i, gen M Y i) ≤
          Real.sqrt (entropyProd M * dirichletPair M Z) + dirichletPair M Z := by
        have hsplit : ∑ i : ι, M.pi i * dot2 (q i) (gen M X i, gen M Y i) =
            (∑ i : ι, M.pi i * dot2 (q i) (genSym M X i, genSym M Y i)) +
            (∑ i : ι, M.pi i * dot2 (q i) (genSkew M X i, genSkew M Y i)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold dot2
          rw [gen_eq_sym_add_skew M X i, gen_eq_sym_add_skew M Y i]; ring
        rw [hsplit]
        have hsym := le_trans (le_abs_self _) (w_pair_sym_cauchy_schwarz M q Z)
        have hsym2 : Real.sqrt (dirichletPair M q) * Real.sqrt (dirichletPair M Z) ≤ dirichletPair M Z := by
          have := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hDq_le) (Real.sqrt_nonneg (dirichletPair M Z))
          rwa [Real.mul_self_sqrt hDZ_nn] at this
        have hskew := le_trans (le_abs_self _) (w_pair_skew_bound M q Z zero_le_one hq_norm)
        rw [one_mul] at hskew
        linarith
      have hq_rot : ∑ i : ι, M.pi i * dot2 (q i) (rotJ (Z i)) =
          E - ∑ i : ι, M.pi i * ϱ i * max 0 (ϱ i - 1) := by
        have hpt : ∀ i : ι, M.pi i * dot2 (q i) (rotJ (Z i)) =
            M.pi i * (X i ^ 2 + Y i ^ 2) - M.pi i * ϱ i * max 0 (ϱ i - 1) := by
          intro i
          have hdot : dot2 (q i) (rotJ (Z i)) = normSq2 (Z i) / max 1 (ϱ i) := by
            simp only [q, dot2, rotJ, normSq2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
          rw [hdot]
          have hsq : normSq2 (Z i) = ϱ i ^ 2 := (Real.sq_sqrt (by unfold normSq2; positivity)).symm
          have hxy : X i ^ 2 + Y i ^ 2 = normSq2 (Z i) := rfl
          rw [hxy, hsq]
          rcases le_or_gt (ϱ i) 1 with h1 | h1
          · rw [max_eq_left h1, max_eq_left (by linarith), div_one]; ring
          · rw [max_eq_right h1.le, max_eq_right (by linarith)]
            have hϱ0 : ϱ i ≠ 0 := ne_of_gt (lt_trans zero_lt_one h1)
            field_simp [hϱ0]; ring
        simp_rw [hpt, Finset.sum_sub_distrib]
        congr 1; unfold E normSqPi innerPi; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hq_end : |innerPi M (fun i => (q i).1) (fun i => semigroupApply M T g i - g i)| ≤
          2 * V * Real.sqrt η := by
        have hcs := w_innerPi_cauchy_schwarz M (fun i => (q i).1) (fun i => semigroupApply M T g i - g i)
        have hq1_le : normSqPi M (fun i => (q i).1) ≤ E := by
          unfold E normSqPi innerPi; rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : (q i).1 ^ 2 ≤ normSq2 (Z i) := by
            simp only [q, rotJ, Prod.smul_fst, smul_eq_mul, mul_pow, neg_sq]
            have hle1 : (1 / max 1 (ϱ i)) ^ 2 ≤ 1 := by
              have : 1 / max 1 (ϱ i) ≤ 1 := div_le_one_of_le₀ (le_max_left 1 (ϱ i)) (by positivity)
              nlinarith [show (0 : ℝ) ≤ 1 / max 1 (ϱ i) by positivity]
            unfold normSq2; nlinarith [sq_nonneg (Z i).1, sq_nonneg (Z i).2]
          have := mul_le_mul_of_nonneg_left h1 (M.hpi_pos i).le
          unfold normSq2 at this; linarith
        have hsq : innerPi M (fun i => (q i).1) (fun i => semigroupApply M T g i - g i) ^ 2 ≤
            (2 * V * Real.sqrt η) ^ 2 := by
          calc _ ≤ normSqPi M (fun i => (q i).1) * normSqPi M (fun i => semigroupApply M T g i - g i) := hcs
            _ ≤ (2 * V) * (2 * V * η) := mul_le_mul (le_trans hq1_le hE_le) hPT_sub_g
                (w_normSqPi_nonneg M _) (by positivity)
            _ = (2 * V * Real.sqrt η) ^ 2 := by rw [mul_pow, Real.sq_sqrt hη0.le]; ring
        have habs := Real.abs_le_sqrt hsq
        rwa [Real.sqrt_sq (by positivity)] at habs
      have hlower : 2 * V * ω * (1 - (δ + 2 * η) - betaClip δ) - (4 * V * Real.sqrt η) / T ≤
          ∑ i : ι, M.pi i * dot2 (q i) (gen M X i, gen M Y i) := by
        have hrew : ∑ i : ι, M.pi i * dot2 (q i) (gen M X i, gen M Y i) =
            ω * (∑ i : ι, M.pi i * dot2 (q i) (rotJ (Z i))) +
            (2 / T) * innerPi M (fun i => (q i).1) (fun i => semigroupApply M T g i - g i) := by
          unfold innerPi dot2 rotJ
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hLX i, hLY i]; ring
        rw [hrew, hq_rot]
        have h1 : 2 * V * (1 - (δ + 2 * η) - betaClip δ) ≤
            E - ∑ i : ι, M.pi i * ϱ i * max 0 (ϱ i - 1) := by
          have hE' : 2 * V * (1 - δ - 2 * η) ≤ E := hE_ge_2η
          have hov' : ∑ i : ι, M.pi i * ϱ i * max 0 (ϱ i - 1) ≤ 2 * V * betaClip δ := hovershoot
          have h1eq : 2 * V * (1 - (δ + 2 * η) - betaClip δ) =
              2 * V * (1 - δ - 2 * η) - 2 * V * betaClip δ := by ring
          linarith
        have h2 : -(2 * V * Real.sqrt η) ≤
            innerPi M (fun i => (q i).1) (fun i => semigroupApply M T g i - g i) :=
          (abs_le.mp hq_end).1
        have h3 := mul_le_mul_of_nonneg_left h1 hω.le
        have h4 := mul_le_mul_of_nonneg_left h2 (div_nonneg zero_le_two hT.le)
        have h3eq : ω * (2 * V * (1 - (δ + 2 * η) - betaClip δ)) =
            2 * V * ω * (1 - (δ + 2 * η) - betaClip δ) := by ring
        have h4eq : (2 / T) * -(2 * V * Real.sqrt η) = -(4 * V * Real.sqrt η / T) := by ring
        have hstep4 : -(4 * V * Real.sqrt η) / T = -(4 * V * Real.sqrt η / T) := by ring
        linarith
      have hkey : (2 * V / T) * arg ≤ Real.sqrt (entropyProd M * (2 * V * η / T)) := by
        have hDZ_sqrt : Real.sqrt (entropyProd M * dirichletPair M Z) ≤
            Real.sqrt (entropyProd M * (2 * V * η / T)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hDZ_2η hσ_nn)
        have hstep : (2 * V / T) * arg =
            2 * V * ω * (1 - (δ + 2 * η) - betaClip δ) - (4 * V * Real.sqrt η) / T - 2 * V * η / T := by
          simp only [arg]; field_simp [hT0]; ring
        linarith
      have hsq : ((2 * V / T) * arg) ^ 2 ≤ entropyProd M * (2 * V * η / T) := by
        have h1 := pow_le_pow_left₀ (mul_nonneg (div_nonneg (by positivity) hT.le) harg_pos.le) hkey 2
        rwa [Real.sq_sqrt (mul_nonneg hσ_nn (div_nonneg (by positivity) hT.le))] at h1
      have hfac : 2 * V / (T * η) * arg ^ 2 = ((2 * V / T) * arg) ^ 2 / (2 * V * η / T) := by
        field_simp [hV0, hT0, ne_of_gt hη0]
      rw [hfac]
      exact (div_le_iff₀ (div_pos (by positivity) hT)).mpr (by linarith)
  -- (2) Simple unclipped witness
  have hsimple : simpleWitnessRHS C V ω ≤ entropyProd M := by
    unfold simpleWitnessRHS; dsimp only
    set arg := ω * T * (1 - (δ + 2 * η)) - 2 * Real.sqrt η
    rcases le_or_gt arg 0 with harg0 | harg_pos
    · rw [max_eq_left harg0, zero_pow (by norm_num), mul_zero]; exact hσ_nn
    · rw [max_eq_right harg_pos.le]
      let q : ι → ℝ × ℝ := fun i => rotJ (Z i)
      have hq_norm : ∀ i, normSq2 (q i) ≤ (4 / Real.pi) ^ 2 := fun i => by
        have : normSq2 (q i) = normSq2 (Z i) := by unfold q normSq2 rotJ; ring
        rw [this]; exact hZ_sup i
      have hupper : ∑ i : ι, M.pi i * dot2 (q i) (gen M X i, gen M Y i) ≤
          (4 / Real.pi) * Real.sqrt (entropyProd M * dirichletPair M Z) := by
        have hsplit : ∑ i : ι, M.pi i * dot2 (q i) (gen M X i, gen M Y i) =
            (∑ i : ι, M.pi i * dot2 (q i) (genSym M X i, genSym M Y i)) +
            (∑ i : ι, M.pi i * dot2 (q i) (genSkew M X i, genSkew M Y i)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold dot2
          rw [gen_eq_sym_add_skew M X i, gen_eq_sym_add_skew M Y i]; ring
        rw [hsplit, w_pair_sym_rotJ_zero M Z, zero_add]
        exact le_trans (le_abs_self _) (w_pair_skew_bound M q Z (by positivity) hq_norm)
      have hq_end : |innerPi M (fun i => -Y i) (fun i => semigroupApply M T g i - g i)| ≤
          2 * V * Real.sqrt η := by
        have hcs := w_innerPi_cauchy_schwarz M (fun i => -Y i) (fun i => semigroupApply M T g i - g i)
        have hY_le : normSqPi M (fun i => -Y i) ≤ E := by
          have : normSqPi M (fun i => -Y i) = normSqPi M Y := by
            unfold normSqPi innerPi; refine Finset.sum_congr rfl fun i _ => by ring
          rw [this]; linarith [w_normSqPi_nonneg M X]
        have hsq : innerPi M (fun i => -Y i) (fun i => semigroupApply M T g i - g i) ^ 2 ≤
            (2 * V * Real.sqrt η) ^ 2 := by
          calc _ ≤ normSqPi M (fun i => -Y i) * normSqPi M (fun i => semigroupApply M T g i - g i) := hcs
            _ ≤ (2 * V) * (2 * V * η) := mul_le_mul (le_trans hY_le hE_le) hPT_sub_g
                (w_normSqPi_nonneg M _) (by positivity)
            _ = (2 * V * Real.sqrt η) ^ 2 := by rw [mul_pow, Real.sq_sqrt hη0.le]; ring
        have habs := Real.abs_le_sqrt hsq
        rwa [Real.sqrt_sq (by positivity)] at habs
      have hrew : ∑ i : ι, M.pi i * dot2 (q i) (gen M X i, gen M Y i) =
          ω * E + (2 / T) * innerPi M (fun i => -Y i) (fun i => semigroupApply M T g i - g i) := by
        unfold q E normSqPi innerPi dot2 rotJ
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hLX i, hLY i]; ring
      have hkey : (2 * V / T) * arg ≤ (4 / Real.pi) * Real.sqrt (entropyProd M * (2 * V * η / T)) := by
        have hDZ_sqrt : Real.sqrt (entropyProd M * dirichletPair M Z) ≤
            Real.sqrt (entropyProd M * (2 * V * η / T)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hDZ_2η hσ_nn)
        have h2 := (abs_le.mp hq_end).1
        have hstep : (2 * V / T) * arg = 2 * V * ω * (1 - (δ + 2 * η)) - (4 * V * Real.sqrt η) / T := by
          simp only [arg]; field_simp [hT0]; ring
        have hmul1 : 2 * V * ω * (1 - (δ + 2 * η)) ≤ ω * E := by
          have hE' : 2 * V * (1 - δ - 2 * η) ≤ E := hE_ge_2η
          have h1 := mul_le_mul_of_nonneg_left hE' hω.le
          have h1eq : ω * (2 * V * (1 - δ - 2 * η)) = 2 * V * ω * (1 - (δ + 2 * η)) := by ring
          linarith
        have hmul2 : -(4 * V * Real.sqrt η) / T ≤
            (2 / T) * innerPi M (fun i => -Y i) (fun i => semigroupApply M T g i - g i) := by
          have h4 := mul_le_mul_of_nonneg_left h2 (div_nonneg zero_le_two hT.le)
          have h4eq : (2 / T) * -(2 * V * Real.sqrt η) = -(4 * V * Real.sqrt η) / T := by ring
          linarith
        have hmul3 : (4 / Real.pi) * Real.sqrt (entropyProd M * dirichletPair M Z) ≤
            (4 / Real.pi) * Real.sqrt (entropyProd M * (2 * V * η / T)) :=
          mul_le_mul_of_nonneg_left hDZ_sqrt (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) Real.pi_pos.le)
        have hstep4 : -(4 * V * Real.sqrt η) / T = -(4 * V * Real.sqrt η / T) := by ring
        linarith
      have hsq : ((2 * V / T) * arg) ^ 2 ≤ (4 / Real.pi) ^ 2 * (entropyProd M * (2 * V * η / T)) := by
        have h1 := pow_le_pow_left₀ (mul_nonneg (div_nonneg (by positivity) hT.le) harg_pos.le) hkey 2
        rw [mul_pow (4 / Real.pi), Real.sq_sqrt (mul_nonneg hσ_nn (div_nonneg (by positivity) hT.le))] at h1
        exact h1
      have hfac : Real.pi ^ 2 / 16 * (2 * V / (T * η)) * arg ^ 2 =
          ((2 * V / T) * arg) ^ 2 / ((4 / Real.pi) ^ 2 * (2 * V * η / T)) := by
        field_simp [hV0, hT0, ne_of_gt hη0, ne_of_gt Real.pi_pos]; ring
      rw [hfac]
      exact (div_le_iff₀ (mul_pos (sq_pos_of_pos (div_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos))
        (div_pos (by positivity) hT))).mpr (by linarith)
  -- (3) Sharpened endpoint-signed unclipped witness
  have himproved : improvedWitnessRHS C V ω ≤ entropyProd M := by
    unfold improvedWitnessRHS; dsimp only
    set arg := ω * T * (1 - δ - τ) + K0 - Real.sqrt 2 * τ
    rcases le_or_gt arg 0 with harg0 | harg_pos
    · rw [max_eq_left harg0, zero_pow (by norm_num), mul_zero]; exact hσ_nn
    · rw [max_eq_right harg_pos.le]
      let q : ι → ℝ × ℝ := fun i => rotJ (Z i)
      have hq_norm : ∀ i, normSq2 (q i) ≤ (4 / Real.pi) ^ 2 := fun i => by
        have : normSq2 (q i) = normSq2 (Z i) := by unfold q normSq2 rotJ; ring
        rw [this]; exact hZ_sup i
      have hupper : ∑ i : ι, M.pi i * dot2 (q i) (gen M X i, gen M Y i) ≤
          (4 / Real.pi) * Real.sqrt (entropyProd M * dirichletPair M Z) := by
        have hsplit : ∑ i : ι, M.pi i * dot2 (q i) (gen M X i, gen M Y i) =
            (∑ i : ι, M.pi i * dot2 (q i) (genSym M X i, genSym M Y i)) +
            (∑ i : ι, M.pi i * dot2 (q i) (genSkew M X i, genSkew M Y i)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold dot2
          rw [gen_eq_sym_add_skew M X i, gen_eq_sym_add_skew M Y i]; ring
        rw [hsplit, w_pair_sym_rotJ_zero M Z, zero_add]
        exact le_trans (le_abs_self _) (w_pair_skew_bound M q Z (by positivity) hq_norm)
      have hrew : ∑ i : ι, M.pi i * dot2 (q i) (gen M X i, gen M Y i) =
          ω * E + (2 / T) * innerPi M (fun i => -Y i) (fun i => semigroupApply M T g i - g i) := by
        unfold q E normSqPi innerPi dot2 rotJ
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hLX i, hLY i]; ring
      have hcov := hK0_cov hη0 hη1
      have hE_τ := hE_ge_τ hη0 hη1
      have hkey : (2 * V / T) * arg ≤ (4 / Real.pi) * Real.sqrt (entropyProd M * (V * τ / T)) := by
        have hDZ_sqrt : Real.sqrt (entropyProd M * dirichletPair M Z) ≤
            Real.sqrt (entropyProd M * (V * τ / T)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hDZ_τ hσ_nn)
        have hstep : (2 * V / T) * arg =
            2 * V * ω * (1 - δ - τ) + (2 / T) * (V * K0 - Real.sqrt 2 * V * τ) := by
          simp only [arg]; field_simp [hT0]; ring
        have hmul1 : 2 * V * ω * (1 - δ - τ) ≤ ω * E := by
          have hE' : 2 * V * (1 - δ - τ) ≤ E := hE_τ
          have h1 := mul_le_mul_of_nonneg_left hE' hω.le
          have h1eq : ω * (2 * V * (1 - δ - τ)) = 2 * V * ω * (1 - δ - τ) := by ring
          linarith
        have hmul2 : (2 / T) * (V * K0 - Real.sqrt 2 * V * τ) ≤
            (2 / T) * innerPi M (fun i => -Y i) (fun i => semigroupApply M T g i - g i) := by
          have hlow : V * K0 - Real.sqrt 2 * V * τ ≤
              innerPi M (fun i => -Y i) (fun i => semigroupApply M T g i - g i) := by
            linarith [(abs_le.mp hcov).2]
          exact mul_le_mul_of_nonneg_left hlow (div_nonneg zero_le_two hT.le)
        have hmul3 : (4 / Real.pi) * Real.sqrt (entropyProd M * dirichletPair M Z) ≤
            (4 / Real.pi) * Real.sqrt (entropyProd M * (V * τ / T)) :=
          mul_le_mul_of_nonneg_left hDZ_sqrt (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) Real.pi_pos.le)
        linarith
      have hsq : ((2 * V / T) * arg) ^ 2 ≤ (4 / Real.pi) ^ 2 * (entropyProd M * (V * τ / T)) := by
        have h1 := pow_le_pow_left₀ (mul_nonneg (div_nonneg (by positivity) hT.le) harg_pos.le) hkey 2
        rw [mul_pow (4 / Real.pi), Real.sq_sqrt (mul_nonneg hσ_nn (div_nonneg (mul_nonneg hV.le hτ_pos.le) hT.le))] at h1
        exact h1
      have hfac : Real.pi ^ 2 / 16 * (4 * V / (T * τ)) * arg ^ 2 =
          ((2 * V / T) * arg) ^ 2 / ((4 / Real.pi) ^ 2 * (V * τ / T)) := by
        field_simp [hV0, hT0, ne_of_gt hτ_pos, ne_of_gt Real.pi_pos]; ring
      rw [hfac]
      exact (div_le_iff₀ (mul_pos (sq_pos_of_pos (div_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos))
        (div_pos (mul_pos hV hτ_pos) hT))).mpr (by linarith)
  exact ⟨hclip, hsimple, himproved⟩

/-! ### Section 4.1(4): Clean-Sinusoid Variance Ceiling -/

theorem clean_sinusoid_variance_ceiling_proof
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : FiniteMarkovChain ι)
    (f : ι → ℝ) (hf : ∀ i, |f i| ≤ 1) (ω : ℝ) (hω : 0 < ω)
    (hV : 0 < variance M f) :
    let V := variance M f
    let C := autocov M f
    let T := 2 * Real.pi / ω
    let η := onePeriodEta C V T
    let δ := onePeriodDelta C V ω T
    let α := 1 - (δ + 2 * η) - betaClip δ
    0 < α → V ≤ 1 / (2 * α ^ 2) := by
  intro V C T η δ α hα
  obtain ⟨hnn, hE_le, hE_ge_2η, _, _, hresid_le⟩ := onePeriod_path_estimates M f ω hω hV
  have hovershoot := onePeriod_overshoot_estimate M f hf ω hω hV hnn.2 hE_le hresid_le
  set g := centered M f
  set X : ι → ℝ := fun i => (2 / T) * ∫ t in (0 : ℝ)..T, Real.cos (ω * t) * semigroupApply M t g i
  set Y : ι → ℝ := fun i => -(2 / T) * ∫ t in (0 : ℝ)..T, Real.sin (ω * t) * semigroupApply M t g i
  set Z : ι → ℝ × ℝ := fun i => (X i, Y i)
  set E := normSqPi M X + normSqPi M Y
  let ϱ : ι → ℝ := fun i => Real.sqrt (normSq2 (Z i))
  have h1 : 2 * V * α ≤ E - ∑ i : ι, M.pi i * ϱ i * max 0 (ϱ i - 1) := by
    have hE' : 2 * V * (1 - δ - 2 * η) ≤ E := hE_ge_2η
    have hov' : ∑ i : ι, M.pi i * ϱ i * max 0 (ϱ i - 1) ≤ 2 * V * betaClip δ := hovershoot
    have : 2 * V * α = 2 * V * (1 - δ - 2 * η) - 2 * V * betaClip δ := by simp only [α]; ring
    linarith
  have h2 : E - ∑ i : ι, M.pi i * ϱ i * max 0 (ϱ i - 1) ≤ ∑ i : ι, M.pi i * ϱ i := by
    have hE_eq : E = ∑ i : ι, M.pi i * ϱ i ^ 2 := by
      unfold E normSqPi innerPi
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.sq_sqrt (by unfold normSq2; positivity)]; unfold normSq2; ring
    rw [hE_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hpt : ϱ i ^ 2 - ϱ i * max 0 (ϱ i - 1) ≤ ϱ i := by
      rcases le_or_gt (ϱ i) 1 with h | h
      · rw [max_eq_left (by linarith)]; nlinarith [Real.sqrt_nonneg (normSq2 (Z i))]
      · rw [max_eq_right (by linarith)]; nlinarith
    have hmul := mul_le_mul_of_nonneg_left hpt (M.hpi_pos i).le
    linarith
  have h3 : ∑ i : ι, M.pi i * ϱ i ≤ Real.sqrt E := by
    have hcs := w_innerPi_cauchy_schwarz M (fun _ => 1) ϱ
    have hL : innerPi M (fun _ => 1) ϱ = ∑ i : ι, M.pi i * ϱ i := by
      unfold innerPi; refine Finset.sum_congr rfl fun i _ => by ring
    have h1n : normSqPi M (fun _ => 1) = 1 := by
      unfold normSqPi innerPi; simpa using M.hpi_sum
    have hϱn : normSqPi M ϱ = E := by
      unfold E normSqPi innerPi; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := Real.mul_self_sqrt (by unfold normSq2; positivity : 0 ≤ normSq2 (Z i))
      calc M.pi i * ϱ i * ϱ i = M.pi i * (ϱ i * ϱ i) := by ring
        _ = M.pi i * normSq2 (Z i) := by rw [this]
        _ = M.pi i * X i * X i + M.pi i * Y i * Y i := by unfold normSq2; ring
    rw [hL, h1n, hϱn, one_mul] at hcs
    exact Real.le_sqrt_of_sq_le hcs
  have h4 : 2 * V * α ≤ Real.sqrt (2 * V) := le_trans (le_trans h1 h2) (le_trans h3 (Real.sqrt_le_sqrt hE_le))
  have hsq : (2 * V * α) ^ 2 ≤ 2 * V := by
    have := pow_le_pow_left₀ (by positivity) h4 2
    rwa [Real.sq_sqrt (by positivity)] at this
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-! ### Theorem 2: Uniform Clean-Cosine Asymptotics -/

private lemma integral_cos_sq_period_w {ω : ℝ} (hω : 0 < ω) (t : ℝ) :
    ∫ s in (0 : ℝ)..(2 * Real.pi / ω), Real.cos (ω * (t - s)) ^ 2 = Real.pi / ω := by
  set T := 2 * Real.pi / ω
  have hω0 : ω ≠ 0 := ne_of_gt hω
  have htrig : ∀ s : ℝ, Real.cos (ω * (t - s)) ^ 2 =
      (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * ω * t - 2 * ω * s) := by
    intro s
    have h2 := Real.cos_two_mul (ω * (t - s))
    rw [show 2 * (ω * (t - s)) = 2 * ω * t - 2 * ω * s by ring] at h2; linarith
  simp_rw [htrig]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun x : ℝ => -(1 / (4 * ω)) * Real.sin (2 * ω * t - 2 * ω * x))
        ((1 / 2 : ℝ) * Real.cos (2 * ω * t - 2 * ω * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ => 2 * ω * t - 2 * ω * x) (-(2 * ω)) s := by
      have ha := (hasDerivAt_const s (2 * ω * t)).sub (w_hasDerivAt_const_mul_id (2 * ω) s)
      rwa [zero_sub] at ha
    have h2 := ((Real.hasDerivAt_sin (2 * ω * t - 2 * ω * s)).comp s h1).const_mul (-(1 / (4 * ω)))
    have hv : -(1 / (4 * ω)) * (Real.cos (2 * ω * t - 2 * ω * s) * -(2 * ω)) =
        (1 / 2 : ℝ) * Real.cos (2 * ω * t - 2 * ω * s) := by field_simp [hω0]; ring
    rwa [hv] at h2
  have hi : IntervalIntegrable (fun s => (1 / 2 : ℝ) * Real.cos (2 * ω * t - 2 * ω * s)) volume 0 T :=
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.sub (continuous_const.mul continuous_id)))).intervalIntegrable 0 T
  rw [intervalIntegral.integral_add intervalIntegrable_const hi, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi]
  have hper : 2 * ω * t - 2 * ω * T = (2 * ω * t - 2 * ω * 0) - ((2 : ℤ) : ℝ) * (2 * Real.pi) := by
    simp only [T]; push_cast; field_simp [hω0]; ring
  rw [hper, Real.sin_sub_int_mul_two_pi, sub_self, add_zero]
  simp only [T]; ring

theorem thm_2_clean_cosine_asymptotics_proof :
    ∀ ε : ℝ, 0 < ε → ∃ Q0 : ℝ, 0 < Q0 ∧
      ∀ (ω γ V : ℝ), 0 < ω → 0 < γ → Q0 ≤ ω / γ → 0 < V → V ≤ 1 / 2 →
        (2 - ε) * V * ω ^ 2 / γ ≤ clippedWitnessRHS (dampedCosine V ω γ) V ω := by
  intro ε hε
  set ρ : ℝ := min (ε / 4) (1 / 2)
  have hρ_pos : 0 < ρ := lt_min (by linarith) (by norm_num)
  have hρ_le : ρ ≤ ε / 4 := min_le_left _ _
  have hρ_half : ρ ≤ 1 / 2 := min_le_right _ _
  let xMax : ℝ := min 1 (min (ρ / 9) (min ((ρ / 3) ^ 2) ((32 * Real.sqrt 2 / (15 * Real.pi)) * (ρ / 3) ^ ((5 : ℝ) / 2))))
  have hxMax_pos : 0 < xMax := by
    refine lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) ?_))
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨2 * Real.pi / xMax, by positivity, fun ω γ V hω hγ hQ hV _hVhalf => ?_⟩
  set T := 2 * Real.pi / ω
  set x := γ * T
  have hT : 0 < T := div_pos (by positivity) hω
  have hω0 : ω ≠ 0 := ne_of_gt hω
  have hT0 : T ≠ 0 := ne_of_gt hT
  have hV0 : V ≠ 0 := ne_of_gt hV
  have hγ0 : γ ≠ 0 := ne_of_gt hγ
  have hx_eq : x = 2 * Real.pi / (ω / γ) := by simp only [x, T]; field_simp [hω0, hγ0]
  have hx_pos : 0 < x := by positivity
  have hx_le : x ≤ xMax := by
    rw [hx_eq]
    have h1 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (by positivity : 0 < 2 * Real.pi / xMax) hQ
    have h2 : 2 * Real.pi / (2 * Real.pi / xMax) = xMax := by
      rw [div_div_cancel₀ (by positivity)]
    linarith
  have hx_le1 : x ≤ 1 := le_trans hx_le (min_le_left _ _)
  have hx_le_ρ9 : x ≤ ρ / 9 := le_trans hx_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hx_le_sq : x ≤ (ρ / 3) ^ 2 :=
    le_trans hx_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hx_le_beta : x ≤ (32 * Real.sqrt 2 / (15 * Real.pi)) * (ρ / 3) ^ ((5 : ℝ) / 2) :=
    le_trans hx_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hωT : ω * T = 2 * Real.pi := by simp only [T]; field_simp [hω0]
  have hη_eq : onePeriodEta (dampedCosine V ω γ) V T = 1 - Real.exp (-x) := by
    unfold onePeriodEta dampedCosine
    rw [hωT, Real.cos_two_pi, mul_one, mul_div_cancel_left₀ _ hV0]
    congr 2; simp only [x]; ring
  have hη_pos : 0 < onePeriodEta (dampedCosine V ω γ) V T := by
    rw [hη_eq]; linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx_pos)]
  have hη_le : onePeriodEta (dampedCosine V ω γ) V T ≤ x := by
    rw [hη_eq]; linarith [Real.add_one_le_exp (-x)]
  have hδ_bounds : 0 ≤ onePeriodDelta (dampedCosine V ω γ) V ω T ∧
      onePeriodDelta (dampedCosine V ω γ) V ω T ≤ x := by
    have hcos_double : ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, Real.cos (ω * (t - s)) ^ 2 = T ^ 2 / 2 := by
      have : (fun t => ∫ s in (0 : ℝ)..T, Real.cos (ω * (t - s)) ^ 2) = fun _ => T / 2 := by
        ext t; rw [integral_cos_sq_period_w hω t]; simp only [T]; ring
      rw [this, intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
    have hC_int : ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, Real.cos (ω * (t - s)) * dampedCosine V ω γ |t - s| =
        V * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, Real.cos (ω * (t - s)) ^ 2 * Real.exp (-γ * |t - s|) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      unfold dampedCosine
      have hca : Real.cos (ω * |t - s|) = Real.cos (ω * (t - s)) := by
        rcases le_total 0 (t - s) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
      rw [hca]; ring
    have hcont_inner : ∀ t : ℝ, Continuous (fun s => Real.cos (ω * (t - s)) ^ 2 * Real.exp (-γ * |t - s|)) :=
      fun t => ((Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub continuous_id))).pow 2).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp (continuous_const.sub continuous_id))))
    have houter_cont : Continuous (fun t => ∫ s in (0 : ℝ)..T, Real.cos (ω * (t - s)) ^ 2 * Real.exp (-γ * |t - s|)) := by
      have hprod_cont : Continuous (fun p : ℝ × ℝ => Real.cos (ω * (p.1 - p.2)) ^ 2 * Real.exp (-γ * |p.1 - p.2|)) :=
        ((Real.continuous_cos.comp (continuous_const.mul (continuous_fst.sub continuous_snd))).pow 2).mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp (continuous_fst.sub continuous_snd))))
      rw [continuous_iff_continuousAt]
      intro t0
      rw [Metric.continuousAt_iff]
      intro η' hη'
      have hcomp := (isCompact_Icc (a := t0 - 1) (b := t0 + 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := T))
      have hunif := hcomp.uniformContinuousOn_of_continuous hprod_cont.continuousOn
      obtain ⟨δ', hδ'pos, hδ'⟩ := Metric.uniformContinuousOn_iff.mp hunif (η' / (T + 1)) (by positivity)
      refine ⟨min δ' 1, lt_min hδ'pos zero_lt_one, fun t ht => ?_⟩
      have ht_mem : t ∈ Set.Icc (t0 - 1) (t0 + 1) := by
        have h1 : |t - t0| < 1 := by rw [← Real.dist_eq]; exact lt_of_lt_of_le ht (min_le_right _ _)
        rw [abs_lt] at h1; constructor <;> linarith
      have ht0_mem : t0 ∈ Set.Icc (t0 - 1) (t0 + 1) := ⟨by linarith, by linarith⟩
      rw [Real.dist_eq, ← intervalIntegral.integral_sub ((hcont_inner t).intervalIntegrable 0 T)
        ((hcont_inner t0).intervalIntegrable 0 T), ← Real.norm_eq_abs]
      have hb : ‖∫ s in (0 : ℝ)..T, (Real.cos (ω * (t - s)) ^ 2 * Real.exp (-γ * |t - s|) -
            Real.cos (ω * (t0 - s)) ^ 2 * Real.exp (-γ * |t0 - s|))‖ ≤ (η' / (T + 1)) * T := by
        calc _ ≤ (η' / (T + 1)) * |T - 0| := by
              refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
              rw [Set.uIoc_of_le hT.le] at hs
              have hs_mem : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
              have hd : dist (t, s) (t0, s) < δ' := by
                rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
                exact lt_of_lt_of_le ht (min_le_left _ _)
              have hlt := hδ' (t, s) ⟨ht_mem, hs_mem⟩ (t0, s) ⟨ht0_mem, hs_mem⟩ hd
              rw [Real.dist_eq] at hlt; exact hlt.le
          _ = (η' / (T + 1)) * T := by rw [sub_zero, abs_of_pos hT]
      have hlt2 : (η' / (T + 1)) * T < η' := by
        have h1 : T / (T + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        calc (η' / (T + 1)) * T = η' * (T / (T + 1)) := by ring
          _ < η' * 1 := mul_lt_mul_of_pos_left h1 hη'
          _ = η' := mul_one η'
      exact lt_of_le_of_lt hb hlt2
    have hhi_int : ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, Real.cos (ω * (t - s)) ^ 2 * Real.exp (-γ * |t - s|) ≤
        T ^ 2 / 2 := by
      rw [← hcos_double]
      refine intervalIntegral.integral_mono_on hT.le (houter_cont.intervalIntegrable 0 T)
        (by
          have : (fun t => ∫ s in (0 : ℝ)..T, Real.cos (ω * (t - s)) ^ 2) = fun _ => T / 2 := by
            ext t; rw [integral_cos_sq_period_w hω t]; simp only [T]; ring
          rw [this]; exact intervalIntegrable_const) fun t _ => ?_
      refine intervalIntegral.integral_mono_on hT.le ((hcont_inner t).intervalIntegrable 0 T)
        (((Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub continuous_id))).pow 2).intervalIntegrable 0 T)
        fun s _ => ?_
      have hexp1 : Real.exp (-γ * |t - s|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (t - s)])
      nlinarith [sq_nonneg (Real.cos (ω * (t - s)))]
    have hlo_int : (1 - x) * (T ^ 2 / 2) ≤
        ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, Real.cos (ω * (t - s)) ^ 2 * Real.exp (-γ * |t - s|) := by
      rw [← hcos_double, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hT.le
        (by
          have : (fun t => (1 - x) * ∫ s in (0 : ℝ)..T, Real.cos (ω * (t - s)) ^ 2) = fun _ => (1 - x) * (T / 2) := by
            ext t; rw [integral_cos_sq_period_w hω t]; simp only [T]; ring
          rw [this]; exact intervalIntegrable_const)
        (houter_cont.intervalIntegrable 0 T) fun t ht => ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hT.le
        ((continuous_const.mul ((Real.continuous_cos.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).pow 2)).intervalIntegrable 0 T)
        ((hcont_inner t).intervalIntegrable 0 T) fun s hs => ?_
      have habs_le : |t - s| ≤ T := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
      have hexp_ge : 1 - x ≤ Real.exp (-γ * |t - s|) := by
        have h1 := Real.add_one_le_exp (-γ * |t - s|)
        have h2 : γ * |t - s| ≤ x := by simp only [x]; nlinarith
        linarith
      nlinarith [sq_nonneg (Real.cos (ω * (t - s)))]
    unfold onePeriodDelta
    rw [hC_int]
    have hrew : 1 - 2 / (V * T ^ 2) * (V * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T,
          Real.cos (ω * (t - s)) ^ 2 * Real.exp (-γ * |t - s|)) =
        1 - (2 / T ^ 2) * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T,
          Real.cos (ω * (t - s)) ^ 2 * Real.exp (-γ * |t - s|) := by
      field_simp [hV0, hT0]
    rw [hrew]
    constructor
    · have := mul_le_mul_of_nonneg_left hhi_int (by positivity : 0 ≤ 2 / T ^ 2)
      have h1 : (2 / T ^ 2) * (T ^ 2 / 2) = 1 := by field_simp [hT0]
      linarith
    · have := mul_le_mul_of_nonneg_left hlo_int (by positivity : 0 ≤ 2 / T ^ 2)
      have h1 : (2 / T ^ 2) * ((1 - x) * (T ^ 2 / 2)) = 1 - x := by field_simp [hT0]
      linarith
  have hbeta_le : betaClip (onePeriodDelta (dampedCosine V ω γ) V ω T) ≤ ρ / 3 := by
    unfold betaClip
    have harg_nn : 0 ≤ 15 * Real.pi * onePeriodDelta (dampedCosine V ω γ) V ω T / (32 * Real.sqrt 2) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hδ_bounds.1) (by positivity)
    have harg_le : 15 * Real.pi * onePeriodDelta (dampedCosine V ω γ) V ω T / (32 * Real.sqrt 2) ≤
        (ρ / 3) ^ ((5 : ℝ) / 2) := by
      calc 15 * Real.pi * onePeriodDelta (dampedCosine V ω γ) V ω T / (32 * Real.sqrt 2)
          ≤ 15 * Real.pi * x / (32 * Real.sqrt 2) := by gcongr; exact hδ_bounds.2
        _ ≤ 15 * Real.pi * ((32 * Real.sqrt 2 / (15 * Real.pi)) * (ρ / 3) ^ ((5 : ℝ) / 2)) /
            (32 * Real.sqrt 2) := by gcongr
        _ = (ρ / 3) ^ ((5 : ℝ) / 2) := by
            field_simp [ne_of_gt Real.pi_pos, ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    have hr := Real.rpow_le_rpow harg_nn harg_le (by norm_num : (0 : ℝ) ≤ 2 / 5)
    rw [← Real.rpow_mul (by positivity)] at hr
    norm_num at hr
    exact hr
  have hsqrt_le : Real.sqrt (onePeriodEta (dampedCosine V ω γ) V T) ≤ ρ / 3 := by
    calc Real.sqrt (onePeriodEta (dampedCosine V ω γ) V T) ≤ Real.sqrt x := Real.sqrt_le_sqrt hη_le
      _ ≤ Real.sqrt ((ρ / 3) ^ 2) := Real.sqrt_le_sqrt hx_le_sq
      _ = ρ / 3 := Real.sqrt_sq (by positivity)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have harg_ge : 2 * Real.pi * (1 - ρ) ≤
      ω * T * (1 - (onePeriodDelta (dampedCosine V ω γ) V ω T + 2 * onePeriodEta (dampedCosine V ω γ) V T) -
        betaClip (onePeriodDelta (dampedCosine V ω γ) V ω T)) -
      2 * Real.sqrt (onePeriodEta (dampedCosine V ω γ) V T) -
      onePeriodEta (dampedCosine V ω γ) V T := by
    rw [hωT]
    have h1 : onePeriodDelta (dampedCosine V ω γ) V ω T + 2 * onePeriodEta (dampedCosine V ω γ) V T ≤ 3 * x := by
      linarith [hδ_bounds.2, hη_le]
    have h2 : 3 * x ≤ ρ / 3 := by linarith
    have h3 : 2 * Real.sqrt (onePeriodEta (dampedCosine V ω γ) V T) +
        onePeriodEta (dampedCosine V ω γ) V T ≤ 2 * Real.pi * (ρ / 3) := by
      have h3a : 2 * Real.sqrt (onePeriodEta (dampedCosine V ω γ) V T) +
          onePeriodEta (dampedCosine V ω γ) V T ≤ 2 * (ρ / 3) + ρ / 9 := by linarith
      have h3b : 2 * (ρ / 3) + ρ / 9 ≤ 2 * Real.pi * (ρ / 3) := by
        have h7 : (7 / 9 : ℝ) ≤ 2 * Real.pi / 3 := by linarith
        have := mul_le_mul_of_nonneg_right h7 hρ_pos.le
        linarith
      exact le_trans h3a h3b
    have h4 : 2 * Real.pi * ((onePeriodDelta (dampedCosine V ω γ) V ω T +
        2 * onePeriodEta (dampedCosine V ω γ) V T) +
        betaClip (onePeriodDelta (dampedCosine V ω γ) V ω T)) ≤ 2 * Real.pi * (2 * ρ / 3) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    linarith
  unfold clippedWitnessRHS; dsimp only
  have h1mρ_pos : 0 < 1 - ρ := by linarith
  have hmax_ge : 2 * Real.pi * (1 - ρ) ≤
      max 0 (ω * T * (1 - (onePeriodDelta (dampedCosine V ω γ) V ω T + 2 * onePeriodEta (dampedCosine V ω γ) V T) -
        betaClip (onePeriodDelta (dampedCosine V ω γ) V ω T)) -
      2 * Real.sqrt (onePeriodEta (dampedCosine V ω γ) V T) -
      onePeriodEta (dampedCosine V ω γ) V T) := le_trans harg_ge (le_max_right _ _)
  have hpref : 2 * V / (T * x) ≤ 2 * V / (T * onePeriodEta (dampedCosine V ω γ) V T) := by gcongr
  have hsq : (2 * Real.pi * (1 - ρ)) ^ 2 ≤
      (max 0 (ω * T * (1 - (onePeriodDelta (dampedCosine V ω γ) V ω T + 2 * onePeriodEta (dampedCosine V ω γ) V T) -
        betaClip (onePeriodDelta (dampedCosine V ω γ) V ω T)) -
      2 * Real.sqrt (onePeriodEta (dampedCosine V ω γ) V T) -
      onePeriodEta (dampedCosine V ω γ) V T)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hmax_ge 2
  have h2mε : 2 - ε ≤ 2 * (1 - ρ) ^ 2 := by
    have hsqρ : 0 ≤ 2 * ρ ^ 2 := by positivity
    linarith [show 2 * (1 - ρ) ^ 2 = 2 - 4 * ρ + 2 * ρ ^ 2 by ring]
  calc (2 - ε) * V * ω ^ 2 / γ
      ≤ 2 * (1 - ρ) ^ 2 * V * ω ^ 2 / γ := by gcongr
    _ = (2 * V / (T * x)) * (2 * Real.pi * (1 - ρ)) ^ 2 := by
        simp only [x, T]; field_simp [hω0, hγ0, ne_of_gt Real.pi_pos]
    _ ≤ (2 * V / (T * onePeriodEta (dampedCosine V ω γ) V T)) *
        (max 0 (ω * T * (1 - (onePeriodDelta (dampedCosine V ω γ) V ω T + 2 * onePeriodEta (dampedCosine V ω γ) V T) -
          betaClip (onePeriodDelta (dampedCosine V ω γ) V ω T)) -
        2 * Real.sqrt (onePeriodEta (dampedCosine V ω γ) V T) -
        onePeriodEta (dampedCosine V ω γ) V T)) ^ 2 := by gcongr

/-! ### Proposition 3.1: Half-Window Past-Lag Projection Witness -/

theorem prop_3_1_half_window_witness_proof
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
        halfWindowW C V ω lags u1 u2 ≤ halfWindowW C V ω lags u1Star u2Star)) := by
  intro V C U
  set g := centered M f
  set κU := 1 / (ω * U)
  set ηm := halfWindowEtaMinus C V U
  set τm := onePeriodTau ηm
  set Γ := halfWindowGamma C V lags
  set mv : Fin m → ℝ := fun r => halfWindowM C V ω U (lags r)
  set nv : Fin m → ℝ := fun r => halfWindowN C V ω U (lags r)
  have hU : 0 < U := div_pos Real.pi_pos hω
  have hU0 : U ≠ 0 := ne_of_gt hU
  have hω0 : ω ≠ 0 := ne_of_gt hω
  have hV0 : V ≠ 0 := ne_of_gt hV
  have hωU : ω * U = Real.pi := by simp only [U]; field_simp [hω0]
  have hτm_pos : 0 < τm := by unfold τm onePeriodTau; nlinarith [hηm.1, hηm.2]
  have hσ_nn : 0 ≤ entropyProd M := entropyProd_nonneg M
  let XU : ι → ℝ := fun i => (2 / U) * ∫ t in (0 : ℝ)..U, Real.cos (ω * t) * semigroupApply M t g i
  let YU : ι → ℝ := fun i => -(2 / U) * ∫ t in (0 : ℝ)..U, Real.sin (ω * t) * semigroupApply M t g i
  let ZU : ι → ℝ × ℝ := fun i => (XU i, YU i)
  let KU : ι → ℝ := fun i => semigroupApply M U g i + g i
  -- Step 1: Dirichlet energy bound D(Z_U) ≤ V τ_- / U
  have hDZU : dirichletPair M ZU ≤ V * τm / U := by
    have hpt : ∀ i j : ι, (XU j - XU i) ^ 2 + (YU j - YU i) ^ 2 ≤
        (2 / U) * ∫ t in (0 : ℝ)..U, (semigroupApply M t g j - semigroupApply M t g i) ^ 2 := by
      intro i j
      have h := trig_bessel_le hU hω (Or.inl rfl)
        (h := fun t => semigroupApply M t g j - semigroupApply M t g i)
        ((continuous_semigroupApply M g j).sub (continuous_semigroupApply M g i))
      have hXc : (2 / U) * ∫ t in (0 : ℝ)..U, Real.cos (ω * t) *
            (semigroupApply M t g j - semigroupApply M t g i) = XU j - XU i := by
        have hi1 : IntervalIntegrable (fun t => Real.cos (ω * t) * semigroupApply M t g j) volume 0 U :=
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
            (continuous_semigroupApply M g j)).intervalIntegrable 0 U
        have hi2 : IntervalIntegrable (fun t => Real.cos (ω * t) * semigroupApply M t g i) volume 0 U :=
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
            (continuous_semigroupApply M g i)).intervalIntegrable 0 U
        simp only [XU, mul_sub]; rw [intervalIntegral.integral_sub hi1 hi2]; ring
      have hYs : -(2 / U) * ∫ t in (0 : ℝ)..U, Real.sin (ω * t) *
            (semigroupApply M t g j - semigroupApply M t g i) = YU j - YU i := by
        have hi1 : IntervalIntegrable (fun t => Real.sin (ω * t) * semigroupApply M t g j) volume 0 U :=
          ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
            (continuous_semigroupApply M g j)).intervalIntegrable 0 U
        have hi2 : IntervalIntegrable (fun t => Real.sin (ω * t) * semigroupApply M t g i) volume 0 U :=
          ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
            (continuous_semigroupApply M g i)).intervalIntegrable 0 U
        simp only [YU, mul_sub]; rw [intervalIntegral.integral_sub hi1 hi2]; ring
      rwa [hXc, hYs] at h
    have hsum : dirichletPair M ZU ≤ (2 / U) * ∫ t in (0 : ℝ)..U, dirichlet M (semigroupApply M t g) := by
      unfold dirichletPair dirichlet
      rw [← mul_add, ← Finset.sum_add_distrib]
      have h1 : (1 / 4 : ℝ) * ∑ i : ι, ((∑ j : ι, traffic M i j * (XU j - XU i) ^ 2) +
            ∑ j : ι, traffic M i j * (YU j - YU i) ^ 2) ≤
          (1 / 4 : ℝ) * ∑ i : ι, ∑ j : ι, traffic M i j *
            ((2 / U) * ∫ t in (0 : ℝ)..U, (semigroupApply M t g j - semigroupApply M t g i) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have hmul := mul_le_mul_of_nonneg_left (hpt i j) (traffic_nonneg M i j)
        linarith
      refine le_trans h1 (le_of_eq ?_)
      have hpull_int : ∫ t in (0 : ℝ)..U,
            (1 / 4 : ℝ) * ∑ i : ι, ∑ j : ι, traffic M i j *
              (semigroupApply M t g j - semigroupApply M t g i) ^ 2 =
          (1 / 4 : ℝ) * ∑ i : ι, ∑ j : ι, traffic M i j *
            ∫ t in (0 : ℝ)..U, (semigroupApply M t g j - semigroupApply M t g i) ^ 2 := by
        rw [intervalIntegral.integral_const_mul]; congr 1
        have hfi : ∀ i ∈ (Finset.univ : Finset ι),
            IntervalIntegrable (fun t => ∑ j : ι, traffic M i j *
              (semigroupApply M t g j - semigroupApply M t g i) ^ 2) volume 0 U := fun i _ =>
          (continuous_finsetSum _ fun j _ => continuous_const.mul
            (((continuous_semigroupApply M g j).sub (continuous_semigroupApply M g i)).pow 2)).intervalIntegrable 0 U
        rw [intervalIntegral.integral_finsetSum hfi]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hfj : ∀ j ∈ (Finset.univ : Finset ι),
            IntervalIntegrable (fun t => traffic M i j *
              (semigroupApply M t g j - semigroupApply M t g i) ^ 2) volume 0 U := fun j _ =>
          (continuous_const.mul
            (((continuous_semigroupApply M g j).sub (continuous_semigroupApply M g i)).pow 2)).intervalIntegrable 0 U
        rw [intervalIntegral.integral_finsetSum hfj]
        refine Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
      rw [hpull_int]
      have hcomm : (2 / U) * ((1 / 4 : ℝ) * ∑ i : ι, ∑ j : ι, traffic M i j *
            ∫ t in (0 : ℝ)..U, (semigroupApply M t g j - semigroupApply M t g i) ^ 2) =
          (1 / 4 : ℝ) * ∑ i : ι, ∑ j : ι, traffic M i j *
            ((2 / U) * ∫ t in (0 : ℝ)..U, (semigroupApply M t g j - semigroupApply M t g i) ^ 2) := by
        rw [show (2 / U) * ((1 / 4 : ℝ) * ∑ i : ι, ∑ j : ι, traffic M i j *
              ∫ t in (0 : ℝ)..U, (semigroupApply M t g j - semigroupApply M t g i) ^ 2) =
            (1 / 4 : ℝ) * ((2 / U) * ∑ i : ι, ∑ j : ι, traffic M i j *
              ∫ t in (0 : ℝ)..U, (semigroupApply M t g j - semigroupApply M t g i) ^ 2) by ring]
        congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      exact hcomm.symm
    have hftc := normSqPi_sub_semigroupApply_eq_two_integral_dirichlet M g U
    have hVeq : normSqPi M g = V := rfl
    rw [hVeq] at hftc
    have hCU : C U = V * (ηm - 1) := by unfold ηm halfWindowEtaMinus; field_simp [hV0]; ring
    have hcs := w_innerPi_cauchy_schwarz M g (semigroupApply M U g)
    have hCeq : innerPi M g (semigroupApply M U g) = C U := rfl
    rw [hCeq, hCU, hVeq] at hcs
    have hPU_ge : V * (1 - ηm) ^ 2 ≤ normSqPi M (semigroupApply M U g) := by nlinarith
    have hdiff_le : V - normSqPi M (semigroupApply M U g) ≤ V * τm := by
      unfold τm onePeriodTau; nlinarith
    have hrew : (2 / U) * ∫ t in (0 : ℝ)..U, dirichlet M (semigroupApply M t g) =
        (V - normSqPi M (semigroupApply M U g)) / U := by
      rw [show (2 / U) * ∫ t in (0 : ℝ)..U, dirichlet M (semigroupApply M t g) =
        (2 * ∫ t in (0 : ℝ)..U, dirichlet M (semigroupApply M t g)) / U by ring, ← hftc]
    have hle2 : (V - normSqPi M (semigroupApply M U g)) / U ≤ V * τm / U := by gcongr
    linarith
  -- Step 2: Half-window IBP
  have hIBP_U : (∀ i, gen M XU i = -ω * YU i - (2 / U) * KU i) ∧ (∀ i, gen M YU i = ω * XU i) := by
    have hgen_int : ∀ (φ : ℝ → ℝ), Continuous φ → ∀ i : ι,
        gen M (fun j => ∫ t in (0 : ℝ)..U, φ t * semigroupApply M t g j) i =
        ∫ t in (0 : ℝ)..U, φ t * gen M (semigroupApply M t g) i := by
      intro φ hφ i
      unfold gen
      have h1 : ∑ j : ι, M.k i j *
            ((∫ t in (0 : ℝ)..U, φ t * semigroupApply M t g j) -
             (∫ t in (0 : ℝ)..U, φ t * semigroupApply M t g i)) =
          ∑ j : ι, ∫ t in (0 : ℝ)..U, M.k i j * (φ t * (semigroupApply M t g j - semigroupApply M t g i)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hi1 : IntervalIntegrable (fun t => φ t * semigroupApply M t g j) volume 0 U :=
          (hφ.mul (continuous_semigroupApply M g j)).intervalIntegrable 0 U
        have hi2 : IntervalIntegrable (fun t => φ t * semigroupApply M t g i) volume 0 U :=
          (hφ.mul (continuous_semigroupApply M g i)).intervalIntegrable 0 U
        rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_const_mul]
        congr 1; ext t; ring
      have hfj : ∀ j ∈ (Finset.univ : Finset ι),
          IntervalIntegrable (fun t => M.k i j * (φ t * (semigroupApply M t g j - semigroupApply M t g i)))
            volume 0 U := fun j _ =>
        (continuous_const.mul (hφ.mul ((continuous_semigroupApply M g j).sub
          (continuous_semigroupApply M g i)))).intervalIntegrable 0 U
      rw [h1, ← intervalIntegral.integral_finsetSum hfj]
      congr 1; ext t; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    constructor
    · intro i
      have hX_pull : gen M XU i = (2 / U) * gen M (fun j => ∫ t in (0 : ℝ)..U, Real.cos (ω * t) * semigroupApply M t g j) i := by
        unfold gen XU; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hX_pull, hgen_int (fun t => Real.cos (ω * t)) (Real.continuous_cos.comp (continuous_const.mul continuous_id)) i]
      have hgen_cont : Continuous (fun t => gen M (semigroupApply M t g) i) := by
        unfold gen; exact continuous_finsetSum _ fun j _ =>
          continuous_const.mul ((continuous_semigroupApply M g j).sub (continuous_semigroupApply M g i))
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := fun t => Real.cos (ω * t)) (v := fun t => semigroupApply M t g i)
        (u' := fun t => -ω * Real.sin (ω * t)) (v' := fun t => gen M (semigroupApply M t g) i)
        (a := 0) (b := U)
        (fun t _ => by
          have h2 := (Real.hasDerivAt_cos (ω * t)).comp t (w_hasDerivAt_const_mul_id ω t)
          have hv : -Real.sin (ω * t) * ω = -ω * Real.sin (ω * t) := by ring
          rwa [hv] at h2)
        (fun t _ => hasDerivAt_semigroupApply M g i t)
        ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 U)
        (hgen_cont.intervalIntegrable 0 U)
      rw [hibp, hωU, Real.cos_pi, mul_zero, Real.cos_zero, semigroupApply_zero]
      have hpull : ∫ t in (0 : ℝ)..U, -ω * Real.sin (ω * t) * semigroupApply M t g i =
          (-ω) * ∫ t in (0 : ℝ)..U, Real.sin (ω * t) * semigroupApply M t g i := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
      rw [hpull]; simp only [YU, KU]; ring
    · intro i
      have hY_pull : gen M YU i = -(2 / U) * gen M (fun j => ∫ t in (0 : ℝ)..U, Real.sin (ω * t) * semigroupApply M t g j) i := by
        unfold gen YU; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hY_pull, hgen_int (fun t => Real.sin (ω * t)) (Real.continuous_sin.comp (continuous_const.mul continuous_id)) i]
      have hgen_cont : Continuous (fun t => gen M (semigroupApply M t g) i) := by
        unfold gen; exact continuous_finsetSum _ fun j _ =>
          continuous_const.mul ((continuous_semigroupApply M g j).sub (continuous_semigroupApply M g i))
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := fun t => Real.sin (ω * t)) (v := fun t => semigroupApply M t g i)
        (u' := fun t => ω * Real.cos (ω * t)) (v' := fun t => gen M (semigroupApply M t g) i)
        (a := 0) (b := U)
        (fun t _ => by
          have h2 := (Real.hasDerivAt_sin (ω * t)).comp t (w_hasDerivAt_const_mul_id ω t)
          have hv : Real.cos (ω * t) * ω = ω * Real.cos (ω * t) := by ring
          rwa [hv] at h2)
        (fun t _ => hasDerivAt_semigroupApply M g i t)
        ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 U)
        (hgen_cont.intervalIntegrable 0 U)
      rw [hibp, hωU, Real.sin_pi, mul_zero, Real.sin_zero]
      have hpull : ∫ t in (0 : ℝ)..U, ω * Real.cos (ω * t) * semigroupApply M t g i =
          ω * ∫ t in (0 : ℝ)..U, Real.cos (ω * t) * semigroupApply M t g i := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
      rw [hpull]; simp only [XU]; ring
  -- Step 3: Completing-the-square skew inequality via uncentered harmonic Z_U_f
  have hhalf_sq :
      ω * (normSqPi M XU + normSqPi M (fun i => YU i + κU * KU i) - κU ^ 2 * normSqPi M KU) ≤
        (4 / Real.pi) * Real.sqrt (entropyProd M * dirichletPair M ZU) := by
    let XUf : ι → ℝ := fun i => (2 / U) * ∫ t in (0 : ℝ)..U, Real.cos (ω * t) * semigroupApply M t f i
    let YUf : ι → ℝ := fun i => -(2 / U) * ∫ t in (0 : ℝ)..U, Real.sin (ω * t) * semigroupApply M t f i
    let ZUf : ι → ℝ × ℝ := fun i => (XUf i, YUf i)
    let cShift : ℝ × ℝ :=
      ((2 / U) * (∫ t in (0 : ℝ)..U, Real.cos (ω * t) * expPi M f),
       -(2 / U) * (∫ t in (0 : ℝ)..U, Real.sin (ω * t) * expPi M f))
    have hshift_eq : ∀ i, rotJ (ZUf i) = rotJ (ZU i) + rotJ cShift := by
      intro i
      have hsg : ∀ t, semigroupApply M t g i = semigroupApply M t f i - expPi M f := by
        intro t
        have : g = fun j => f j + (-expPi M f) := by ext j; unfold g centered; ring
        rw [this, semigroupApply_linear_add, semigroupApply_const]; ring
      have hXeq : XUf i = XU i + cShift.1 := by
        have hi1 : IntervalIntegrable (fun t => Real.cos (ω * t) * semigroupApply M t f i) volume 0 U :=
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
            (continuous_semigroupApply M f i)).intervalIntegrable 0 U
        have hi2 : IntervalIntegrable (fun t => Real.cos (ω * t) * expPi M f) volume 0 U :=
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
            continuous_const).intervalIntegrable 0 U
        simp only [XUf, XU, cShift]; simp_rw [hsg, mul_sub]
        rw [intervalIntegral.integral_sub hi1 hi2]; ring
      have hYeq : YUf i = YU i + cShift.2 := by
        have hi1 : IntervalIntegrable (fun t => Real.sin (ω * t) * semigroupApply M t f i) volume 0 U :=
          ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
            (continuous_semigroupApply M f i)).intervalIntegrable 0 U
        have hi2 : IntervalIntegrable (fun t => Real.sin (ω * t) * expPi M f) volume 0 U :=
          ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
            continuous_const).intervalIntegrable 0 U
        simp only [YUf, YU, cShift]; simp_rw [hsg, mul_sub]
        rw [intervalIntegral.integral_sub hi1 hi2]; ring
      ext
      · simp [rotJ, ZUf, ZU, hXeq, hYeq]; ring
      · simp [rotJ, ZUf, ZU, hXeq, hYeq]
    have hZUf_sup : ∀ i, normSq2 (rotJ (ZUf i)) ≤ (4 / Real.pi) ^ 2 := by
      intro i
      have hrot : normSq2 (rotJ (ZUf i)) = normSq2 (ZUf i) := by unfold normSq2 rotJ; ring
      rw [hrot]
      set r := Real.sqrt (normSq2 (ZUf i))
      rcases eq_or_lt_of_le (Real.sqrt_nonneg (normSq2 (ZUf i))) with hr0 | hrpos
      · have h0 : normSq2 (ZUf i) = 0 := by
          have := Real.sq_sqrt (by unfold normSq2; positivity : 0 ≤ normSq2 (ZUf i))
          rw [← hr0] at this; linarith
        rw [h0]; positivity
      · have hunit : (XUf i / r) ^ 2 + (YUf i / r) ^ 2 = 1 := by
          rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (by unfold normSq2; positivity)]
          have hns_pos : 0 < normSq2 (ZUf i) := by
            have := Real.sq_sqrt (by unfold normSq2; positivity : 0 ≤ normSq2 (ZUf i))
            nlinarith
          exact div_self (ne_of_gt hns_pos)
        let zC : ℂ := ((XUf i / r : ℝ) : ℂ) + ((YUf i / r : ℝ) : ℂ) * Complex.I
        have hz_norm : ‖zC‖ = 1 := by
          rw [Complex.norm_def, Complex.normSq_apply]
          simp only [zC, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero,
            Complex.add_im, Complex.mul_im, mul_one, zero_add]
          rw [← sq, ← sq, hunit, Real.sqrt_one]
        let φ : ℝ := Complex.arg zC
        have hcos_φ : Real.cos φ = XUf i / r := by
          have h := Complex.cos_arg (x := zC)
            (by intro hz; rw [hz, norm_zero] at hz_norm; norm_num at hz_norm)
          simp only [zC, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
            hz_norm, div_one] at h
          exact h
        have hsin_φ : Real.sin φ = YUf i / r := by
          have h := Complex.sin_arg zC
          simp only [zC, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero, zero_add,
            hz_norm, div_one] at h
          exact h
        have hr_eq : r = (2 / U) * ∫ t in (0 : ℝ)..U, Real.cos (ω * t + φ) * semigroupApply M t f i := by
          have hcomb : (XUf i / r) * XUf i + (YUf i / r) * YUf i =
              (2 / U) * ∫ t in (0 : ℝ)..U, Real.cos (ω * t + φ) * semigroupApply M t f i := by
            simp only [XUf, YUf]; rw [← hcos_φ, ← hsin_φ]
            have h1 : Real.cos φ * ((2 / U) * ∫ t in (0 : ℝ)..U, Real.cos (ω * t) * semigroupApply M t f i) +
                Real.sin φ * (-(2 / U) * ∫ t in (0 : ℝ)..U, Real.sin (ω * t) * semigroupApply M t f i) =
                (2 / U) * ((∫ t in (0 : ℝ)..U, Real.cos φ * (Real.cos (ω * t) * semigroupApply M t f i)) -
                  (∫ t in (0 : ℝ)..U, Real.sin φ * (Real.sin (ω * t) * semigroupApply M t f i))) := by
              rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
            have hi1 : IntervalIntegrable (fun t => Real.cos φ * (Real.cos (ω * t) * semigroupApply M t f i)) volume 0 U :=
              (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
                (continuous_semigroupApply M f i))).intervalIntegrable 0 U
            have hi2 : IntervalIntegrable (fun t => Real.sin φ * (Real.sin (ω * t) * semigroupApply M t f i)) volume 0 U :=
              (continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
                (continuous_semigroupApply M f i))).intervalIntegrable 0 U
            rw [h1, ← intervalIntegral.integral_sub hi1 hi2]
            congr 1; refine intervalIntegral.integral_congr fun t _ => ?_
            rw [Real.cos_add]; ring
          have hL : (XUf i / r) * XUf i + (YUf i / r) * YUf i = r := by
            have h1 : (XUf i / r) * XUf i + (YUf i / r) * YUf i = normSq2 (ZUf i) / r := by unfold normSq2; ring
            have hsq : normSq2 (ZUf i) = r ^ 2 := (Real.sq_sqrt (by unfold normSq2; positivity)).symm
            rw [h1, hsq]; field_simp [ne_of_gt hrpos]
          linarith
        have hr_le : r ≤ 4 / Real.pi := by
          rw [hr_eq]
          have hle : ∫ t in (0 : ℝ)..U, Real.cos (ω * t + φ) * semigroupApply M t f i ≤
              ∫ t in (0 : ℝ)..U, |Real.cos (ω * t + φ)| := by
            refine intervalIntegral.integral_mono_on hU.le
              (((Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)).mul
                (continuous_semigroupApply M f i)).intervalIntegrable 0 U)
              ((continuous_abs.comp (Real.continuous_cos.comp
                ((continuous_const.mul continuous_id).add continuous_const))).intervalIntegrable 0 U)
              fun t ht => ?_
            calc Real.cos (ω * t + φ) * semigroupApply M t f i
                ≤ |Real.cos (ω * t + φ) * semigroupApply M t f i| := le_abs_self _
              _ = |Real.cos (ω * t + φ)| * |semigroupApply M t f i| := abs_mul _ _
              _ ≤ |Real.cos (ω * t + φ)| * 1 := by gcongr; exact semigroupApply_bound M ht.1 hf i
              _ = |Real.cos (ω * t + φ)| := mul_one _
          calc (2 / U) * ∫ t in (0 : ℝ)..U, Real.cos (ω * t + φ) * semigroupApply M t f i
              ≤ (2 / U) * ∫ t in (0 : ℝ)..U, |Real.cos (ω * t + φ)| := by gcongr
            _ = (2 / U) * (2 / ω) := by rw [interval_abs_cos_half_period hω φ]
            _ = 4 / Real.pi := by simp only [U]; field_simp [hω0, ne_of_gt Real.pi_pos]; ring
        have hsq := Real.sq_sqrt (by unfold normSq2; positivity : 0 ≤ normSq2 (ZUf i))
        nlinarith
    have hLHS_eq : ω * (normSqPi M XU + normSqPi M (fun i => YU i + κU * KU i) - κU ^ 2 * normSqPi M KU) =
        ∑ i : ι, M.pi i * dot2 (rotJ (ZUf i)) (genSkew M XU i, genSkew M YU i) := by
      have h1 : ∑ i : ι, M.pi i * dot2 (rotJ (ZUf i)) (genSkew M XU i, genSkew M YU i) =
          ∑ i : ι, M.pi i * dot2 (rotJ (ZU i)) (gen M XU i, gen M YU i) := by
        have hskew_eq : ∑ i : ι, M.pi i * dot2 (rotJ (ZUf i)) (genSkew M XU i, genSkew M YU i) =
            ∑ i : ι, M.pi i * dot2 (rotJ (ZU i)) (genSkew M XU i, genSkew M YU i) := by
          have hadd : (∑ i : ι, M.pi i * dot2 (rotJ (ZUf i)) (genSkew M XU i, genSkew M YU i)) =
              (∑ i : ι, M.pi i * dot2 (rotJ (ZU i)) (genSkew M XU i, genSkew M YU i)) +
              (∑ i : ι, M.pi i * dot2 (rotJ cShift) (genSkew M XU i, genSkew M YU i)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hshift_eq i]; unfold dot2; simp; ring
          rw [hadd, w_pair_skew_const_zero M (rotJ cShift) ZU, add_zero]
        have hgen_split : ∑ i : ι, M.pi i * dot2 (rotJ (ZU i)) (gen M XU i, gen M YU i) =
            (∑ i : ι, M.pi i * dot2 (rotJ (ZU i)) (genSym M XU i, genSym M YU i)) +
            (∑ i : ι, M.pi i * dot2 (rotJ (ZU i)) (genSkew M XU i, genSkew M YU i)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold dot2; rw [gen_eq_sym_add_skew M XU i, gen_eq_sym_add_skew M YU i]; ring
        rw [hskew_eq, hgen_split, w_pair_sym_rotJ_zero M ZU, zero_add]
      rw [h1]
      unfold normSqPi innerPi dot2 rotJ ZU
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hIBP_U.1 i, hIBP_U.2 i]
      have h2κ : 2 * (ω * κU) = 2 / U := by simp only [κU]; field_simp [hω0, hU0]
      calc ω * (M.pi i * XU i * XU i + M.pi i * (YU i + κU * KU i) * (YU i + κU * KU i) -
            κU ^ 2 * (M.pi i * KU i * KU i))
          = M.pi i * (ω * XU i ^ 2 + ω * YU i ^ 2 + 2 * (ω * κU) * YU i * KU i) := by ring
        _ = M.pi i * (ω * XU i ^ 2 + ω * YU i ^ 2 + (2 / U) * YU i * KU i) := by rw [h2κ]
        _ = M.pi i * (-YU i * (-ω * YU i - 2 / U * KU i) + XU i * (ω * XU i)) := by ring
    rw [hLHS_eq]
    exact le_trans (le_abs_self _) (w_pair_skew_bound M (fun i => rotJ (ZUf i)) ZU (by positivity) hZUf_sup)
  -- Step 4: Bound ‖K_U‖² ≤ 2 V η_-
  have hKU_le : normSqPi M KU ≤ 2 * V * ηm := by
    have hexp : normSqPi M KU = normSqPi M (semigroupApply M U g) + V + 2 * C U := by
      unfold KU V variance C autocov normSqPi innerPi
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hCU : C U = V * (ηm - 1) := by unfold ηm halfWindowEtaMinus; field_simp [hV0]; ring
    have hPU_le : normSqPi M (semigroupApply M U g) ≤ V := normSqPi_semigroupApply_le M g hU.le
    rw [hexp, hCU]
    linarith
  -- Step 5: Past-lag finite Markov path projection on sorted times `{U - lags r} ∪ {U}`
  let rawTimes : Fin (m + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) (fun r : Fin m => U - lags r) U
  let perm : Equiv.Perm (Fin (m + 1)) := Tuple.sort rawTimes
  let ts : Fin (m + 1) → ℝ := rawTimes ∘ perm
  have hts_mono : Monotone ts := Tuple.monotone_sort rawTimes
  have hts_le_U : ∀ j : Fin (m + 1), ts j ≤ U := by
    intro j
    simp only [ts, Function.comp_apply]
    refine Fin.lastCases ?_ ?_ (perm j)
    · simp [rawTimes]
    · intro r; simp only [rawTimes, Fin.snoc_castSucc]; linarith [(hlags r).1]
  have hts_last : ts (Fin.last m) = U := by
    refine le_antisymm (hts_le_U (Fin.last m)) ?_
    have hidx : ts (perm.symm (Fin.last m)) = U := by simp [ts, rawTimes]
    rw [← hidx]
    exact hts_mono (Fin.le_last _)
  let lagIdx : Fin m → Fin (m + 1) := fun r => perm.symm r.castSucc
  have hts_lag : ∀ r : Fin m, ts (lagIdx r) = U - lags r := fun r => by simp [ts, lagIdx, rawTimes]
  let Ω := Fin (m + 1) → ι
  let p : Ω → ℝ := pathProb M ts
  have hp_nn : ∀ x, 0 ≤ p x := pathProb_nonneg M hts_mono
  let toEuc : (Ω → ℝ) → EuclideanSpace ℝ Ω := fun F =>
    (WithLp.equiv 2 (Ω → ℝ)).symm (fun x => Real.sqrt (p x) * F x)
  have hinner_euc : ∀ F G : Ω → ℝ, inner ℝ (toEuc F) (toEuc G) = ∑ x : Ω, p x * F x * G x := by
    intro F G
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, toEuc]
    refine Finset.sum_congr rfl fun x _ => ?_
    change Real.sqrt (p x) * G x * (Real.sqrt (p x) * F x) = p x * F x * G x
    have hsq := Real.mul_self_sqrt (hp_nn x)
    calc Real.sqrt (p x) * G x * (Real.sqrt (p x) * F x)
        = (Real.sqrt (p x) * Real.sqrt (p x)) * F x * G x := by ring
      _ = p x * F x * G x := by rw [hsq]
  let Gvec : Fin m → Ω → ℝ := fun r x => g (x (lagIdx r))
  let F1 : Ω → ℝ := fun x => XU (x (Fin.last m))
  let F2 : Ω → ℝ := fun x => YU (x (Fin.last m)) + κU * KU (x (Fin.last m))
  have hG_inner : ∀ r s : Fin m, inner ℝ (toEuc (Gvec r)) (toEuc (Gvec s)) = V * Γ r s := by
    intro r s
    rw [hinner_euc]
    have hpair := pathProb_expect_pair_abs M hts_mono (lagIdx r) (lagIdx s) g
    have hdiff : |ts (lagIdx s) - ts (lagIdx r)| = |lags r - lags s| := by
      rw [hts_lag s, hts_lag r]; congr 1; ring
    rw [hdiff] at hpair
    change ∑ x : Ω, p x * g (x (lagIdx r)) * g (x (lagIdx s)) = V * Γ r s
    rw [hpair]; unfold Γ halfWindowGamma C autocov; field_simp [hV0]; ring
  have hG_F_last : ∀ (r : Fin m) (h : ι → ℝ),
      inner ℝ (toEuc (Gvec r)) (toEuc (fun x => h (x (Fin.last m)))) =
        innerPi M g (semigroupApply M (lags r) h) := by
    intro r h
    rw [hinner_euc]
    have hpair := pathProb_expect_pair M ts (Fin.le_last (lagIdx r)) g h
    have hdiff : ts (Fin.last m) - ts (lagIdx r) = lags r := by rw [hts_last, hts_lag r]; ring
    rw [hdiff] at hpair
    exact hpair
  have hinner_int_comm : ∀ (r : Fin m) (φ : ℝ → ℝ), Continuous φ →
      innerPi M g (semigroupApply M (lags r) (fun i => ∫ t in (0 : ℝ)..U, φ t * semigroupApply M t g i)) =
        ∫ t in (0 : ℝ)..U, φ t * C (t + lags r) := by
    intro r φ hφ
    unfold innerPi semigroupApply
    have h1 : ∀ i : ι, M.pi i * g i *
          ∑ j : ι, semigroup M (lags r) i j * (∫ t in (0 : ℝ)..U, φ t * semigroupApply M t g j) =
        ∫ t in (0 : ℝ)..U, ∑ j : ι, M.pi i * g i * semigroup M (lags r) i j *
          (φ t * semigroupApply M t g j) := by
      intro i
      have hfj : ∀ j ∈ (Finset.univ : Finset ι),
          IntervalIntegrable (fun t => M.pi i * g i * semigroup M (lags r) i j *
            (φ t * semigroupApply M t g j)) volume 0 U := fun j _ =>
        (continuous_const.mul (hφ.mul (continuous_semigroupApply M g j))).intervalIntegrable 0 U
      rw [intervalIntegral.integral_finsetSum hfj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul]; ring
    change ∑ i : ι, M.pi i * g i * ∑ j : ι, semigroup M (lags r) i j * (∫ t in (0 : ℝ)..U, φ t * semigroupApply M t g j) = _
    simp_rw [h1]
    have hfi : ∀ i ∈ (Finset.univ : Finset ι),
        IntervalIntegrable (fun t => ∑ j : ι, M.pi i * g i * semigroup M (lags r) i j *
          (φ t * semigroupApply M t g j)) volume 0 U := fun i _ =>
      (continuous_finsetSum _ fun j _ => continuous_const.mul
        (hφ.mul (continuous_semigroupApply M g j))).intervalIntegrable 0 U
    rw [← intervalIntegral.integral_finsetSum hfi]
    congr 1; ext t
    have h2 : ∑ i : ι, ∑ j : ι, M.pi i * g i * semigroup M (lags r) i j *
          (φ t * semigroupApply M t g j) =
        φ t * innerPi M g (semigroupApply M (lags r) (semigroupApply M t g)) := by
      unfold innerPi semigroupApply
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ∑ j : ι, M.pi i * g i * semigroup M (lags r) i j * (φ t * semigroupApply M t g j) =
        φ t * (M.pi i * g i * ∑ j : ι, semigroup M (lags r) i j * semigroupApply M t g j)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h2, ← semigroupApply_add, add_comm (lags r) t]
    rfl
  have hG_F1 : ∀ r : Fin m, inner ℝ (toEuc (Gvec r)) (toEuc F1) = V * mv r := by
    intro r
    rw [hG_F_last r XU]
    have hpull : innerPi M g (semigroupApply M (lags r) XU) =
        (2 / U) * innerPi M g (semigroupApply M (lags r) (fun i => ∫ t in (0 : ℝ)..U, Real.cos (ω * t) * semigroupApply M t g i)) := by
      have hXU : XU = fun i => (2 / U) * ∫ t in (0 : ℝ)..U, Real.cos (ω * t) * semigroupApply M t g i := rfl
      rw [hXU, semigroupApply_linear_smul]
      unfold innerPi; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hpull, hinner_int_comm r (fun t => Real.cos (ω * t)) (Real.continuous_cos.comp (continuous_const.mul continuous_id))]
    unfold mv halfWindowM; field_simp [hV0, hU0]
  have hG_F2 : ∀ r : Fin m, inner ℝ (toEuc (Gvec r)) (toEuc F2) = V * nv r := by
    intro r
    rw [hG_F_last r (fun i => YU i + κU * KU i), semigroupApply_linear_add]
    have hadd : innerPi M g (fun i => semigroupApply M (lags r) YU i + semigroupApply M (lags r) (fun j => κU * KU j) i) =
        innerPi M g (semigroupApply M (lags r) YU) + κU * innerPi M g (semigroupApply M (lags r) KU) := by
      rw [semigroupApply_linear_smul M (lags r) κU KU]
      unfold innerPi; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hadd]
    have hY : innerPi M g (semigroupApply M (lags r) YU) =
        -(2 / U) * ∫ t in (0 : ℝ)..U, Real.sin (ω * t) * C (t + lags r) := by
      have hYU : YU = fun i => -(2 / U) * ∫ t in (0 : ℝ)..U, Real.sin (ω * t) * semigroupApply M t g i := rfl
      rw [hYU, semigroupApply_linear_smul]
      have hp : innerPi M g (fun i => -(2 / U) * semigroupApply M (lags r)
            (fun j => ∫ t in (0 : ℝ)..U, Real.sin (ω * t) * semigroupApply M t g j) i) =
          -(2 / U) * innerPi M g (semigroupApply M (lags r)
            (fun j => ∫ t in (0 : ℝ)..U, Real.sin (ω * t) * semigroupApply M t g j)) := by
        unfold innerPi; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hp, hinner_int_comm r (fun t => Real.sin (ω * t)) (Real.continuous_sin.comp (continuous_const.mul continuous_id))]
    have hK : innerPi M g (semigroupApply M (lags r) KU) = C (U + lags r) + C (lags r) := by
      have hKU : KU = fun i => semigroupApply M U g i + g i := rfl
      rw [hKU, semigroupApply_linear_add, ← semigroupApply_add, add_comm (lags r) U]
      unfold C autocov innerPi
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by dsimp only; ring
    rw [hY, hK]; unfold nv halfWindowN κU; field_simp [hV0, hU0, hω0]
  have hF1_norm : inner ℝ (toEuc F1) (toEuc F1) = normSqPi M XU := by
    rw [hinner_euc]
    have h := pathProb_expect_single M ts (Fin.last m) (fun i => XU i ^ 2)
    have hsq : ∑ x : Ω, p x * F1 x * F1 x = ∑ x : Ω, p x * (fun i => XU i ^ 2) (x (Fin.last m)) :=
      Finset.sum_congr rfl fun _ _ => by simp only [F1]; ring
    rw [hsq, h]; unfold expPi normSqPi innerPi; refine Finset.sum_congr rfl fun i _ => by ring
  have hF2_norm : inner ℝ (toEuc F2) (toEuc F2) = normSqPi M (fun i => YU i + κU * KU i) := by
    rw [hinner_euc]
    have h := pathProb_expect_single M ts (Fin.last m) (fun i => (YU i + κU * KU i) ^ 2)
    have hsq : ∑ x : Ω, p x * F2 x * F2 x =
        ∑ x : Ω, p x * (fun i => (YU i + κU * KU i) ^ 2) (x (Fin.last m)) :=
      Finset.sum_congr rfl fun _ _ => by simp only [F2]; ring
    rw [hsq, h]; unfold expPi normSqPi innerPi; refine Finset.sum_congr rfl fun i _ => by ring
  -- Step 6: Affine variational lower bound for all u1, u2
  have hvar : ∀ u1 u2 : Fin m → ℝ,
      V * halfWindowW C V ω lags u1 u2 ≤
        normSqPi M XU + normSqPi M (fun i => YU i + κU * KU i) - κU ^ 2 * normSqPi M KU := by
    intro u1 u2
    have h1 : 0 ≤ ‖toEuc F1 - ∑ r : Fin m, u1 r • toEuc (Gvec r)‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ‖toEuc F2 - ∑ r : Fin m, u2 r • toEuc (Gvec r)‖ ^ 2 := sq_nonneg _
    have hexp1 : ‖toEuc F1 - ∑ r : Fin m, u1 r • toEuc (Gvec r)‖ ^ 2 =
        normSqPi M XU - 2 * V * (∑ r : Fin m, u1 r * mv r) +
        V * (∑ r : Fin m, ∑ s : Fin m, u1 r * Γ r s * u1 s) := by
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (toEuc F1),
        ← real_inner_self_eq_norm_sq (∑ r : Fin m, u1 r • toEuc (Gvec r)),
        hF1_norm, inner_sum, sum_inner]
      simp_rw [inner_sum, inner_smul_right, inner_smul_left, RCLike.conj_to_real]
      have hc : ∑ r : Fin m, u1 r * inner ℝ (toEuc F1) (toEuc (Gvec r)) = V * ∑ r : Fin m, u1 r * mv r := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [real_inner_comm, hG_F1 r]; ring
      have hq : ∑ r : Fin m, ∑ s : Fin m, u1 s * (u1 r * inner ℝ (toEuc (Gvec r)) (toEuc (Gvec s))) =
          V * ∑ r : Fin m, ∑ s : Fin m, u1 r * Γ r s * u1 s := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
        rw [hG_inner r s]; ring
      rw [hc, hq]; ring
    have hexp2 : ‖toEuc F2 - ∑ r : Fin m, u2 r • toEuc (Gvec r)‖ ^ 2 =
        normSqPi M (fun i => YU i + κU * KU i) - 2 * V * (∑ r : Fin m, u2 r * nv r) +
        V * (∑ r : Fin m, ∑ s : Fin m, u2 r * Γ r s * u2 s) := by
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (toEuc F2),
        ← real_inner_self_eq_norm_sq (∑ r : Fin m, u2 r • toEuc (Gvec r)),
        hF2_norm, inner_sum, sum_inner]
      simp_rw [inner_sum, inner_smul_right, inner_smul_left, RCLike.conj_to_real]
      have hc : ∑ r : Fin m, u2 r * inner ℝ (toEuc F2) (toEuc (Gvec r)) = V * ∑ r : Fin m, u2 r * nv r := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [real_inner_comm, hG_F2 r]; ring
      have hq : ∑ r : Fin m, ∑ s : Fin m, u2 s * (u2 r * inner ℝ (toEuc (Gvec r)) (toEuc (Gvec s))) =
          V * ∑ r : Fin m, ∑ s : Fin m, u2 r * Γ r s * u2 s := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
        rw [hG_inner r s]; ring
      rw [hc, hq]; ring
    have hK_term : κU ^ 2 * normSqPi M KU ≤ V * (2 * κU ^ 2 * ηm) := by
      have := mul_le_mul_of_nonneg_left hKU_le (sq_nonneg κU); linarith
    unfold halfWindowW; dsimp only; linarith
  have hwitness : ∀ u1 u2 : Fin m → ℝ, halfWindowWitnessRHS C V ω lags u1 u2 ≤ entropyProd M := by
    intro u1 u2
    unfold halfWindowWitnessRHS
    set W := halfWindowW C V ω lags u1 u2
    rcases le_or_gt W 0 with hW0 | hWpos
    · rw [max_eq_left hW0, zero_pow (by norm_num), mul_zero]; exact hσ_nn
    · rw [max_eq_right hWpos.le]
      have hkey : ω * V * W ≤ (4 / Real.pi) * Real.sqrt (entropyProd M * (V * τm / U)) := by
        have h1 := mul_le_mul_of_nonneg_left (hvar u1 u2) hω.le
        have h2 : (4 / Real.pi) * Real.sqrt (entropyProd M * dirichletPair M ZU) ≤
            (4 / Real.pi) * Real.sqrt (entropyProd M * (V * τm / U)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hDZU hσ_nn))
            (by positivity)
        linarith
      have hsq : (ω * V * W) ^ 2 ≤ (4 / Real.pi) ^ 2 * (entropyProd M * (V * τm / U)) := by
        have h1 := pow_le_pow_left₀ (by positivity) hkey 2
        rw [mul_pow (4 / Real.pi), Real.sq_sqrt (by positivity)] at h1; exact h1
      have hfac : Real.pi ^ 2 / 16 * (ω ^ 2 * V * U / τm) * W ^ 2 =
          (ω * V * W) ^ 2 / ((4 / Real.pi) ^ 2 * (V * τm / U)) := by
        field_simp [hω0, hV0, hU0, ne_of_gt hτm_pos, ne_of_gt Real.pi_pos]; ring
      rw [hfac]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  -- Step 7: Existence of optimal u1Star, u2Star via orthogonal projection in EuclideanSpace ℝ Ω
  let K : Submodule ℝ (EuclideanSpace ℝ Ω) :=
    Submodule.span ℝ (Set.range (fun r : Fin m => toEuc (Gvec r)))
  have : CompleteSpace K := FiniteDimensional.complete ℝ K
  have hproj1_mem : K.starProjection (toEuc F1) ∈ K := (K.orthogonalProjectionOnto (toEuc F1)).2
  have hproj2_mem : K.starProjection (toEuc F2) ∈ K := (K.orthogonalProjectionOnto (toEuc F2)).2
  obtain ⟨u1Star, hu1Star⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hproj1_mem
  obtain ⟨u2Star, hu2Star⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hproj2_mem
  have hnorm1 : ∀ r : Fin m, ∑ s : Fin m, Γ r s * u1Star s = mv r := by
    intro r
    have horth : inner ℝ (toEuc (Gvec r)) (toEuc F1 - K.starProjection (toEuc F1)) = 0 :=
      (Submodule.mem_orthogonal K _).mp (K.sub_starProjection_mem_orthogonal (toEuc F1))
        (toEuc (Gvec r)) (Submodule.subset_span (Set.mem_range_self r))
    rw [← hu1Star, inner_sub_right, inner_sum] at horth
    simp_rw [inner_smul_right, hG_inner, hG_F1] at horth
    have hVfac : V * (mv r - ∑ s : Fin m, Γ r s * u1Star s) = 0 := by
      have : V * mv r - ∑ s : Fin m, u1Star s * (V * Γ r s) =
          V * (mv r - ∑ s : Fin m, Γ r s * u1Star s) := by
        rw [mul_sub, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun s _ => by ring
      linarith
    have h0 := (mul_eq_zero.mp hVfac).resolve_left hV0
    linarith
  have hnorm2 : ∀ r : Fin m, ∑ s : Fin m, Γ r s * u2Star s = nv r := by
    intro r
    have horth : inner ℝ (toEuc (Gvec r)) (toEuc F2 - K.starProjection (toEuc F2)) = 0 :=
      (Submodule.mem_orthogonal K _).mp (K.sub_starProjection_mem_orthogonal (toEuc F2))
        (toEuc (Gvec r)) (Submodule.subset_span (Set.mem_range_self r))
    rw [← hu2Star, inner_sub_right, inner_sum] at horth
    simp_rw [inner_smul_right, hG_inner, hG_F2] at horth
    have hVfac : V * (nv r - ∑ s : Fin m, Γ r s * u2Star s) = 0 := by
      have : V * nv r - ∑ s : Fin m, u2Star s * (V * Γ r s) =
          V * (nv r - ∑ s : Fin m, Γ r s * u2Star s) := by
        rw [mul_sub, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun s _ => by ring
      linarith
    have h0 := (mul_eq_zero.mp hVfac).resolve_left hV0
    linarith
  have hΓ_symm : ∀ r s : Fin m, Γ r s = Γ s r := fun r s => by
    unfold Γ halfWindowGamma; rw [abs_sub_comm]
  have hΓ_psd : ∀ d : Fin m → ℝ, 0 ≤ ∑ r : Fin m, ∑ s : Fin m, d r * Γ r s * d s := by
    intro d
    have hnn : 0 ≤ ‖∑ r : Fin m, d r • toEuc (Gvec r)‖ ^ 2 := sq_nonneg _
    rw [← real_inner_self_eq_norm_sq, sum_inner] at hnn
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hG_inner] at hnn
    have hfac : ∑ r : Fin m, ∑ s : Fin m, d r * (d s * (V * Γ r s)) =
        V * ∑ r : Fin m, ∑ s : Fin m, d r * Γ r s * d s := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
    rw [hfac] at hnn
    exact nonneg_of_mul_nonneg_right hnn hV
  have hmax : ∀ u1 u2 : Fin m → ℝ,
      halfWindowW C V ω lags u1 u2 ≤ halfWindowW C V ω lags u1Star u2Star := by
    intro u1 u2
    have hquad : ∀ (v : Fin m → ℝ) (u uStar : Fin m → ℝ),
        (∀ r, ∑ s, Γ r s * uStar s = v r) →
        2 * (∑ r, u r * v r) - (∑ r, ∑ s, u r * Γ r s * u s) ≤
        2 * (∑ r, uStar r * v r) - (∑ r, ∑ s, uStar r * Γ r s * uStar s) := by
      intro v u uStar hst
      have hdiff : (2 * (∑ r, uStar r * v r) - (∑ r, ∑ s, uStar r * Γ r s * uStar s)) -
          (2 * (∑ r, u r * v r) - (∑ r, ∑ s, u r * Γ r s * u s)) =
          ∑ r, ∑ s, (u r - uStar r) * Γ r s * (u s - uStar s) := by
        have hv1 : ∑ r, uStar r * v r = ∑ r, ∑ s, uStar r * Γ r s * uStar s := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← hst r, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
        have hv2 : ∑ r, u r * v r = ∑ r, ∑ s, u r * Γ r s * uStar s := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← hst r, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
        have hsym : ∑ r, ∑ s, uStar r * Γ r s * u s = ∑ r, ∑ s, u r * Γ r s * uStar s := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
            rw [hΓ_symm s r]; ring
        rw [hv1, hv2]
        have hexp : ∑ r, ∑ s, (u r - uStar r) * Γ r s * (u s - uStar s) =
            (∑ r, ∑ s, u r * Γ r s * u s) - (∑ r, ∑ s, u r * Γ r s * uStar s) -
            (∑ r, ∑ s, uStar r * Γ r s * u s) + (∑ r, ∑ s, uStar r * Γ r s * uStar s) := by
          have h1 : ∀ r s, (u r - uStar r) * Γ r s * (u s - uStar s) =
              ((u r * Γ r s * u s - u r * Γ r s * uStar s) - uStar r * Γ r s * u s) +
              uStar r * Γ r s * uStar s := fun _ _ => by ring
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [hexp, hsym]; ring
      linarith [hΓ_psd (fun r => u r - uStar r)]
    unfold halfWindowW; dsimp only
    linarith [hquad mv u1 u1Star hnorm1, hquad nv u2 u2Star hnorm2]
  exact ⟨hwitness, ⟨u1Star, u2Star, hnorm1, hnorm2, hmax⟩⟩

end ClockBounds
