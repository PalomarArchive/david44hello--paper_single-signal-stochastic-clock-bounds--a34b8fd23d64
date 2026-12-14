/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ClockBounds.Defs.Core
public import ClockBounds.PSD.PolarField
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Theorem 3: General Borel-Space Extension via Poissonization (`§5`)

Proves:
- `nv_borel_markov_process_proof`: explicit `Fin 2` telegraph non-vacuity witness;
- `thm_3_borel_poisson_extension_proof`: pointwise log-sum monotonicity, general
  `BorelMarkovProcess` extension of Theorem 1 via `L_{h,ε}` and the Abel upper
  limit `limsup_{ε ↓ 0}` (plus `L¹` PSD), and finite-window bounded-convergence
  passage for Theorem 2(1)--(3) and Proposition 3.1.
-/

@[expose] public section

namespace ClockBounds

open scoped BigOperators ENNReal
open MeasureTheory Filter

/-! ### Part 1: Non-Vacuity Witness `nv_borel_markov_process` (`Fin 2` Telegraph) -/

theorem nv_borel_markov_process_proof : Nonempty (BorelMarkovProcess (Fin 2)) := by
  let μ : Measure (Fin 2) := ((1 / 2 : ℝ≥0∞)) • Measure.count
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, Measure.smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    simpa using ENNReal.inv_mul_cancel (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
  have hμ_int : ∀ u : Fin 2 → ℝ, ∫ x, u x ∂μ = (u 0 + u 1) / 2 := by
    intro u
    rw [integral_fintype (Integrable.of_finite)]
    simp only [Fin.sum_univ_two, smul_eq_mul, Measure.real, μ, Measure.smul_apply,
      Measure.count_singleton, mul_one, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat]
    ring
  have hcount_int : ∀ φ : Fin 2 × Fin 2 → ℝ,
      ∫ p, φ p ∂Measure.count = ∑ p : Fin 2 × Fin 2, φ p := by
    intro φ
    rw [integral_fintype (Integrable.of_finite)]
    simp [Measure.real]
  let P : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun t u i =>
    ((1 + Real.exp (-t)) / 2) * u i + ((1 - Real.exp (-t)) / 2) * u (1 - i)
  have hP_zero : ∀ u, P 0 u = u := by
    intro u; ext i; simp [P]
  have hP_add : ∀ s ≥ 0, ∀ t ≥ 0, ∀ u : Fin 2 → ℝ, Measurable u → (∃ B, ∀ x, |u x| ≤ B) →
      P (s + t) u = P s (P t u) := by
    intro s _ t _ u _ _
    ext i
    simp only [P]
    have h1 : 1 - (1 - i) = i := by fin_cases i <;> decide
    rw [h1, neg_add, Real.exp_add]
    ring
  have hP_bound : ∀ t ≥ 0, ∀ (u : Fin 2 → ℝ) (B : ℝ), (∀ x, |u x| ≤ B) → ∀ x, |P t u x| ≤ B := by
    intro t ht u B hB x
    simp only [P]
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
    have hexp_le1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hw1 : 0 ≤ (1 + Real.exp (-t)) / 2 := by linarith
    have hw2 : 0 ≤ (1 - Real.exp (-t)) / 2 := by linarith
    calc |((1 + Real.exp (-t)) / 2) * u x + ((1 - Real.exp (-t)) / 2) * u (1 - x)|
        ≤ |((1 + Real.exp (-t)) / 2) * u x| + |((1 - Real.exp (-t)) / 2) * u (1 - x)| :=
          abs_add_le _ _
      _ = ((1 + Real.exp (-t)) / 2) * |u x| + ((1 - Real.exp (-t)) / 2) * |u (1 - x)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hw1, abs_of_nonneg hw2]
      _ ≤ ((1 + Real.exp (-t)) / 2) * B + ((1 - Real.exp (-t)) / 2) * B := by
          nlinarith [hB x, hB (1 - x)]
      _ = B := by ring
  have hP_stat : ∀ t ≥ 0, ∀ u : Fin 2 → ℝ, Measurable u → (∃ B, ∀ x, |u x| ≤ B) →
      ∫ x, P t u x ∂μ = ∫ x, u x ∂μ := by
    intro t _ u _ _
    rw [hμ_int, hμ_int]
    simp only [P]
    have h0 : (1 : Fin 2) - 0 = 1 := by decide
    have h1 : (1 : Fin 2) - 1 = 0 := by decide
    rw [h0, h1]; ring
  let f : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1
  have hC_eq : ∀ t : ℝ,
      ∫ x, (f x - ∫ y, f y ∂μ) * P t (fun y => f y - ∫ z, f z ∂μ) x ∂μ = Real.exp (-t) := by
    intro t
    have hf_mean : ∫ y, f y ∂μ = 0 := by rw [hμ_int]; simp [f]
    simp_rw [hf_mean, sub_zero]
    rw [hμ_int]
    simp only [P, f]
    have h0 : (1 : Fin 2) - 0 = 1 := by decide
    have h1 : (1 : Fin 2) - 1 = 0 := by decide
    rw [h0, h1]
    norm_num; ring
  let hSeq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hh_pos : ∀ n, 0 < hSeq n := fun n => by unfold hSeq; positivity
  have hh_tendsto : Tendsto hSeq atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let flowStep : ∀ n, BorelFlowStep (Fin 2) μ (P (hSeq n)) (hSeq n) 0 := fun n =>
    let h := hSeq n
    let a : Fin 2 × Fin 2 → ℝ := fun p =>
      (1 / 2 : ℝ) * (if p.1 = p.2 then (1 + Real.exp (-h)) / 2 else (1 - Real.exp (-h)) / 2)
    { Λ := Measure.count
      hΛ_fin := inferInstance
      aPos := a
      aNeg := a
      haPos_meas := measurable_of_finite _
      haNeg_meas := measurable_of_finite _
      haPos_nonneg := fun p => by
        simp only [a]
        have hexp_pos : 0 < Real.exp (-h) := Real.exp_pos _
        have hexp_le1 : Real.exp (-h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hh_pos n])
        split_ifs <;> linarith
      haNeg_nonneg := fun p => by
        simp only [a]
        have hexp_pos : 0 < Real.exp (-h) := Real.exp_pos _
        have hexp_le1 : Real.exp (-h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hh_pos n])
        split_ifs <;> linarith
      ha_swap := fun φ _ => by
        rw [hcount_int (fun p => φ (p.2, p.1)), hcount_int φ]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
      ha_neg_eq := fun p => by
        simp only [a]; by_cases hp : p.1 = p.2
        · simp [hp]
        · simp [hp, Ne.symm hp]
      ha_pos_iff := Filter.Eventually.of_forall fun _ => Iff.rfl
      h_int_aPos := Integrable.of_finite
      h_marg_fst := fun φ _ _ => by
        rw [hcount_int, hμ_int, Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two, a]
        norm_num; ring
      h_marg_snd := fun φ _ _ => by
        rw [hcount_int, hμ_int, Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two, a]
        norm_num; ring
      h_action := fun u v _ _ _ _ => by
        rw [hcount_int, hμ_int, Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two, a, P]
        have h0 : (1 : Fin 2) - 0 = 1 := by decide
        have h1 : (1 : Fin 2) - 1 = 0 := by decide
        rw [h0, h1]
        norm_num; ring
      h_kl_int := Integrable.of_finite
      h_kl_bound := by simp }
  refine ⟨{
    μ := μ
    hμ_prob := hμ_prob
    P := P
    hP_meas := fun _ _ _ _ _ => measurable_of_finite _
    hP_bound := hP_bound
    hP_zero := hP_zero
    hP_add := hP_add
    hP_linear_add := fun t _ u v _ _ _ _ => by ext i; simp only [P]; ring
    hP_linear_smul := fun t _ c u _ _ => by ext i; simp only [P]; ring
    hP_const := fun t _ c => by ext i; simp only [P]; ring
    hP_stat := hP_stat
    f := f
    hf_meas := measurable_of_finite _
    hf_bound := fun x => by fin_cases x <;> simp [f]
    hC_cont := by
      have : (fun t => ∫ x, (f x - ∫ y, f y ∂μ) * P t (fun y => f y - ∫ z, f z ∂μ) x ∂μ) =
          fun t => Real.exp (-t) := funext hC_eq
      rw [this]
      exact (Real.continuous_exp.comp continuous_neg).continuousOn
    σ := 0
    hσ_nonneg := le_rfl
    hSeq := hSeq
    hh_pos := hh_pos
    hh_tendsto := hh_tendsto
    flowStep := flowStep
  }⟩

/-! ### Part 2: Pointwise Log-Sum Inequality & Poisson Moments -/

lemma log_sum_mono {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    (a - b) * Real.log ((a + c) / (b + c)) ≤ (a - b) * Real.log (a / b) := by
  rcases le_total b a with h | h
  · apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ (by linarith) hb]
    nlinarith
  · have hlog : Real.log (a / b) ≤ Real.log ((a + c) / (b + c)) := by
      apply Real.log_le_log (div_pos ha hb)
      rw [div_le_div_iff₀ hb (by linarith)]
      nlinarith
    nlinarith

private lemma poisson_weight_sum (lam : ℝ) :
    HasSum (fun k : ℕ => Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ))) 1 := by
  have hexp : HasSum (fun k : ℕ => lam ^ k / (k.factorial : ℝ)) (Real.exp lam) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp lam
  have h1 := hexp.mul_left (Real.exp (-lam))
  have hmul : Real.exp (-lam) * Real.exp lam = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  simpa [hmul] using h1

private lemma poisson_moment_one (lam : ℝ) :
    HasSum (fun k : ℕ => Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ)) * (k : ℝ)) lam := by
  have h1 := (poisson_weight_sum lam).mul_right lam
  rw [one_mul] at h1
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
  refine h1.congr_fun fun k => ?_
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hk]

private lemma poisson_moment_falling_two (lam : ℝ) :
    HasSum (fun k : ℕ => Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ)) * ((k : ℝ) * ((k : ℝ) - 1)))
      (lam ^ 2) := by
  have h1 := (poisson_weight_sum lam).mul_right (lam ^ 2)
  rw [one_mul] at h1
  rw [← hasSum_nat_add_iff' 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
    Nat.cast_one, sub_self, mul_zero, zero_mul, sub_zero]
  refine h1.congr_fun fun k => ?_
  rw [pow_add, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have h1' : ((k : ℝ) + 1) ≠ 0 := by positivity
  have h2' : ((k : ℝ) + 1 + 1) ≠ 0 := by positivity
  field_simp [h1', h2']; ring

private lemma poisson_second_central_moment {h t : ℝ} (hh : 0 < h) :
    HasSum (fun k : ℕ =>
      Real.exp (-t / h) * ((t / h) ^ k / (k.factorial : ℝ)) * ((k : ℝ) * h - t) ^ 2) (h * t) := by
  set lam : ℝ := t / h
  have hneg : -t / h = -lam := by simp [lam, neg_div]
  simp_rw [hneg]
  have h0 := (poisson_weight_sum lam).mul_right (t ^ 2)
  have h1 := (poisson_moment_one lam).mul_right (h ^ 2 - 2 * h * t)
  have h2 := (poisson_moment_falling_two lam).mul_right (h ^ 2)
  have hsum := (h2.add h1).add h0
  have hrhs : lam ^ 2 * h ^ 2 + lam * (h ^ 2 - 2 * h * t) + 1 * t ^ 2 = h * t := by
    simp only [lam]; field_simp [ne_of_gt hh]; ring
  rw [hrhs] at hsum
  refine hsum.congr_fun fun k => by ring

/-- Pointwise convergence of the Poissonized autocovariance `C_{h,ε}(t) → e^{-ε t} C(t)`
as `h ↓ 0`. -/
lemma poissonizedAutocov_tendsto {C : ℝ → ℝ} {V : ℝ} (hV : 0 ≤ V)
    (hC_cont : ContinuousOn C (Set.Ici 0)) (hC_bound : ∀ t ≥ 0, |C t| ≤ V)
    {hSeq : ℕ → ℝ} (hh_pos : ∀ n, 0 < hSeq n) (hh_tendsto : Tendsto hSeq atTop (nhds 0))
    {ε t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => poissonizedAutocov C (hSeq n) ε t) atTop (nhds (Real.exp (-ε * t) * C t)) := by
  unfold poissonizedAutocov
  apply Tendsto.const_mul
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hcont_at : ContinuousWithinAt C (Set.Ici 0) t := hC_cont t ht
  rw [Metric.continuousWithinAt_iff] at hcont_at
  obtain ⟨η, hη_pos, hη_bound⟩ := hcont_at (δ / 2) (by positivity)
  have hM_pos : 0 < (2 * V + 1) * (t + 1) / η ^ 2 := by positivity
  have hlt : 0 < (δ / 2) / ((2 * V + 1) * (t + 1) / η ^ 2) := by positivity
  rw [Metric.tendsto_atTop] at hh_tendsto
  obtain ⟨N, hN⟩ := hh_tendsto _ hlt
  refine ⟨N, fun n hn => ?_⟩
  set h := hSeq n
  have hh : 0 < h := hh_pos n
  have hh_lt : h < (δ / 2) / ((2 * V + 1) * (t + 1) / η ^ 2) := by
    have := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos hh] at this
    exact this
  let w : ℕ → ℝ := fun k => Real.exp (-t / h) * ((t / h) ^ k / (k.factorial : ℝ))
  have hw_nn : ∀ k, 0 ≤ w k := fun k =>
    mul_nonneg (le_of_lt (Real.exp_pos _)) (div_nonneg (pow_nonneg (div_nonneg ht (le_of_lt hh)) _) (Nat.cast_nonneg _))
  have hw_sum : HasSum w 1 := by
    have := poisson_weight_sum (t / h); rwa [← neg_div] at this
  have hCw_summ : Summable (fun k => w k * C ((k : ℝ) * h)) := by
    refine Summable.of_norm_bounded (hw_sum.mul_right V).summable fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn k)]
    exact mul_le_mul_of_nonneg_left (hC_bound _ (mul_nonneg (Nat.cast_nonneg k) (le_of_lt hh))) (hw_nn k)
  have hdiff_eq : (∑' k : ℕ, w k * C ((k : ℝ) * h)) - C t =
      ∑' k : ℕ, w k * (C ((k : ℝ) * h) - C t) := by
    have hconst : HasSum (fun k => w k * C t) (C t) := by simpa using hw_sum.mul_right (C t)
    conv_lhs => rw [← hconst.tsum_eq]
    rw [← hCw_summ.tsum_sub hconst.summable]
    congr 1; ext k; ring
  have hpoint : ∀ k : ℕ, |C ((k : ℝ) * h) - C t| ≤
      δ / 2 + ((2 * V + 1) / η ^ 2) * ((k : ℝ) * h - t) ^ 2 := by
    intro k
    by_cases hk : |(k : ℝ) * h - t| < η
    · have hkh_nn : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) (le_of_lt hh)
      have h1 := hη_bound hkh_nn (by simpa [Real.dist_eq] using hk)
      rw [Real.dist_eq] at h1
      have h2 : 0 ≤ ((2 * V + 1) / η ^ 2) * ((k : ℝ) * h - t) ^ 2 := by positivity
      linarith
    · push Not at hk
      have hkh_nn : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) (le_of_lt hh)
      have htri : |C ((k : ℝ) * h) - C t| ≤ 2 * V := by
        calc |C ((k : ℝ) * h) - C t| ≤ |C ((k : ℝ) * h)| + |C t| := abs_sub _ _
          _ ≤ V + V := add_le_add (hC_bound _ hkh_nn) (hC_bound _ ht)
          _ = 2 * V := by ring
      have hsq : η ^ 2 ≤ ((k : ℝ) * h - t) ^ 2 := by
        nlinarith [sq_abs ((k : ℝ) * h - t)]
      have hdiv : 1 ≤ ((k : ℝ) * h - t) ^ 2 / η ^ 2 := (one_le_div (sq_pos_of_pos hη_pos)).mpr hsq
      have hterm : 2 * V + 1 ≤ ((2 * V + 1) / η ^ 2) * ((k : ℝ) * h - t) ^ 2 := by
        have : ((2 * V + 1) / η ^ 2) * ((k : ℝ) * h - t) ^ 2 =
            (2 * V + 1) * (((k : ℝ) * h - t) ^ 2 / η ^ 2) := by ring
        rw [this]; nlinarith
      linarith
  have hvar := (poisson_second_central_moment (t := t) hh).mul_left ((2 * V + 1) / η ^ 2)
  have hmaj_hasSum : HasSum (fun k : ℕ =>
      w k * (δ / 2 + ((2 * V + 1) / η ^ 2) * ((k : ℝ) * h - t) ^ 2))
      (δ / 2 + ((2 * V + 1) / η ^ 2) * (h * t)) := by
    have h1 := (hw_sum.mul_right (δ / 2)).add hvar
    rw [one_mul] at h1
    refine h1.congr_fun fun k => by ring
  rw [Real.dist_eq, hdiff_eq]
  have habs_le : |∑' k : ℕ, w k * (C ((k : ℝ) * h) - C t)| ≤
      δ / 2 + ((2 * V + 1) / η ^ 2) * (h * t) := by
    have hnorm_summ : Summable (fun k => ‖w k * (C ((k : ℝ) * h) - C t)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn k)]
        exact mul_le_mul_of_nonneg_left (hpoint k) (hw_nn k)) hmaj_hasSum.summable
    have hnorm : ‖∑' k : ℕ, w k * (C ((k : ℝ) * h) - C t)‖ ≤
        ∑' k : ℕ, w k * (δ / 2 + ((2 * V + 1) / η ^ 2) * ((k : ℝ) * h - t) ^ 2) := by
      refine le_trans (norm_tsum_le_tsum_norm hnorm_summ) (Summable.tsum_le_tsum ?_ hnorm_summ hmaj_hasSum.summable)
      intro k
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn k)]
      exact mul_le_mul_of_nonneg_left (hpoint k) (hw_nn k)
    rwa [Real.norm_eq_abs, hmaj_hasSum.tsum_eq] at hnorm
  have herr_lt : ((2 * V + 1) / η ^ 2) * (h * t) < δ / 2 := by
    have h1 : ((2 * V + 1) / η ^ 2) * (h * t) ≤ ((2 * V + 1) * (t + 1) / η ^ 2) * h := by
      have : ((2 * V + 1) * (t + 1) / η ^ 2) * h - ((2 * V + 1) / η ^ 2) * (h * t) =
          ((2 * V + 1) / η ^ 2) * h := by ring
      have hnn : 0 ≤ ((2 * V + 1) / η ^ 2) * h := by positivity
      linarith
    have h2 : ((2 * V + 1) * (t + 1) / η ^ 2) * h < δ / 2 := by
      have := mul_lt_mul_of_pos_left hh_lt hM_pos
      rwa [mul_div_cancel₀ _ (ne_of_gt hM_pos)] at this
    linarith
  linarith

lemma poissonizedAutocov_bound {C : ℝ → ℝ} {V : ℝ} (_hV : 0 ≤ V)
    (hC_bound : ∀ t ≥ 0, |C t| ≤ V) {h ε t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) :
    |poissonizedAutocov C h ε t| ≤ Real.exp (-ε * t) * V := by
  unfold poissonizedAutocov
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos _))
  let w : ℕ → ℝ := fun k => Real.exp (-t / h) * ((t / h) ^ k / (k.factorial : ℝ))
  have hw_nn : ∀ k, 0 ≤ w k := fun k =>
    mul_nonneg (le_of_lt (Real.exp_pos _)) (div_nonneg (pow_nonneg (div_nonneg ht (le_of_lt hh)) _) (Nat.cast_nonneg _))
  have hw_sum : HasSum (fun k => w k * V) V := by
    have := (poisson_weight_sum (t / h)).mul_right V
    rwa [← neg_div, one_mul] at this
  have hnorm_summ : Summable (fun k => ‖w k * C ((k : ℝ) * h)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn k)]
      exact mul_le_mul_of_nonneg_left (hC_bound _ (mul_nonneg (Nat.cast_nonneg k) (le_of_lt hh))) (hw_nn k)) hw_sum.summable
  have hnorm : ‖∑' k : ℕ, w k * C ((k : ℝ) * h)‖ ≤ ∑' k : ℕ, w k * V :=
    le_trans (norm_tsum_le_tsum_norm hnorm_summ) (Summable.tsum_le_tsum (fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn k)]
      exact mul_le_mul_of_nonneg_left (hC_bound _ (mul_nonneg (Nat.cast_nonneg k) (le_of_lt hh))) (hw_nn k))
      hnorm_summ hw_sum.summable)
  rwa [Real.norm_eq_abs, hw_sum.tsum_eq] at hnorm

/-- Exact complex Laplace transform `∫_0^∞ e^{-(a + iω) t} (t^k / k!) dt = 1 / (a + iω)^{k+1}`. -/
private lemma complex_laplace_monomial {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    ∀ k : ℕ,
      IntegrableOn (fun t : ℝ => Complex.exp (-((⟨a, ω⟩ : ℂ) * (t : ℂ))) * ((t : ℂ) ^ k / (k.factorial : ℂ)))
        (Set.Ioi 0) volume ∧
      ∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-((⟨a, ω⟩ : ℂ) * (t : ℂ))) * ((t : ℂ) ^ k / (k.factorial : ℂ)) =
      1 / (⟨a, ω⟩ : ℂ) ^ (k + 1) := by
  let z : ℂ := ⟨a, ω⟩
  have hz_ne : z ≠ 0 := by intro h; have := congr_arg Complex.re h; simp [z] at this; linarith
  have hnorm_exp : ∀ t : ℝ, ‖Complex.exp (-(z * (t : ℂ)))‖ = Real.exp (-a * t) := fun t => by
    rw [Complex.norm_exp]; congr 1; simp [z]
  have hpow_dom : ∀ (k : ℕ) {t : ℝ}, 0 ≤ t →
      Real.exp (-a * t) * (t ^ k / (k.factorial : ℝ)) ≤
        ((a / 2) ^ k)⁻¹ * Real.exp (-(a / 2) * t) := by
    intro k t ht
    have h1 := Real.pow_div_factorial_le_exp (a / 2 * t) (by positivity) k
    have hsp : t ^ k / (k.factorial : ℝ) = ((a / 2) ^ k)⁻¹ * ((a / 2 * t) ^ k / (k.factorial : ℝ)) := by
      rw [mul_pow]; field_simp [ne_of_gt (show 0 < a / 2 by positivity)]
    rw [hsp]
    have hexp : Real.exp (-a * t) * Real.exp (a / 2 * t) = Real.exp (-(a / 2) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-a * t) * (((a / 2) ^ k)⁻¹ * ((a / 2 * t) ^ k / (k.factorial : ℝ))) =
        ((a / 2) ^ k)⁻¹ * (Real.exp (-a * t) * ((a / 2 * t) ^ k / (k.factorial : ℝ))) := by ring
    have h3 : Real.exp (-a * t) * ((a / 2 * t) ^ k / (k.factorial : ℝ)) ≤ Real.exp (-(a / 2) * t) := by
      rw [← hexp]; exact mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos _))
    rw [h2]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have hint_k : ∀ k : ℕ,
      IntegrableOn (fun t : ℝ => Complex.exp (-(z * (t : ℂ))) * ((t : ℂ) ^ k / (k.factorial : ℂ)))
        (Set.Ioi 0) volume := by
    intro k
    have hdom : IntegrableOn (fun t : ℝ => ((a / 2) ^ k)⁻¹ * Real.exp (-(a / 2) * t))
        (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by linarith : -(a / 2) < 0) 0).const_mul _
    refine hdom.mono' ?_ ?_
    · refine ((Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).neg)).mul
        ((Complex.continuous_ofReal.pow k).div_const _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, hnorm_exp, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (le_of_lt ht), Complex.norm_natCast]
      exact hpow_dom k (le_of_lt ht)
  have hdz : ∀ t : ℝ, HasDerivAt (fun s : ℝ => -(z * (s : ℂ))) (-z) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => z * (s : ℂ)) z t := by simpa using h1.const_mul z
    exact h2.fun_neg
  intro k
  refine ⟨hint_k k, ?_⟩
  induction k with
  | zero =>
    let F : ℝ → ℂ := fun t => -(1 / z) * Complex.exp (-(z * (t : ℂ)))
    have hF_deriv : ∀ t : ℝ, HasDerivAt F (Complex.exp (-(z * (t : ℂ)))) t := fun t => by
      convert (hdz t).cexp.const_mul (-(1 / z)) using 1
      field_simp [hz_ne]
    have hF_tendsto : Tendsto F atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ (by
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop ha)).const_mul (‖z‖⁻¹))
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
      simp only [F, norm_mul, norm_neg, one_div, norm_inv, hnorm_exp]
      have : -a * t = -(a * t) := by ring
      rw [this]
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t _ => hF_deriv t) (by simpa using hint_k 0) hF_tendsto
    have hF0 : F 0 = -(1 / z) := by simp [F]
    simpa [hF0] using hftc
  | succ k ih =>
    let F : ℝ → ℂ := fun t =>
      -(1 / z) * Complex.exp (-(z * (t : ℂ))) * ((t : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ))
    let dF : ℝ → ℂ := fun t =>
      Complex.exp (-(z * (t : ℂ))) * ((t : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) -
      (1 / z) * (Complex.exp (-(z * (t : ℂ))) * ((t : ℂ) ^ k / (k.factorial : ℂ)))
    have hF_deriv : ∀ t : ℝ, HasDerivAt F (dF t) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => -(1 / z) * Complex.exp (-(z * (s : ℂ))))
          (Complex.exp (-(z * (t : ℂ)))) t := by
        convert (hdz t).cexp.const_mul (-(1 / z)) using 1; field_simp [hz_ne]
      have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ))
          ((t : ℂ) ^ k / (k.factorial : ℂ)) t := by
        have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        have hp : HasDerivAt (fun s : ℝ => (s : ℂ) ^ (k + 1)) (((k + 1 : ℕ) : ℂ) * (t : ℂ) ^ k) t := by
          simpa using hof.fun_pow (k + 1)
        convert hp.div_const (((k + 1).factorial : ℂ)) using 1
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hk1 : (((k + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        field_simp [hk1]
      convert h1.mul h2 using 1
      simp only [dF]; ring
    have hdF_int : IntegrableOn dF (Set.Ioi 0) volume :=
      (hint_k (k + 1)).sub ((hint_k k).const_mul (1 / z))
    have hF_tendsto : Tendsto F atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ (by
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop (show 0 < a / 2 by positivity))).const_mul
          (‖z‖⁻¹ * ((a / 2) ^ (k + 1))⁻¹))
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      simp only [F, norm_mul, norm_neg, norm_div, one_div, norm_pow, hnorm_exp,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, Complex.norm_natCast]
      have hd := hpow_dom (k + 1) ht
      have heq : -(a / 2) * t = -(a / 2 * t) := by ring
      rw [heq] at hd
      have hmul := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr (norm_nonneg z))
      have heq1 : ‖z‖⁻¹ * Real.exp (-a * t) * (t ^ (k + 1) / ((k + 1).factorial : ℝ)) =
          ‖z‖⁻¹ * (Real.exp (-a * t) * (t ^ (k + 1) / ((k + 1).factorial : ℝ))) := by ring
      have heq2 : ‖z‖⁻¹ * (((a / 2) ^ (k + 1))⁻¹ * Real.exp (-(a / 2 * t))) =
          ‖z‖⁻¹ * ((a / 2) ^ (k + 1))⁻¹ * Real.exp (-(a / 2 * t)) := by ring
      have hnorm_z : ‖z⁻¹‖ = ‖z‖⁻¹ := norm_inv z
      rw [hnorm_z, heq1]
      linarith
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t _ => hF_deriv t) hdF_int hF_tendsto
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero] at hftc
    have hsplit : ∫ t in Set.Ioi (0 : ℝ), dF t =
        (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) * ((t : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ))) -
        (1 / z) * (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) * ((t : ℂ) ^ k / (k.factorial : ℂ))) := by
      have := integral_sub (hint_k (k + 1)) ((hint_k k).const_mul (1 / z))
      rw [integral_const_mul] at this
      exact this
    rw [hsplit, ih] at hftc
    have hpow : (1 / z) * (1 / z ^ (k + 1)) = 1 / z ^ (k + 1 + 1) := by rw [pow_succ]; ring
    rw [hpow] at hftc
    exact sub_eq_zero.mp hftc

/-! ### Part 3: General Measure-Space Step 1 Helper for `L_{h,ε}` -/

private lemma borel_flow_aNeg_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Ph : (Ω → ℝ) → (Ω → ℝ)} {h σ : ℝ} (fs : BorelFlowStep Ω μ Ph h σ) :
    Integrable fs.aNeg fs.Λ := by
  have : IsFiniteMeasure fs.Λ := fs.hΛ_fin
  have hlint : ∫⁻ p, ‖fs.aNeg p‖ₑ ∂fs.Λ < ⊤ := by
    have hseq : ∀ p, ‖fs.aNeg p‖ₑ = ⨆ n : ℕ, ENNReal.ofReal (min (n : ℝ) (fs.aNeg p)) := fun p => by
      rw [Real.enorm_eq_ofReal (fs.haNeg_nonneg p)]
      apply le_antisymm
      · obtain ⟨N, hN⟩ := exists_nat_ge (fs.aNeg p)
        exact le_iSup_of_le N (ENNReal.ofReal_le_ofReal (le_min hN le_rfl))
      · exact iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_right _ _)
    simp_rw [hseq]
    rw [lintegral_iSup (fun n => (measurable_const.min fs.haNeg_meas).ennreal_ofReal)
      (fun _ _ hmn p => ENNReal.ofReal_le_ofReal (min_le_min_right _ (Nat.cast_le.mpr hmn)))]
    refine lt_of_le_of_lt (iSup_le fun n => ?_) fs.h_int_aPos.2
    have hbd_pos : Integrable (fun p => min (n : ℝ) (fs.aPos p)) fs.Λ :=
      Integrable.of_bound (measurable_const.min fs.haPos_meas).aestronglyMeasurable n
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Nat.cast_nonneg n) (fs.haPos_nonneg p))]
          exact min_le_left _ _)
    have hbd_neg : Integrable (fun p => min (n : ℝ) (fs.aNeg p)) fs.Λ :=
      Integrable.of_bound (measurable_const.min fs.haNeg_meas).aestronglyMeasurable n
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Nat.cast_nonneg n) (fs.haNeg_nonneg p))]
          exact min_le_left _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hbd_neg
          (Filter.Eventually.of_forall fun p => le_min (Nat.cast_nonneg n) (fs.haNeg_nonneg p))]
    have hswap_n : ∫ p, min (n : ℝ) (fs.aNeg p) ∂fs.Λ = ∫ p, min (n : ℝ) (fs.aPos p) ∂fs.Λ := by
      simp_rw [fs.ha_neg_eq]
      exact fs.ha_swap (fun p => min (n : ℝ) (fs.aPos p)) hbd_pos
    rw [hswap_n]
    have hle_pos : ∫ p, min (n : ℝ) (fs.aPos p) ∂fs.Λ ≤ ∫ p, fs.aPos p ∂fs.Λ :=
      integral_mono hbd_pos fs.h_int_aPos fun p => min_le_right _ _
    refine le_trans (ENNReal.ofReal_le_ofReal hle_pos) ?_
    rw [ofReal_integral_eq_lintegral_ofReal fs.h_int_aPos (Filter.Eventually.of_forall fs.haPos_nonneg)]
    refine lintegral_mono fun p => ?_
    rw [Real.enorm_eq_ofReal (fs.haPos_nonneg p)]
  exact ⟨fs.haNeg_meas.aestronglyMeasurable, hlint⟩

/-- General measure-space Step 1 bound for any bounded measurable resolvent `wf` of `L_{h,ε}`:
proves `0 ≤ R ∧ R ≤ (4 / π²) (σ / ω) + C0`. -/
private lemma borel_step1_from_resolvent {Ω : Type*} [MeasurableSpace Ω]
    (B : BorelMarkovProcess Ω) {ω : ℝ} (hω : 0 < ω) (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (wf : Ω → ℝ × ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hwf1_meas : Measurable (fun x => (wf x).1)) (hwf2_meas : Measurable (fun x => (wf x).2))
    (hwf1_bd : ∀ x, |(wf x).1| ≤ M) (hwf2_bd : ∀ x, |(wf x).2| ≤ M)
    (hL_eq : ∀ x : Ω,
      ((B.P (B.hSeq n) (fun y => (wf y).1) x - (wf x).1) / B.hSeq n +
        ε * ((∫ y, (wf y).1 ∂B.μ) - (wf x).1) = -ω * (wf x).2 - ω * B.f x) ∧
      ((B.P (B.hSeq n) (fun y => (wf y).2) x - (wf x).2) / B.hSeq n +
        ε * ((∫ y, (wf y).2 ∂B.μ) - (wf x).2) = ω * (wf x).1)) :
    let R := ∫ x, B.f x * (wf x).1 ∂B.μ
    0 ≤ R ∧ R ≤ (4 / Real.pi ^ 2) * (B.σ / ω) + C0 := by
  intro R
  have : IsProbabilityMeasure B.μ := B.hμ_prob
  let fs := B.flowStep n
  have : IsFiniteMeasure fs.Λ := fs.hΛ_fin
  set h := B.hSeq n
  have hh : 0 < h := B.hh_pos n
  have haNeg_int : Integrable fs.aNeg fs.Λ := borel_flow_aNeg_integrable fs
  have hwf_meas : Measurable wf := hwf1_meas.prodMk hwf2_meas
  have hH_meas : Measurable (fun x => polarH (wf x)) := polarH_continuous.measurable.comp hwf_meas
  have hPhi_meas : Measurable (fun x => polarPhi (wf x)) := polarPhi_continuous.measurable.comp hwf_meas
  have hH1_bd : ∀ x, |(polarH (wf x)).1| ≤ 3 * M := fun x => by
    have hG := polarG_abs_le_two (wf x).1 (wf x).2
    have hP := polarP_abs_le_one (wf x).1 (wf x).2
    have hs_pos : 0 < 2 / polarPsi (Real.sqrt ((wf x).1 ^ 2 + (wf x).2 ^ 2)) := div_pos two_pos (polarPsi_pos _)
    have hs_le1 : 2 / polarPsi (Real.sqrt ((wf x).1 ^ 2 + (wf x).2 ^ 2)) ≤ 1 :=
      le_of_lt ((div_lt_one (polarPsi_pos _)).mpr (polarPsi_gt_two _))
    unfold polarH; simp only []
    rw [abs_mul, abs_of_pos hs_pos]
    have htri := abs_sub (polarG (wf x).1 (wf x).2 * (wf x).1) (polarP (wf x).1 (wf x).2 * (wf x).2)
    rw [abs_mul, abs_mul] at htri
    have hm1 : |polarG (wf x).1 (wf x).2| * |(wf x).1| ≤ 2 * M := mul_le_mul hG (hwf1_bd x) (abs_nonneg _) (by norm_num)
    have hm2 : |polarP (wf x).1 (wf x).2| * |(wf x).2| ≤ 1 * M := mul_le_mul hP (hwf2_bd x) (abs_nonneg _) zero_le_one
    nlinarith [abs_nonneg (polarG (wf x).1 (wf x).2 * (wf x).1 - polarP (wf x).1 (wf x).2 * (wf x).2)]
  have hH2_bd : ∀ x, |(polarH (wf x)).2| ≤ 3 * M := fun x => by
    have hG := polarG_abs_le_two (wf x).1 (wf x).2
    have hP := polarP_abs_le_one (wf x).1 (wf x).2
    have hs_pos : 0 < 2 / polarPsi (Real.sqrt ((wf x).1 ^ 2 + (wf x).2 ^ 2)) := div_pos two_pos (polarPsi_pos _)
    have hs_le1 : 2 / polarPsi (Real.sqrt ((wf x).1 ^ 2 + (wf x).2 ^ 2)) ≤ 1 :=
      le_of_lt ((div_lt_one (polarPsi_pos _)).mpr (polarPsi_gt_two _))
    unfold polarH; simp only []
    rw [abs_mul, abs_of_pos hs_pos]
    have htri := abs_add_le (polarG (wf x).1 (wf x).2 * (wf x).2) (polarP (wf x).1 (wf x).2 * (wf x).1)
    rw [abs_mul, abs_mul] at htri
    have hm1 : |polarG (wf x).1 (wf x).2| * |(wf x).2| ≤ 2 * M := mul_le_mul hG (hwf2_bd x) (abs_nonneg _) (by norm_num)
    have hm2 : |polarP (wf x).1 (wf x).2| * |(wf x).1| ≤ 1 * M := mul_le_mul hP (hwf1_bd x) (abs_nonneg _) zero_le_one
    nlinarith [abs_nonneg (polarG (wf x).1 (wf x).2 * (wf x).2 + polarP (wf x).1 (wf x).2 * (wf x).1)]
  have hPhi_bd : ∀ x, |polarPhi (wf x)| ≤ 4 * M ^ 2 := fun x => by
    unfold polarPhi
    have hG := polarG_abs_le_two (wf x).1 (wf x).2
    have hpsi_gt2 := polarPsi_gt_two (Real.sqrt ((wf x).1 ^ 2 + (wf x).2 ^ 2))
    have hpsi_pos := polarPsi_pos (Real.sqrt ((wf x).1 ^ 2 + (wf x).2 ^ 2))
    rw [abs_mul, abs_div, abs_of_nonneg (by positivity), abs_of_pos hpsi_pos]
    have h1 : 2 * ((wf x).1 ^ 2 + (wf x).2 ^ 2) / polarPsi (Real.sqrt ((wf x).1 ^ 2 + (wf x).2 ^ 2)) ≤
        (wf x).1 ^ 2 + (wf x).2 ^ 2 := by rw [div_le_iff₀ hpsi_pos]; nlinarith [sq_nonneg (wf x).1, sq_nonneg (wf x).2]
    have h2 : (wf x).1 ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp (hwf1_bd x)]
    have h3 : (wf x).2 ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp (hwf2_bd x)]
    have hm : 2 * ((wf x).1 ^ 2 + (wf x).2 ^ 2) / polarPsi (Real.sqrt ((wf x).1 ^ 2 + (wf x).2 ^ 2)) * |polarG (wf x).1 (wf x).2| ≤
        (2 * M ^ 2) * 2 := mul_le_mul (by linarith) hG (abs_nonneg _) (by positivity)
    linarith
  have hint_mu : ∀ (φ : Ω → ℝ), Measurable φ → (∃ K, ∀ x, |φ x| ≤ K) → Integrable φ B.μ := by
    rintro φ hm ⟨K, hK⟩
    exact Integrable.of_bound hm.aestronglyMeasurable K (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hK x)
  have hint_aPos : ∀ (φ : Ω × Ω → ℝ), Measurable φ → (∃ K, ∀ p, |φ p| ≤ K) →
      Integrable (fun p => fs.aPos p * φ p) fs.Λ := by
    rintro φ hm ⟨K, hK⟩
    refine (fs.h_int_aPos.const_mul K).mono' (fs.haPos_meas.mul hm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fs.haPos_nonneg p)]
    exact mul_le_mul_of_nonneg_left (hK p) (fs.haPos_nonneg p) |> fun h => by linarith
  have hint_aNeg : ∀ (φ : Ω × Ω → ℝ), Measurable φ → (∃ K, ∀ p, |φ p| ≤ K) →
      Integrable (fun p => fs.aNeg p * φ p) fs.Λ := by
    rintro φ hm ⟨K, hK⟩
    refine (haNeg_int.const_mul K).mono' (fs.haNeg_meas.mul hm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fs.haNeg_nonneg p)]
    exact mul_le_mul_of_nonneg_left (hK p) (fs.haNeg_nonneg p) |> fun h => by linarith
  let Lw1 : Ω → ℝ := fun x => (B.P h (fun y => (wf y).1) x - (wf x).1) / h + ε * ((∫ y, (wf y).1 ∂B.μ) - (wf x).1)
  let Lw2 : Ω → ℝ := fun x => (B.P h (fun y => (wf y).2) x - (wf x).2) / h + ε * ((∫ y, (wf y).2 ∂B.μ) - (wf x).2)
  let HLw : ℝ := ∫ x, dot2 (polarH (wf x)) (Lw1 x, Lw2 x) ∂B.μ
  -- Step 1 Top: 2 R - (1 / ω) HLw ≤ C0
  have htop : 2 * R - (1 / ω) * HLw ≤ C0 := by
    have hpt : ∀ x, 2 * (B.f x * (wf x).1) - (1 / ω) * dot2 (polarH (wf x)) (Lw1 x, Lw2 x) =
        (2 * (wf x).1 + (polarH (wf x)).1) * B.f x - dot2 (polarH (wf x)) (rotJ (wf x)) := fun x => by
      have h1 : Lw1 x = -ω * (wf x).2 - ω * B.f x := (hL_eq x).1
      have h2 : Lw2 x = ω * (wf x).1 := (hL_eq x).2
      rw [h1, h2]; unfold dot2 rotJ; field_simp [ne_of_gt hω]; ring
    have hint1 : Integrable (fun x => 2 * (B.f x * (wf x).1)) B.μ :=
      hint_mu _ (measurable_const.mul (B.hf_meas.mul hwf1_meas)) ⟨2 * M, fun x => by
        rw [abs_mul, abs_of_pos two_pos, abs_mul]
        have := mul_le_mul (B.hf_bound x) (hwf1_bd x) (abs_nonneg _) zero_le_one; linarith⟩
    have hint2 : Integrable (fun x => (1 / ω) * dot2 (polarH (wf x)) (Lw1 x, Lw2 x)) B.μ := by
      have heq : (fun x => (1 / ω) * dot2 (polarH (wf x)) (Lw1 x, Lw2 x)) =
          fun x => (polarH (wf x)).1 * (-(wf x).2 - B.f x) + (polarH (wf x)).2 * (wf x).1 := by
        ext x; have h1 : Lw1 x = -ω * (wf x).2 - ω * B.f x := (hL_eq x).1
        have h2 : Lw2 x = ω * (wf x).1 := (hL_eq x).2
        rw [h1, h2]; unfold dot2; field_simp [ne_of_gt hω]
      rw [heq]
      exact hint_mu (fun x => (polarH (wf x)).1 * (-(wf x).2 - B.f x) + (polarH (wf x)).2 * (wf x).1)
        (((continuous_fst.measurable.comp hH_meas).mul (hwf2_meas.neg.sub B.hf_meas)).add
          ((continuous_snd.measurable.comp hH_meas).mul hwf1_meas))
        ⟨3 * M * (M + 1) + 3 * M * M, fun x => by
          have htri := abs_add_le ((polarH (wf x)).1 * (-(wf x).2 - B.f x)) ((polarH (wf x)).2 * (wf x).1)
          rw [abs_mul, abs_mul] at htri
          have ha1 : |-(wf x).2 - B.f x| ≤ M + 1 := by
            have := abs_sub (-(wf x).2) (B.f x); rw [abs_neg] at this; linarith [hwf2_bd x, B.hf_bound x]
          have hm1 := mul_le_mul (hH1_bd x) ha1 (abs_nonneg _) (by positivity)
          have hm2 := mul_le_mul (hH2_bd x) (hwf1_bd x) (abs_nonneg _) (by positivity)
          linarith⟩
    have hrew : 2 * R - (1 / ω) * HLw =
        ∫ x, ((2 * (wf x).1 + (polarH (wf x)).1) * B.f x - dot2 (polarH (wf x)) (rotJ (wf x))) ∂B.μ := by
      rw [show 2 * R = ∫ x, 2 * (B.f x * (wf x).1) ∂B.μ from (integral_const_mul 2 _).symm,
          show (1 / ω) * HLw = ∫ x, (1 / ω) * dot2 (polarH (wf x)) (Lw1 x, Lw2 x) ∂B.μ from (integral_const_mul (1 / ω) _).symm,
          ← integral_sub hint1 hint2]
      exact integral_congr_ae (Filter.Eventually.of_forall hpt)
    rw [hrew]
    have hle : ∫ x, ((2 * (wf x).1 + (polarH (wf x)).1) * B.f x - dot2 (polarH (wf x)) (rotJ (wf x))) ∂B.μ ≤
        ∫ _x, C0 ∂B.μ := by
      refine integral_mono ((hint1.sub hint2).congr (Filter.Eventually.of_forall hpt)) (integrable_const C0) fun x => ?_
      have h1 : (2 * (wf x).1 + (polarH (wf x)).1) * B.f x ≤ |2 * (wf x).1 + (polarH (wf x)).1| := by
        calc (2 * (wf x).1 + (polarH (wf x)).1) * B.f x
            ≤ |(2 * (wf x).1 + (polarH (wf x)).1) * B.f x| := le_abs_self _
          _ = |2 * (wf x).1 + (polarH (wf x)).1| * |B.f x| := abs_mul _ _
          _ ≤ |2 * (wf x).1 + (polarH (wf x)).1| * 1 := mul_le_mul_of_nonneg_left (B.hf_bound x) (abs_nonneg _)
          _ = |2 * (wf x).1 + (polarH (wf x)).1| := mul_one _
      linarith [polar_pointwise_bound (wf x)]
    simpa using hle
  -- Step 1 Dirichlet identity: Dh + Dε = ω * R
  let Dh : ℝ := (1 / (4 * h)) * ∫ p, (fs.aPos p + fs.aNeg p) * normSq2 (wf p.2 - wf p.1) ∂fs.Λ
  let Dε : ℝ := (ε / 2) * ∫ p, normSq2 (wf p.2 - wf p.1) ∂(B.μ.prod B.μ)
  have hcoord_h : ∀ (u : Ω → ℝ), Measurable u → (∀ x, |u x| ≤ M) →
      -(∫ x, u x * (B.P h u x - u x) ∂B.μ) =
        (1 / 4 : ℝ) * ∫ p, (fs.aPos p + fs.aNeg p) * (u p.2 - u p.1) ^ 2 ∂fs.Λ := by
    intro u hu hMu
    have hu_sq_bd : ∀ x, |(u x) ^ 2| ≤ M ^ 2 := fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hMu x) 2
    have hdiff_sq_bd : ∀ p : Ω × Ω, |(u p.2 - u p.1) ^ 2| ≤ (2 * M) ^ 2 := fun p => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (by have := abs_sub (u p.2) (u p.1); linarith [hMu p.1, hMu p.2]) 2
    have h1 : ∫ x, u x * (B.P h u x - u x) ∂B.μ =
        (∫ p, fs.aPos p * u p.1 * u p.2 ∂fs.Λ) - (∫ p, fs.aPos p * (u p.1) ^ 2 ∂fs.Λ) := by
      have hsub : ∀ x, u x * (B.P h u x - u x) = u x * B.P h u x - (u x) ^ 2 := fun x => by ring
      simp_rw [hsub]
      rw [integral_sub
        (hint_mu (fun x => u x * B.P h u x) (hu.mul (B.hP_meas h (le_of_lt hh) u hu ⟨M, hMu⟩)) ⟨M ^ 2, fun x => by
          rw [abs_mul]; have := mul_le_mul (hMu x) (B.hP_bound h (le_of_lt hh) u M hMu x) (abs_nonneg _) hM; linarith⟩)
        (hint_mu (fun x => (u x) ^ 2) (hu.pow_const 2) ⟨M ^ 2, hu_sq_bd⟩),
        fs.h_action u u hu hu ⟨M, hMu⟩ ⟨M, hMu⟩,
        fs.h_marg_fst (fun x => (u x) ^ 2) (hu.pow_const 2) ⟨M ^ 2, hu_sq_bd⟩]
    have hmarg_eq : ∫ p, fs.aPos p * (u p.2) ^ 2 ∂fs.Λ = ∫ p, fs.aPos p * (u p.1) ^ 2 ∂fs.Λ := by
      rw [fs.h_marg_snd (fun x => (u x) ^ 2) (hu.pow_const 2) ⟨M ^ 2, hu_sq_bd⟩,
          fs.h_marg_fst (fun x => (u x) ^ 2) (hu.pow_const 2) ⟨M ^ 2, hu_sq_bd⟩]
    have hswap_sq : ∫ p, fs.aNeg p * (u p.2 - u p.1) ^ 2 ∂fs.Λ =
        ∫ p, fs.aPos p * (u p.2 - u p.1) ^ 2 ∂fs.Λ := by
      have heq : (fun p : Ω × Ω => fs.aNeg p * (u p.2 - u p.1) ^ 2) =
          fun p => fs.aPos (p.2, p.1) * (u (p.2, p.1).2 - u (p.2, p.1).1) ^ 2 := by
        ext p; rw [fs.ha_neg_eq]; ring
      rw [heq]
      exact fs.ha_swap (fun p => fs.aPos p * (u p.2 - u p.1) ^ 2)
        (hint_aPos (fun p => (u p.2 - u p.1) ^ 2) (((hu.comp measurable_snd).sub (hu.comp measurable_fst)).pow_const 2) ⟨_, hdiff_sq_bd⟩)
    have hsum_int : ∫ p, (fs.aPos p + fs.aNeg p) * (u p.2 - u p.1) ^ 2 ∂fs.Λ =
        2 * ∫ p, fs.aPos p * (u p.2 - u p.1) ^ 2 ∂fs.Λ := by
      have : (fun p => (fs.aPos p + fs.aNeg p) * (u p.2 - u p.1) ^ 2) =
          fun p => fs.aPos p * (u p.2 - u p.1) ^ 2 + fs.aNeg p * (u p.2 - u p.1) ^ 2 := by ext p; ring
      rw [this, integral_add
        (hint_aPos (fun p => (u p.2 - u p.1) ^ 2) (((hu.comp measurable_snd).sub (hu.comp measurable_fst)).pow_const 2) ⟨_, hdiff_sq_bd⟩)
        (hint_aNeg (fun p => (u p.2 - u p.1) ^ 2) (((hu.comp measurable_snd).sub (hu.comp measurable_fst)).pow_const 2) ⟨_, hdiff_sq_bd⟩),
        hswap_sq]; ring
    have hexp : ∫ p, fs.aPos p * (u p.2 - u p.1) ^ 2 ∂fs.Λ =
        (∫ p, fs.aPos p * (u p.2) ^ 2 ∂fs.Λ) - 2 * (∫ p, fs.aPos p * u p.1 * u p.2 ∂fs.Λ) +
        (∫ p, fs.aPos p * (u p.1) ^ 2 ∂fs.Λ) := by
      have hpt : (fun p => fs.aPos p * (u p.2 - u p.1) ^ 2) =
          fun p => (fs.aPos p * (u p.2) ^ 2 - 2 * (fs.aPos p * (u p.1 * u p.2))) + fs.aPos p * (u p.1) ^ 2 := by
        ext p; ring
      have h12_int : Integrable (fun p => fs.aPos p * (u p.1 * u p.2)) fs.Λ :=
        hint_aPos (fun p => u p.1 * u p.2) ((hu.comp measurable_fst).mul (hu.comp measurable_snd)) ⟨M ^ 2, fun p => by
          rw [abs_mul]; have := mul_le_mul (hMu p.1) (hMu p.2) (abs_nonneg _) hM; linarith⟩
      have hu2_int : Integrable (fun p => fs.aPos p * (u p.2) ^ 2) fs.Λ :=
        hint_aPos (fun p => (u p.2) ^ 2) ((hu.comp measurable_snd).pow_const 2) ⟨_, fun p => hu_sq_bd p.2⟩
      have hu1_int : Integrable (fun p => fs.aPos p * (u p.1) ^ 2) fs.Λ :=
        hint_aPos (fun p => (u p.1) ^ 2) ((hu.comp measurable_fst).pow_const 2) ⟨_, fun p => hu_sq_bd p.1⟩
      have hsub_int : Integrable (fun p => fs.aPos p * (u p.2) ^ 2 - 2 * (fs.aPos p * (u p.1 * u p.2))) fs.Λ :=
        hu2_int.sub (h12_int.const_mul 2)
      rw [hpt, integral_add hsub_int hu1_int,
          integral_sub hu2_int (h12_int.const_mul 2), integral_const_mul]
      have h12_eq : ∫ p, fs.aPos p * (u p.1 * u p.2) ∂fs.Λ = ∫ p, fs.aPos p * u p.1 * u p.2 ∂fs.Λ := by
        congr 1; ext p; ring
      rw [h12_eq]
    rw [h1, hsum_int, hexp, hmarg_eq]; ring
  have hcoord_ε : ∀ (u : Ω → ℝ), Measurable u → (∀ x, |u x| ≤ M) →
      -(∫ x, u x * ((∫ y, u y ∂B.μ) - u x) ∂B.μ) =
        (1 / 2 : ℝ) * ∫ p, (u p.2 - u p.1) ^ 2 ∂(B.μ.prod B.μ) := by
    intro u hu hMu
    have hu_sq_bd : ∀ x, |(u x) ^ 2| ≤ M ^ 2 := fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hMu x) 2
    have hu_int : Integrable u B.μ := hint_mu u hu ⟨M, hMu⟩
    have husq_int : Integrable (fun x => (u x) ^ 2) B.μ := hint_mu (fun x => (u x) ^ 2) (hu.pow_const 2) ⟨_, hu_sq_bd⟩
    have hint_p : Integrable (fun p : Ω × Ω => (u p.2 - u p.1) ^ 2) (B.μ.prod B.μ) :=
      Integrable.of_bound (((hu.comp measurable_snd).sub (hu.comp measurable_fst)).pow_const 2).aestronglyMeasurable
        ((2 * M) ^ 2) (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (by have := abs_sub (u p.2) (u p.1); linarith [hMu p.1, hMu p.2]) 2)
    rw [integral_prod _ hint_p]
    have hinner : ∀ x, ∫ y, (u y - u x) ^ 2 ∂B.μ =
        (∫ y, (u y) ^ 2 ∂B.μ) - 2 * u x * (∫ y, u y ∂B.μ) + (u x) ^ 2 := fun x => by
      have hpt : ∀ y, (u y - u x) ^ 2 = ((u y) ^ 2 - (2 * u x) * u y) + (u x) ^ 2 := fun y => by ring
      simp_rw [hpt]
      have hsub_y : Integrable (fun y => (u y) ^ 2 - (2 * u x) * u y) B.μ :=
        husq_int.sub (hu_int.const_mul (2 * u x))
      rw [integral_add hsub_y (integrable_const _),
          integral_sub husq_int (hu_int.const_mul (2 * u x)), integral_const_mul]
      simp
    have hpt_x : ∀ x, (∫ y, (u y) ^ 2 ∂B.μ) - 2 * u x * (∫ y, u y ∂B.μ) + (u x) ^ 2 =
        ((∫ y, (u y) ^ 2 ∂B.μ) - (2 * (∫ y, u y ∂B.μ)) * u x) + (u x) ^ 2 := fun x => by ring
    simp_rw [hinner, hpt_x]
    have hlin_x : Integrable (fun x => (2 * (∫ y, u y ∂B.μ)) * u x) B.μ := hu_int.const_mul _
    have hsub_x : Integrable (fun x => (∫ y, (u y) ^ 2 ∂B.μ) - (2 * (∫ y, u y ∂B.μ)) * u x) B.μ :=
      (integrable_const _).sub hlin_x
    rw [integral_add hsub_x husq_int, integral_sub (integrable_const _) hlin_x, integral_const_mul]
    have hlhs_exp : ∫ x, u x * ((∫ y, u y ∂B.μ) - u x) ∂B.μ =
        (∫ x, u x ∂B.μ) * (∫ y, u y ∂B.μ) - ∫ x, (u x) ^ 2 ∂B.μ := by
      have hpt : ∀ x, u x * ((∫ y, u y ∂B.μ) - u x) = u x * (∫ y, u y ∂B.μ) - (u x) ^ 2 := fun x => by ring
      simp_rw [hpt]
      rw [integral_sub (hu_int.mul_const _) husq_int, integral_mul_const]
    rw [hlhs_exp]; simp; ring
  have hDir_eq : Dh + Dε = ω * R := by
    have hpt : ∀ x, -((wf x).1 * Lw1 x + (wf x).2 * Lw2 x) = ω * (B.f x * (wf x).1) := fun x => by
      have h1 : Lw1 x = -ω * (wf x).2 - ω * B.f x := (hL_eq x).1
      have h2 : Lw2 x = ω * (wf x).1 := (hL_eq x).2
      rw [h1, h2]; ring
    have hlhs : -(∫ x, ((wf x).1 * Lw1 x + (wf x).2 * Lw2 x) ∂B.μ) = ω * R := by
      rw [← integral_neg]; simp_rw [hpt, integral_const_mul]; rfl
    have h1h := hcoord_h (fun y => (wf y).1) hwf1_meas hwf1_bd
    have h2h := hcoord_h (fun y => (wf y).2) hwf2_meas hwf2_bd
    have h1ε := hcoord_ε (fun y => (wf y).1) hwf1_meas hwf1_bd
    have h2ε := hcoord_ε (fun y => (wf y).2) hwf2_meas hwf2_bd
    have hmu_1h : Integrable (fun x => (wf x).1 * (B.P h (fun y => (wf y).1) x - (wf x).1)) B.μ :=
      hint_mu (fun x => (wf x).1 * (B.P h (fun y => (wf y).1) x - (wf x).1))
        (hwf1_meas.mul ((B.hP_meas h (le_of_lt hh) _ hwf1_meas ⟨M, hwf1_bd⟩).sub hwf1_meas))
        ⟨2 * M ^ 2, fun x => by
          rw [abs_mul]
          have hsub := abs_sub (B.P h (fun y => (wf y).1) x) (wf x).1
          have hpb := B.hP_bound h (le_of_lt hh) _ M hwf1_bd x
          have h2M : |B.P h (fun y => (wf y).1) x - (wf x).1| ≤ 2 * M := by linarith [hwf1_bd x]
          have hm := mul_le_mul (hwf1_bd x) h2M (abs_nonneg _) hM
          linarith⟩
    have hmu_2h : Integrable (fun x => (wf x).2 * (B.P h (fun y => (wf y).2) x - (wf x).2)) B.μ :=
      hint_mu (fun x => (wf x).2 * (B.P h (fun y => (wf y).2) x - (wf x).2))
        (hwf2_meas.mul ((B.hP_meas h (le_of_lt hh) _ hwf2_meas ⟨M, hwf2_bd⟩).sub hwf2_meas))
        ⟨2 * M ^ 2, fun x => by
          rw [abs_mul]
          have hsub := abs_sub (B.P h (fun y => (wf y).2) x) (wf x).2
          have hpb := B.hP_bound h (le_of_lt hh) _ M hwf2_bd x
          have h2M : |B.P h (fun y => (wf y).2) x - (wf x).2| ≤ 2 * M := by linarith [hwf2_bd x]
          have hm := mul_le_mul (hwf2_bd x) h2M (abs_nonneg _) hM
          linarith⟩
    have hmu_1ε : Integrable (fun x => (wf x).1 * ((∫ y, (wf y).1 ∂B.μ) - (wf x).1)) B.μ :=
      hint_mu (fun x => (wf x).1 * ((∫ y, (wf y).1 ∂B.μ) - (wf x).1))
        (hwf1_meas.mul (measurable_const.sub hwf1_meas))
        ⟨M * (|∫ y, (wf y).1 ∂B.μ| + M), fun x => by
          rw [abs_mul]; have := abs_sub (∫ y, (wf y).1 ∂B.μ) (wf x).1
          exact mul_le_mul (hwf1_bd x) (by linarith [hwf1_bd x]) (abs_nonneg _) hM⟩
    have hmu_2ε : Integrable (fun x => (wf x).2 * ((∫ y, (wf y).2 ∂B.μ) - (wf x).2)) B.μ :=
      hint_mu (fun x => (wf x).2 * ((∫ y, (wf y).2 ∂B.μ) - (wf x).2))
        (hwf2_meas.mul (measurable_const.sub hwf2_meas))
        ⟨M * (|∫ y, (wf y).2 ∂B.μ| + M), fun x => by
          rw [abs_mul]; have := abs_sub (∫ y, (wf y).2 ∂B.μ) (wf x).2
          exact mul_le_mul (hwf2_bd x) (by linarith [hwf2_bd x]) (abs_nonneg _) hM⟩
    have hsplit : ∫ x, ((wf x).1 * Lw1 x + (wf x).2 * Lw2 x) ∂B.μ =
        (1 / h) * ((∫ x, (wf x).1 * (B.P h (fun y => (wf y).1) x - (wf x).1) ∂B.μ) +
          (∫ x, (wf x).2 * (B.P h (fun y => (wf y).2) x - (wf x).2) ∂B.μ)) +
        ε * ((∫ x, (wf x).1 * ((∫ y, (wf y).1 ∂B.μ) - (wf x).1) ∂B.μ) +
          (∫ x, (wf x).2 * ((∫ y, (wf y).2 ∂B.μ) - (wf x).2) ∂B.μ)) := by
      have hrew : (fun x => (wf x).1 * Lw1 x + (wf x).2 * Lw2 x) =
          fun x => (1 / h) * ((wf x).1 * (B.P h (fun y => (wf y).1) x - (wf x).1) +
              (wf x).2 * (B.P h (fun y => (wf y).2) x - (wf x).2)) +
            ε * ((wf x).1 * ((∫ y, (wf y).1 ∂B.μ) - (wf x).1) +
              (wf x).2 * ((∫ y, (wf y).2 ∂B.μ) - (wf x).2)) := by ext x; simp only [Lw1, Lw2]; ring
      have hA : Integrable (fun x => (1 / h) * ((wf x).1 * (B.P h (fun y => (wf y).1) x - (wf x).1) +
          (wf x).2 * (B.P h (fun y => (wf y).2) x - (wf x).2))) B.μ := (hmu_1h.add hmu_2h).const_mul (1 / h)
      have hB : Integrable (fun x => ε * ((wf x).1 * ((∫ y, (wf y).1 ∂B.μ) - (wf x).1) +
          (wf x).2 * ((∫ y, (wf y).2 ∂B.μ) - (wf x).2))) B.μ := (hmu_1ε.add hmu_2ε).const_mul ε
      rw [hrew, integral_add hA hB, integral_const_mul, integral_const_mul,
          integral_add hmu_1h hmu_2h, integral_add hmu_1ε hmu_2ε]
    have hL_add : ∫ p, (fs.aPos p + fs.aNeg p) * normSq2 (wf p.2 - wf p.1) ∂fs.Λ =
        (∫ p, (fs.aPos p + fs.aNeg p) * ((wf p.2).1 - (wf p.1).1) ^ 2 ∂fs.Λ) +
        (∫ p, (fs.aPos p + fs.aNeg p) * ((wf p.2).2 - (wf p.1).2) ^ 2 ∂fs.Λ) := by
      have hpt' : (fun p : Ω × Ω => (fs.aPos p + fs.aNeg p) * normSq2 (wf p.2 - wf p.1)) =
          fun p => (fs.aPos p + fs.aNeg p) * ((wf p.2).1 - (wf p.1).1) ^ 2 +
            (fs.aPos p + fs.aNeg p) * ((wf p.2).2 - (wf p.1).2) ^ 2 := by
        ext p; unfold normSq2; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      rw [hpt']
      refine integral_add ?_ ?_
      · have : (fun p : Ω × Ω => (fs.aPos p + fs.aNeg p) * ((wf p.2).1 - (wf p.1).1) ^ 2) =
            fun p => fs.aPos p * ((wf p.2).1 - (wf p.1).1) ^ 2 + fs.aNeg p * ((wf p.2).1 - (wf p.1).1) ^ 2 := by ext p; ring
        rw [this]
        have hbd : ∀ p : Ω × Ω, |((wf p.2).1 - (wf p.1).1) ^ 2| ≤ (2 * M) ^ 2 := fun p => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (by have := abs_sub (wf p.2).1 (wf p.1).1; linarith [hwf1_bd p.1, hwf1_bd p.2]) 2
        exact (hint_aPos (fun p => ((wf p.2).1 - (wf p.1).1) ^ 2) (((hwf1_meas.comp measurable_snd).sub (hwf1_meas.comp measurable_fst)).pow_const 2) ⟨_, hbd⟩).add
          (hint_aNeg (fun p => ((wf p.2).1 - (wf p.1).1) ^ 2) (((hwf1_meas.comp measurable_snd).sub (hwf1_meas.comp measurable_fst)).pow_const 2) ⟨_, hbd⟩)
      · have : (fun p : Ω × Ω => (fs.aPos p + fs.aNeg p) * ((wf p.2).2 - (wf p.1).2) ^ 2) =
            fun p => fs.aPos p * ((wf p.2).2 - (wf p.1).2) ^ 2 + fs.aNeg p * ((wf p.2).2 - (wf p.1).2) ^ 2 := by ext p; ring
        rw [this]
        have hbd : ∀ p : Ω × Ω, |((wf p.2).2 - (wf p.1).2) ^ 2| ≤ (2 * M) ^ 2 := fun p => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (by have := abs_sub (wf p.2).2 (wf p.1).2; linarith [hwf2_bd p.1, hwf2_bd p.2]) 2
        exact (hint_aPos (fun p => ((wf p.2).2 - (wf p.1).2) ^ 2) (((hwf2_meas.comp measurable_snd).sub (hwf2_meas.comp measurable_fst)).pow_const 2) ⟨_, hbd⟩).add
          (hint_aNeg (fun p => ((wf p.2).2 - (wf p.1).2) ^ 2) (((hwf2_meas.comp measurable_snd).sub (hwf2_meas.comp measurable_fst)).pow_const 2) ⟨_, hbd⟩)
    have hP_add : ∫ p, normSq2 (wf p.2 - wf p.1) ∂(B.μ.prod B.μ) =
        (∫ p, ((wf p.2).1 - (wf p.1).1) ^ 2 ∂(B.μ.prod B.μ)) +
        (∫ p, ((wf p.2).2 - (wf p.1).2) ^ 2 ∂(B.μ.prod B.μ)) :=
      integral_add
        (Integrable.of_bound (((hwf1_meas.comp measurable_snd).sub (hwf1_meas.comp measurable_fst)).pow_const 2).aestronglyMeasurable
          ((2 * M) ^ 2) (Filter.Eventually.of_forall fun p => by
            rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (by simp only [Prod.fst_sub]; have := abs_sub (wf p.2).1 (wf p.1).1; linarith [hwf1_bd p.1, hwf1_bd p.2]) 2))
        (Integrable.of_bound (((hwf2_meas.comp measurable_snd).sub (hwf2_meas.comp measurable_fst)).pow_const 2).aestronglyMeasurable
          ((2 * M) ^ 2) (Filter.Eventually.of_forall fun p => by
            rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (by simp only [Prod.snd_sub]; have := abs_sub (wf p.2).2 (wf p.1).2; linarith [hwf2_bd p.1, hwf2_bd p.2]) 2))
    unfold Dh Dε
    rw [hL_add, hP_add]
    have hDh' : (1 / (4 * h)) * ((∫ p, (fs.aPos p + fs.aNeg p) * ((wf p.2).1 - (wf p.1).1) ^ 2 ∂fs.Λ) +
          (∫ p, (fs.aPos p + fs.aNeg p) * ((wf p.2).2 - (wf p.1).2) ^ 2 ∂fs.Λ)) =
        -(1 / h) * ((∫ x, (wf x).1 * (B.P h (fun y => (wf y).1) x - (wf x).1) ∂B.μ) +
          (∫ x, (wf x).2 * (B.P h (fun y => (wf y).2) x - (wf x).2) ∂B.μ)) := by
      field_simp [ne_of_gt hh]; linarith
    have hDε' : (ε / 2) * ((∫ p, ((wf p.2).1 - (wf p.1).1) ^ 2 ∂(B.μ.prod B.μ)) +
          (∫ p, ((wf p.2).2 - (wf p.1).2) ^ 2 ∂(B.μ.prod B.μ))) =
        -ε * ((∫ x, (wf x).1 * ((∫ y, (wf y).1 ∂B.μ) - (wf x).1) ∂B.μ) +
          (∫ x, (wf x).2 * ((∫ y, (wf y).2 ∂B.μ) - (wf x).2) ∂B.μ)) := by
      have h1' : ∫ p, ((wf p.2).1 - (wf p.1).1) ^ 2 ∂(B.μ.prod B.μ) =
          -2 * ∫ x, (wf x).1 * ((∫ y, (wf y).1 ∂B.μ) - (wf x).1) ∂B.μ := by linarith [h1ε]
      have h2' : ∫ p, ((wf p.2).2 - (wf p.1).2) ^ 2 ∂(B.μ.prod B.μ) =
          -2 * ∫ x, (wf x).2 * ((∫ y, (wf y).2 ∂B.μ) - (wf x).2) ∂B.μ := by linarith [h2ε]
      rw [h1', h2']; ring
    linarith
  -- Step 1 Bottom bound: HLw ≤ Dh + Dε + cConst^2 * B.σ
  have hbot : HLw ≤ Dh + Dε + cConst ^ 2 * B.σ := by
    let HLw_h : ℝ := (1 / h) * ∫ x, ((polarH (wf x)).1 * (B.P h (fun y => (wf y).1) x - (wf x).1) +
        (polarH (wf x)).2 * (B.P h (fun y => (wf y).2) x - (wf x).2)) ∂B.μ
    let HLw_ε : ℝ := ε * ∫ x, ((polarH (wf x)).1 * ((∫ y, (wf y).1 ∂B.μ) - (wf x).1) +
        (polarH (wf x)).2 * ((∫ y, (wf y).2 ∂B.μ) - (wf x).2)) ∂B.μ
    have hH1_int : Integrable (fun x => (polarH (wf x)).1 * (B.P h (fun y => (wf y).1) x - (wf x).1)) B.μ :=
      hint_mu (fun x => (polarH (wf x)).1 * (B.P h (fun y => (wf y).1) x - (wf x).1))
        ((continuous_fst.measurable.comp hH_meas).mul ((B.hP_meas h (le_of_lt hh) _ hwf1_meas ⟨M, hwf1_bd⟩).sub hwf1_meas))
        ⟨6 * M ^ 2, fun x => by
          rw [abs_mul]
          have hsub := abs_sub (B.P h (fun y => (wf y).1) x) (wf x).1
          have hpb := B.hP_bound h (le_of_lt hh) _ M hwf1_bd x
          have h2M : |B.P h (fun y => (wf y).1) x - (wf x).1| ≤ 2 * M := by linarith [hwf1_bd x]
          have hm := mul_le_mul (hH1_bd x) h2M (abs_nonneg _) (by positivity)
          linarith⟩
    have hH2_int : Integrable (fun x => (polarH (wf x)).2 * (B.P h (fun y => (wf y).2) x - (wf x).2)) B.μ :=
      hint_mu (fun x => (polarH (wf x)).2 * (B.P h (fun y => (wf y).2) x - (wf x).2))
        ((continuous_snd.measurable.comp hH_meas).mul ((B.hP_meas h (le_of_lt hh) _ hwf2_meas ⟨M, hwf2_bd⟩).sub hwf2_meas))
        ⟨6 * M ^ 2, fun x => by
          rw [abs_mul]
          have hsub := abs_sub (B.P h (fun y => (wf y).2) x) (wf x).2
          have hpb := B.hP_bound h (le_of_lt hh) _ M hwf2_bd x
          have h2M : |B.P h (fun y => (wf y).2) x - (wf x).2| ≤ 2 * M := by linarith [hwf2_bd x]
          have hm := mul_le_mul (hH2_bd x) h2M (abs_nonneg _) (by positivity)
          linarith⟩
    have hH1ε_int : Integrable (fun x => (polarH (wf x)).1 * ((∫ y, (wf y).1 ∂B.μ) - (wf x).1)) B.μ :=
      hint_mu (fun x => (polarH (wf x)).1 * ((∫ y, (wf y).1 ∂B.μ) - (wf x).1))
        ((continuous_fst.measurable.comp hH_meas).mul (measurable_const.sub hwf1_meas))
        ⟨3 * M * (|∫ y, (wf y).1 ∂B.μ| + M), fun x => by
          rw [abs_mul]; have := abs_sub (∫ y, (wf y).1 ∂B.μ) (wf x).1
          exact mul_le_mul (hH1_bd x) (by linarith [hwf1_bd x]) (abs_nonneg _) (by positivity)⟩
    have hH2ε_int : Integrable (fun x => (polarH (wf x)).2 * ((∫ y, (wf y).2 ∂B.μ) - (wf x).2)) B.μ :=
      hint_mu (fun x => (polarH (wf x)).2 * ((∫ y, (wf y).2 ∂B.μ) - (wf x).2))
        ((continuous_snd.measurable.comp hH_meas).mul (measurable_const.sub hwf2_meas))
        ⟨3 * M * (|∫ y, (wf y).2 ∂B.μ| + M), fun x => by
          rw [abs_mul]; have := abs_sub (∫ y, (wf y).2 ∂B.μ) (wf x).2
          exact mul_le_mul (hH2_bd x) (by linarith [hwf2_bd x]) (abs_nonneg _) (by positivity)⟩
    have hHLw_split : HLw = HLw_h + HLw_ε := by
      unfold HLw HLw_h HLw_ε
      have hpt : (fun x => dot2 (polarH (wf x)) (Lw1 x, Lw2 x)) =
          fun x => (1 / h) * ((polarH (wf x)).1 * (B.P h (fun y => (wf y).1) x - (wf x).1) +
              (polarH (wf x)).2 * (B.P h (fun y => (wf y).2) x - (wf x).2)) +
            ε * ((polarH (wf x)).1 * ((∫ y, (wf y).1 ∂B.μ) - (wf x).1) +
              (polarH (wf x)).2 * ((∫ y, (wf y).2 ∂B.μ) - (wf x).2)) := by
        ext x; unfold dot2; simp only [Lw1, Lw2]; ring
      have hA : Integrable (fun x => (1 / h) * ((polarH (wf x)).1 * (B.P h (fun y => (wf y).1) x - (wf x).1) +
          (polarH (wf x)).2 * (B.P h (fun y => (wf y).2) x - (wf x).2))) B.μ := (hH1_int.add hH2_int).const_mul (1 / h)
      have hB : Integrable (fun x => ε * ((polarH (wf x)).1 * ((∫ y, (wf y).1 ∂B.μ) - (wf x).1) +
          (polarH (wf x)).2 * ((∫ y, (wf y).2 ∂B.μ) - (wf x).2))) B.μ := (hH1ε_int.add hH2ε_int).const_mul ε
      rw [hpt, integral_add hA hB, integral_const_mul, integral_const_mul]
    -- Piece 1: HLw_h ≤ Dh + cConst^2 * B.σ
    have hdot1_meas : Measurable (fun p : Ω × Ω => dot2 (polarH (wf p.1)) (wf p.2 - wf p.1)) :=
      (((continuous_fst.measurable.comp hH_meas).comp measurable_fst).mul
        ((hwf1_meas.comp measurable_snd).sub (hwf1_meas.comp measurable_fst))).add
      (((continuous_snd.measurable.comp hH_meas).comp measurable_fst).mul
        ((hwf2_meas.comp measurable_snd).sub (hwf2_meas.comp measurable_fst)))
    have hdot2_meas : Measurable (fun p : Ω × Ω => dot2 (polarH (wf p.2)) (wf p.2 - wf p.1)) :=
      (((continuous_fst.measurable.comp hH_meas).comp measurable_snd).mul
        ((hwf1_meas.comp measurable_snd).sub (hwf1_meas.comp measurable_fst))).add
      (((continuous_snd.measurable.comp hH_meas).comp measurable_snd).mul
        ((hwf2_meas.comp measurable_snd).sub (hwf2_meas.comp measurable_fst)))
    have hdot_bd : ∀ (q : Ω × Ω → ℝ × ℝ), (∀ p, |(q p).1| ≤ 3 * M) → (∀ p, |(q p).2| ≤ 3 * M) →
        ∀ p : Ω × Ω, |dot2 (q p) (wf p.2 - wf p.1)| ≤ 12 * M ^ 2 := fun q hq1 hq2 p => by
      unfold dot2; simp only [Prod.fst_sub, Prod.snd_sub]
      have htri := abs_add_le ((q p).1 * ((wf p.2).1 - (wf p.1).1)) ((q p).2 * ((wf p.2).2 - (wf p.1).2))
      rw [abs_mul, abs_mul] at htri
      have hd1 : |(wf p.2).1 - (wf p.1).1| ≤ 2 * M := by
        have := abs_sub (wf p.2).1 (wf p.1).1; linarith [hwf1_bd p.1, hwf1_bd p.2]
      have hd2 : |(wf p.2).2 - (wf p.1).2| ≤ 2 * M := by
        have := abs_sub (wf p.2).2 (wf p.1).2; linarith [hwf2_bd p.1, hwf2_bd p.2]
      have hm1 := mul_le_mul (hq1 p) hd1 (abs_nonneg _) (by positivity)
      have hm2 := mul_le_mul (hq2 p) hd2 (abs_nonneg _) (by positivity)
      linarith
    have hbot_h : HLw_h ≤ Dh + cConst ^ 2 * B.σ := by
      have hc : ∀ (q u : Ω → ℝ), Measurable q → (∀ x, |q x| ≤ 3 * M) →
          Measurable u → (∀ x, |u x| ≤ M) →
          ∫ x, q x * (B.P h u x - u x) ∂B.μ = ∫ p, fs.aPos p * (q p.1 * (u p.2 - u p.1)) ∂fs.Λ := by
        intro q u hq hMq hu hMu
        have hsub : ∀ x, q x * (B.P h u x - u x) = q x * B.P h u x - q x * u x := fun x => by ring
        simp_rw [hsub]
        rw [integral_sub
          (hint_mu (fun x => q x * B.P h u x) (hq.mul (B.hP_meas h (le_of_lt hh) u hu ⟨M, hMu⟩)) ⟨3 * M ^ 2, fun x => by
            rw [abs_mul]; have := mul_le_mul (hMq x) (B.hP_bound h (le_of_lt hh) u M hMu x) (abs_nonneg _) (by positivity); linarith⟩)
          (hint_mu (fun x => q x * u x) (hq.mul hu) ⟨3 * M ^ 2, fun x => by
            rw [abs_mul]; have := mul_le_mul (hMq x) (hMu x) (abs_nonneg _) (by positivity); linarith⟩),
          fs.h_action q u hq hu ⟨3 * M, hMq⟩ ⟨M, hMu⟩,
          ← fs.h_marg_fst (fun x => q x * u x) (hq.mul hu) ⟨3 * M ^ 2, fun x => by
            rw [abs_mul]; have := mul_le_mul (hMq x) (hMu x) (abs_nonneg _) (by positivity); linarith⟩]
        have hpt : (fun p : Ω × Ω => fs.aPos p * (q p.1 * (u p.2 - u p.1))) =
            fun p => fs.aPos p * (q p.1 * u p.2) - fs.aPos p * (q p.1 * u p.1) := by ext p; ring
        rw [hpt, integral_sub
          (hint_aPos (fun p => q p.1 * u p.2) ((hq.comp measurable_fst).mul (hu.comp measurable_snd)) ⟨3 * M ^ 2, fun p => by
            rw [abs_mul]; have := mul_le_mul (hMq p.1) (hMu p.2) (abs_nonneg _) (by positivity); linarith⟩)
          (hint_aPos (fun p => q p.1 * u p.1) ((hq.comp measurable_fst).mul (hu.comp measurable_fst)) ⟨3 * M ^ 2, fun p => by
            rw [abs_mul]; have := mul_le_mul (hMq p.1) (hMu p.1) (abs_nonneg _) (by positivity); linarith⟩)]
        congr 1; congr 1; ext p; ring
      have h1_flow : ∫ x, ((polarH (wf x)).1 * (B.P h (fun y => (wf y).1) x - (wf x).1) +
            (polarH (wf x)).2 * (B.P h (fun y => (wf y).2) x - (wf x).2)) ∂B.μ =
          ∫ p, fs.aPos p * dot2 (polarH (wf p.1)) (wf p.2 - wf p.1) ∂fs.Λ := by
        rw [integral_add hH1_int hH2_int,
            hc (fun x => (polarH (wf x)).1) (fun y => (wf y).1) (continuous_fst.measurable.comp hH_meas) hH1_bd hwf1_meas hwf1_bd,
            hc (fun x => (polarH (wf x)).2) (fun y => (wf y).2) (continuous_snd.measurable.comp hH_meas) hH2_bd hwf2_meas hwf2_bd,
            ← integral_add
              (hint_aPos (fun p => (polarH (wf p.1)).1 * ((wf p.2).1 - (wf p.1).1))
                (((continuous_fst.measurable.comp hH_meas).comp measurable_fst).mul ((hwf1_meas.comp measurable_snd).sub (hwf1_meas.comp measurable_fst)))
                ⟨6 * M ^ 2, fun p => by
                  rw [abs_mul]
                  have hd : |(wf p.2).1 - (wf p.1).1| ≤ 2 * M := by
                    have := abs_sub (wf p.2).1 (wf p.1).1; linarith [hwf1_bd p.1, hwf1_bd p.2]
                  have := mul_le_mul (hH1_bd p.1) hd (abs_nonneg _) (by positivity)
                  linarith⟩)
              (hint_aPos (fun p => (polarH (wf p.1)).2 * ((wf p.2).2 - (wf p.1).2))
                (((continuous_snd.measurable.comp hH_meas).comp measurable_fst).mul ((hwf2_meas.comp measurable_snd).sub (hwf2_meas.comp measurable_fst)))
                ⟨6 * M ^ 2, fun p => by
                  rw [abs_mul]
                  have hd : |(wf p.2).2 - (wf p.1).2| ≤ 2 * M := by
                    have := abs_sub (wf p.2).2 (wf p.1).2; linarith [hwf2_bd p.1, hwf2_bd p.2]
                  have := mul_le_mul (hH2_bd p.1) hd (abs_nonneg _) (by positivity)
                  linarith⟩)]
        congr 1; ext p; unfold dot2; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      have hswap_H : ∫ p, fs.aNeg p * dot2 (polarH (wf p.2)) (wf p.2 - wf p.1) ∂fs.Λ =
          -(∫ p, fs.aPos p * dot2 (polarH (wf p.1)) (wf p.2 - wf p.1) ∂fs.Λ) := by
        have heq : (fun p : Ω × Ω => fs.aNeg p * dot2 (polarH (wf p.2)) (wf p.2 - wf p.1)) =
            fun p => -(fs.aPos (p.2, p.1) * dot2 (polarH (wf (p.2, p.1).1)) (wf (p.2, p.1).2 - wf (p.2, p.1).1)) := by
          ext p; rw [fs.ha_neg_eq]; unfold dot2; simp only [Prod.fst_sub, Prod.snd_sub]; ring
        rw [heq, integral_neg, fs.ha_swap (fun p => fs.aPos p * dot2 (polarH (wf p.1)) (wf p.2 - wf p.1))
          (hint_aPos (fun p => dot2 (polarH (wf p.1)) (wf p.2 - wf p.1)) hdot1_meas ⟨_, hdot_bd _ (fun p => hH1_bd p.1) (fun p => hH2_bd p.1)⟩)]
      have hInt_L : Integrable (fun p : Ω × Ω =>
          dot2 (fs.aPos p • polarH (wf p.1) - fs.aNeg p • polarH (wf p.2)) (wf p.2 - wf p.1)) fs.Λ := by
        have hpt : (fun p : Ω × Ω => dot2 (fs.aPos p • polarH (wf p.1) - fs.aNeg p • polarH (wf p.2)) (wf p.2 - wf p.1)) =
            fun p => fs.aPos p * dot2 (polarH (wf p.1)) (wf p.2 - wf p.1) -
              fs.aNeg p * dot2 (polarH (wf p.2)) (wf p.2 - wf p.1) := by ext p; unfold dot2; simp; ring
        rw [hpt]
        exact (hint_aPos (fun p => dot2 (polarH (wf p.1)) (wf p.2 - wf p.1)) hdot1_meas ⟨_, hdot_bd _ (fun p => hH1_bd p.1) (fun p => hH2_bd p.1)⟩).sub
          (hint_aNeg (fun p => dot2 (polarH (wf p.2)) (wf p.2 - wf p.1)) hdot2_meas ⟨_, hdot_bd _ (fun p => hH1_bd p.2) (fun p => hH2_bd p.2)⟩)
      have hH_flow : ∫ x, ((polarH (wf x)).1 * (B.P h (fun y => (wf y).1) x - (wf x).1) +
            (polarH (wf x)).2 * (B.P h (fun y => (wf y).2) x - (wf x).2)) ∂B.μ =
          (1 / 2 : ℝ) * ∫ p, dot2 (fs.aPos p • polarH (wf p.1) - fs.aNeg p • polarH (wf p.2))
            (wf p.2 - wf p.1) ∂fs.Λ := by
        have hpt : (fun p : Ω × Ω => dot2 (fs.aPos p • polarH (wf p.1) - fs.aNeg p • polarH (wf p.2)) (wf p.2 - wf p.1)) =
            fun p => fs.aPos p * dot2 (polarH (wf p.1)) (wf p.2 - wf p.1) -
              fs.aNeg p * dot2 (polarH (wf p.2)) (wf p.2 - wf p.1) := by ext p; unfold dot2; simp; ring
        rw [h1_flow, hpt, integral_sub
          (hint_aPos (fun p => dot2 (polarH (wf p.1)) (wf p.2 - wf p.1)) hdot1_meas ⟨_, hdot_bd _ (fun p => hH1_bd p.1) (fun p => hH2_bd p.1)⟩)
          (hint_aNeg (fun p => dot2 (polarH (wf p.2)) (wf p.2 - wf p.1)) hdot2_meas ⟨_, hdot_bd _ (fun p => hH1_bd p.2) (fun p => hH2_bd p.2)⟩), hswap_H]
        ring
      have hgrad_zero : ∫ p, (fs.aPos p - fs.aNeg p) * (polarPhi (wf p.2) - polarPhi (wf p.1)) ∂fs.Λ = 0 := by
        have hpt : (fun p : Ω × Ω => (fs.aPos p - fs.aNeg p) * (polarPhi (wf p.2) - polarPhi (wf p.1))) =
            fun p => (fs.aPos p * polarPhi (wf p.2) - fs.aPos p * polarPhi (wf p.1)) -
              (fs.aNeg p * polarPhi (wf p.2) - fs.aNeg p * polarPhi (wf p.1)) := by ext p; ring
        have hp2 : Integrable (fun p => fs.aPos p * polarPhi (wf p.2)) fs.Λ :=
          hint_aPos (fun p => polarPhi (wf p.2)) (hPhi_meas.comp measurable_snd) ⟨_, fun p => hPhi_bd p.2⟩
        have hp1 : Integrable (fun p => fs.aPos p * polarPhi (wf p.1)) fs.Λ :=
          hint_aPos (fun p => polarPhi (wf p.1)) (hPhi_meas.comp measurable_fst) ⟨_, fun p => hPhi_bd p.1⟩
        have hn2 : Integrable (fun p => fs.aNeg p * polarPhi (wf p.2)) fs.Λ :=
          hint_aNeg (fun p => polarPhi (wf p.2)) (hPhi_meas.comp measurable_snd) ⟨_, fun p => hPhi_bd p.2⟩
        have hn1 : Integrable (fun p => fs.aNeg p * polarPhi (wf p.1)) fs.Λ :=
          hint_aNeg (fun p => polarPhi (wf p.1)) (hPhi_meas.comp measurable_fst) ⟨_, fun p => hPhi_bd p.1⟩
        have hp_sub : Integrable (fun p => fs.aPos p * polarPhi (wf p.2) - fs.aPos p * polarPhi (wf p.1)) fs.Λ := hp2.sub hp1
        have hn_sub : Integrable (fun p => fs.aNeg p * polarPhi (wf p.2) - fs.aNeg p * polarPhi (wf p.1)) fs.Λ := hn2.sub hn1
        rw [hpt, integral_sub hp_sub hn_sub, integral_sub hp2 hp1, integral_sub hn2 hn1]
        have hpos_eq : ∫ p, fs.aPos p * polarPhi (wf p.2) ∂fs.Λ = ∫ p, fs.aPos p * polarPhi (wf p.1) ∂fs.Λ := by
          rw [fs.h_marg_snd (fun x => polarPhi (wf x)) hPhi_meas ⟨_, hPhi_bd⟩,
              fs.h_marg_fst (fun x => polarPhi (wf x)) hPhi_meas ⟨_, hPhi_bd⟩]
        have hneg_eq : ∫ p, fs.aNeg p * polarPhi (wf p.2) ∂fs.Λ = ∫ p, fs.aNeg p * polarPhi (wf p.1) ∂fs.Λ := by
          have h1 : ∫ p, fs.aNeg p * polarPhi (wf p.2) ∂fs.Λ = ∫ p, fs.aPos p * polarPhi (wf p.1) ∂fs.Λ := by
            simp_rw [fs.ha_neg_eq]
            exact fs.ha_swap (fun p => fs.aPos p * polarPhi (wf p.1)) hp1
          have h2 : ∫ p, fs.aNeg p * polarPhi (wf p.1) ∂fs.Λ = ∫ p, fs.aPos p * polarPhi (wf p.2) ∂fs.Λ := by
            simp_rw [fs.ha_neg_eq]
            exact fs.ha_swap (fun p => fs.aPos p * polarPhi (wf p.2)) hp2
          linarith
        linarith
      have hInt_R1 : Integrable (fun p : Ω × Ω =>
          (fs.aPos p - fs.aNeg p) * (polarPhi (wf p.2) - polarPhi (wf p.1))) fs.Λ := by
        have hpt : (fun p : Ω × Ω => (fs.aPos p - fs.aNeg p) * (polarPhi (wf p.2) - polarPhi (wf p.1))) =
            fun p => fs.aPos p * (polarPhi (wf p.2) - polarPhi (wf p.1)) -
              fs.aNeg p * (polarPhi (wf p.2) - polarPhi (wf p.1)) := by ext p; ring
        rw [hpt]
        exact (hint_aPos (fun p => polarPhi (wf p.2) - polarPhi (wf p.1)) ((hPhi_meas.comp measurable_snd).sub (hPhi_meas.comp measurable_fst))
          ⟨8 * M ^ 2, fun p => by have := abs_sub (polarPhi (wf p.2)) (polarPhi (wf p.1)); linarith [hPhi_bd p.1, hPhi_bd p.2]⟩).sub
          (hint_aNeg (fun p => polarPhi (wf p.2) - polarPhi (wf p.1)) ((hPhi_meas.comp measurable_snd).sub (hPhi_meas.comp measurable_fst))
          ⟨8 * M ^ 2, fun p => by have := abs_sub (polarPhi (wf p.2)) (polarPhi (wf p.1)); linarith [hPhi_bd p.1, hPhi_bd p.2]⟩)
      have hInt_R2 : Integrable (fun p : Ω × Ω =>
          ((fs.aPos p + fs.aNeg p) / 2) * normSq2 (wf p.2 - wf p.1)) fs.Λ := by
        have hpt : (fun p : Ω × Ω => ((fs.aPos p + fs.aNeg p) / 2) * normSq2 (wf p.2 - wf p.1)) =
            fun p => fs.aPos p * ((1 / 2 : ℝ) * normSq2 (wf p.2 - wf p.1)) +
              fs.aNeg p * ((1 / 2 : ℝ) * normSq2 (wf p.2 - wf p.1)) := by ext p; ring
        rw [hpt]
        have hm : Measurable (fun p : Ω × Ω => (1 / 2 : ℝ) * normSq2 (wf p.2 - wf p.1)) :=
          measurable_const.mul ((((hwf1_meas.comp measurable_snd).sub (hwf1_meas.comp measurable_fst)).pow_const 2).add
            (((hwf2_meas.comp measurable_snd).sub (hwf2_meas.comp measurable_fst)).pow_const 2))
        have hbd : ∀ p : Ω × Ω, |(1 / 2 : ℝ) * normSq2 (wf p.2 - wf p.1)| ≤ 4 * M ^ 2 := fun p => by
          rw [abs_of_nonneg (by unfold normSq2; positivity)]
          unfold normSq2; simp only [Prod.fst_sub, Prod.snd_sub]
          have hsq1 : ((wf p.2).1 - (wf p.1).1) ^ 2 ≤ (2 * M) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by have := abs_sub (wf p.2).1 (wf p.1).1; linarith [hwf1_bd p.1, hwf1_bd p.2]) 2
          have hsq2 : ((wf p.2).2 - (wf p.1).2) ^ 2 ≤ (2 * M) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by have := abs_sub (wf p.2).2 (wf p.1).2; linarith [hwf2_bd p.1, hwf2_bd p.2]) 2
          linarith
        exact (hint_aPos (fun p => (1 / 2 : ℝ) * normSq2 (wf p.2 - wf p.1)) hm ⟨_, hbd⟩).add
          (hint_aNeg (fun p => (1 / 2 : ℝ) * normSq2 (wf p.2 - wf p.1)) hm ⟨_, hbd⟩)
      have hInt_R3 : Integrable (fun p : Ω × Ω =>
          cConst ^ 2 * (fs.aPos p - fs.aNeg p) * Real.log (fs.aPos p / fs.aNeg p)) fs.Λ :=
        (fs.h_kl_int.const_mul (cConst ^ 2)).congr (Filter.Eventually.of_forall fun p => by ring)
      have hae_ineq : ∀ᵐ p ∂fs.Λ,
          dot2 (fs.aPos p • polarH (wf p.1) - fs.aNeg p • polarH (wf p.2)) (wf p.2 - wf p.1) ≤
          (fs.aPos p - fs.aNeg p) * (polarPhi (wf p.2) - polarPhi (wf p.1)) +
          ((fs.aPos p + fs.aNeg p) / 2) * normSq2 (wf p.2 - wf p.1) +
          cConst ^ 2 * (fs.aPos p - fs.aNeg p) * Real.log (fs.aPos p / fs.aNeg p) := by
        filter_upwards [fs.ha_pos_iff] with p hp
        by_cases hpos : 0 < fs.aPos p
        · exact polar_edge_ineq (wf p.1) (wf p.2) hpos (hp.mp hpos)
        · have ha0 : fs.aPos p = 0 := le_antisymm (not_lt.mp hpos) (fs.haPos_nonneg p)
          have hb0 : fs.aNeg p = 0 := le_antisymm (not_lt.mp (fun h' => hpos (hp.mpr h'))) (fs.haNeg_nonneg p)
          simp [ha0, hb0, dot2]
      have hInt_R12 : Integrable (fun p : Ω × Ω =>
          (fs.aPos p - fs.aNeg p) * (polarPhi (wf p.2) - polarPhi (wf p.1)) +
          ((fs.aPos p + fs.aNeg p) / 2) * normSq2 (wf p.2 - wf p.1)) fs.Λ := hInt_R1.add hInt_R2
      have hInt_R123 : Integrable (fun p : Ω × Ω =>
          (fs.aPos p - fs.aNeg p) * (polarPhi (wf p.2) - polarPhi (wf p.1)) +
          ((fs.aPos p + fs.aNeg p) / 2) * normSq2 (wf p.2 - wf p.1) +
          cConst ^ 2 * (fs.aPos p - fs.aNeg p) * Real.log (fs.aPos p / fs.aNeg p)) fs.Λ := hInt_R12.add hInt_R3
      have hmono := integral_mono_ae hInt_L hInt_R123 hae_ineq
      rw [integral_add hInt_R12 hInt_R3, integral_add hInt_R1 hInt_R2,
          hgrad_zero, zero_add] at hmono
      have hR2_eq : ∫ p, ((fs.aPos p + fs.aNeg p) / 2) * normSq2 (wf p.2 - wf p.1) ∂fs.Λ =
          (1 / 2 : ℝ) * ∫ p, (fs.aPos p + fs.aNeg p) * normSq2 (wf p.2 - wf p.1) ∂fs.Λ := by
        rw [← integral_const_mul]; congr 1; ext p; ring
      have hR3_eq : ∫ p, cConst ^ 2 * (fs.aPos p - fs.aNeg p) * Real.log (fs.aPos p / fs.aNeg p) ∂fs.Λ =
          cConst ^ 2 * ∫ p, (fs.aPos p - fs.aNeg p) * Real.log (fs.aPos p / fs.aNeg p) ∂fs.Λ := by
        rw [← integral_const_mul]; congr 1; ext p; ring
      rw [hR2_eq, hR3_eq] at hmono
      unfold HLw_h Dh
      rw [hH_flow]
      have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 1 / (2 * h))
      have hkl_mul := mul_le_mul_of_nonneg_left fs.h_kl_bound (by positivity : 0 ≤ cConst ^ 2 / h)
      have heq_kl : cConst ^ 2 / h * (h * B.σ) = cConst ^ 2 * B.σ := by field_simp [ne_of_gt hh]
      have hl : 1 / (2 * h) * ∫ p, dot2 (fs.aPos p • polarH (wf p.1) - fs.aNeg p • polarH (wf p.2)) (wf p.2 - wf p.1) ∂fs.Λ =
          1 / h * (1 / 2 * ∫ p, dot2 (fs.aPos p • polarH (wf p.1) - fs.aNeg p • polarH (wf p.2)) (wf p.2 - wf p.1) ∂fs.Λ) := by ring
      have hr : 1 / (2 * h) * (1 / 2 * ∫ p, (fs.aPos p + fs.aNeg p) * normSq2 (wf p.2 - wf p.1) ∂fs.Λ +
            cConst ^ 2 * ∫ p, (fs.aPos p - fs.aNeg p) * Real.log (fs.aPos p / fs.aNeg p) ∂fs.Λ) =
          1 / (4 * h) * ∫ p, (fs.aPos p + fs.aNeg p) * normSq2 (wf p.2 - wf p.1) ∂fs.Λ +
          cConst ^ 2 / h * (1 / 2 * ∫ p, (fs.aPos p - fs.aNeg p) * Real.log (fs.aPos p / fs.aNeg p) ∂fs.Λ) := by ring
      linarith
    -- Piece 2: HLw_ε ≤ Dε via symmetric product measure μ ⊗ μ + polar_edge_ineq_symm
    have hbot_ε : HLw_ε ≤ Dε := by
      have hdot1_prod : Integrable (fun p : Ω × Ω => dot2 (polarH (wf p.1)) (wf p.2 - wf p.1)) (B.μ.prod B.μ) :=
        Integrable.of_bound hdot1_meas.aestronglyMeasurable (12 * M ^ 2)
          (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hdot_bd _ (fun q => hH1_bd q.1) (fun q => hH2_bd q.1) p)
      have hdot2_prod : Integrable (fun p : Ω × Ω => dot2 (polarH (wf p.2)) (wf p.2 - wf p.1)) (B.μ.prod B.μ) :=
        Integrable.of_bound hdot2_meas.aestronglyMeasurable (12 * M ^ 2)
          (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hdot_bd _ (fun q => hH1_bd q.2) (fun q => hH2_bd q.2) p)
      have h1 : ∫ x, ((polarH (wf x)).1 * ((∫ y, (wf y).1 ∂B.μ) - (wf x).1) +
            (polarH (wf x)).2 * ((∫ y, (wf y).2 ∂B.μ) - (wf x).2)) ∂B.μ =
          ∫ p, dot2 (polarH (wf p.1)) (wf p.2 - wf p.1) ∂(B.μ.prod B.μ) := by
        rw [integral_prod _ hdot1_prod]
        congr 1; ext x; unfold dot2; simp only [Prod.fst_sub, Prod.snd_sub]
        rw [integral_add
          ((hint_mu (fun y => (wf y).1 - (wf x).1) (hwf1_meas.sub measurable_const) ⟨2 * M, fun y => by have := abs_sub (wf y).1 (wf x).1; linarith [hwf1_bd y, hwf1_bd x]⟩).const_mul _)
          ((hint_mu (fun y => (wf y).2 - (wf x).2) (hwf2_meas.sub measurable_const) ⟨2 * M, fun y => by have := abs_sub (wf y).2 (wf x).2; linarith [hwf2_bd y, hwf2_bd x]⟩).const_mul _),
          integral_const_mul, integral_const_mul,
          integral_sub (hint_mu (fun y => (wf y).1) hwf1_meas ⟨M, hwf1_bd⟩) (integrable_const _),
          integral_sub (hint_mu (fun y => (wf y).2) hwf2_meas ⟨M, hwf2_bd⟩) (integrable_const _)]
        simp
      have hswap : ∫ p, dot2 (polarH (wf p.2)) (wf p.2 - wf p.1) ∂(B.μ.prod B.μ) =
          -(∫ p, dot2 (polarH (wf p.1)) (wf p.2 - wf p.1) ∂(B.μ.prod B.μ)) := by
        rw [integral_prod_symm _ hdot2_prod, integral_prod _ hdot1_prod, ← integral_neg]
        congr 1; ext x; rw [← integral_neg]; congr 1; ext y; unfold dot2; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      have hpt : (fun p : Ω × Ω => dot2 (polarH (wf p.1) - polarH (wf p.2)) (wf p.2 - wf p.1)) =
          fun p => dot2 (polarH (wf p.1)) (wf p.2 - wf p.1) - dot2 (polarH (wf p.2)) (wf p.2 - wf p.1) := by
        ext p; unfold dot2; simp; ring
      have hsym_eq : ∫ p, dot2 (polarH (wf p.1)) (wf p.2 - wf p.1) ∂(B.μ.prod B.μ) =
          (1 / 2 : ℝ) * ∫ p, dot2 (polarH (wf p.1) - polarH (wf p.2)) (wf p.2 - wf p.1) ∂(B.μ.prod B.μ) := by
        rw [hpt, integral_sub hdot1_prod hdot2_prod, hswap]; ring
      have hmono_sym : ∫ p, dot2 (polarH (wf p.1) - polarH (wf p.2)) (wf p.2 - wf p.1) ∂(B.μ.prod B.μ) ≤
          ∫ p, normSq2 (wf p.2 - wf p.1) ∂(B.μ.prod B.μ) := by
        refine integral_mono (by rw [hpt]; exact hdot1_prod.sub hdot2_prod)
          (Integrable.of_bound
            ((((hwf1_meas.comp measurable_snd).sub (hwf1_meas.comp measurable_fst)).pow_const 2).add
             (((hwf2_meas.comp measurable_snd).sub (hwf2_meas.comp measurable_fst)).pow_const 2)).aestronglyMeasurable
            (8 * M ^ 2) (Filter.Eventually.of_forall fun p => by
              rw [Real.norm_eq_abs, abs_of_nonneg (by unfold normSq2; positivity)]
              unfold normSq2; simp only [Prod.fst_sub, Prod.snd_sub]
              have hsq1 : ((wf p.2).1 - (wf p.1).1) ^ 2 ≤ (2 * M) ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by have := abs_sub (wf p.2).1 (wf p.1).1; linarith [hwf1_bd p.1, hwf1_bd p.2]) 2
              have hsq2 : ((wf p.2).2 - (wf p.1).2) ^ 2 ≤ (2 * M) ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by have := abs_sub (wf p.2).2 (wf p.1).2; linarith [hwf2_bd p.1, hwf2_bd p.2]) 2
              linarith))
          (fun p => polar_edge_ineq_symm (wf p.1) (wf p.2))
      unfold HLw_ε Dε
      rw [h1, hsym_eq]
      have hmul := mul_le_mul_of_nonneg_left hmono_sym (by positivity : 0 ≤ ε / 2)
      linarith
    linarith
  have hDh_nn : 0 ≤ Dh := mul_nonneg (by positivity)
    (integral_nonneg fun p => mul_nonneg (add_nonneg (fs.haPos_nonneg p) (fs.haNeg_nonneg p)) (by unfold normSq2; positivity))
  have hDε_nn : 0 ≤ Dε := mul_nonneg (by positivity) (integral_nonneg fun p => by unfold normSq2; positivity)
  have hR_nn : 0 ≤ R := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ ω * R) hω
  have hbot' : (1 / ω) * HLw ≤ R + (4 / Real.pi ^ 2) * (B.σ / ω) := by
    have hc2 : cConst ^ 2 = 4 / Real.pi ^ 2 := by unfold cConst; ring
    have h1 := mul_le_mul_of_nonneg_left hbot (div_nonneg zero_le_one (le_of_lt hω))
    rw [hDir_eq, hc2] at h1
    have h2 : (1 / ω) * (ω * R + (4 / Real.pi ^ 2) * B.σ) = R + (4 / Real.pi ^ 2) * (B.σ / ω) := by
      field_simp [ne_of_gt hω]
    linarith
  exact ⟨hR_nn, by linarith⟩

/-! ### Part 4: Neumann Resolvent and Laplace Identification for `L_{h,ε}` -/

lemma borel_poissonized_thm1 {Ω : Type*} [MeasurableSpace Ω]
    (B : BorelMarkovProcess Ω) {ω : ℝ} (hω : 0 < ω) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ ω * ∫ t in Set.Ioi (0 : ℝ),
        poissonizedAutocov (borelAutocov B) (B.hSeq n) ε t * Real.cos (ω * t) ∧
    ω * ∫ t in Set.Ioi (0 : ℝ),
        poissonizedAutocov (borelAutocov B) (B.hSeq n) ε t * Real.cos (ω * t) ≤
      (4 / Real.pi ^ 2) * (B.σ / ω) + C0 := by
  have : IsProbabilityMeasure B.μ := B.hμ_prob
  set h := B.hSeq n
  have hh : 0 < h := B.hh_pos n
  set g := borelCentered B
  set c0 : ℝ := ∫ y, B.f y ∂B.μ
  have hg_meas : Measurable g := B.hf_meas.sub measurable_const
  have hc0_abs : |c0| ≤ 1 := by
    have h1 : ‖∫ y, B.f y ∂B.μ‖ ≤ ∫ y, ‖B.f y‖ ∂B.μ := norm_integral_le_integral_norm _
    have h2 : ∫ y, ‖B.f y‖ ∂B.μ ≤ ∫ _y, (1 : ℝ) ∂B.μ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (integrable_const 1) (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using B.hf_bound y)
    simpa [c0, Real.norm_eq_abs] using le_trans h1 h2
  have hg_bound : ∀ x, |g x| ≤ 2 := fun x => by
    calc |B.f x - c0| ≤ |B.f x| + |c0| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (B.hf_bound x) hc0_abs
      _ = 2 := by norm_num
  have hg_mean : ∫ x, g x ∂B.μ = 0 := by
    unfold g borelCentered
    rw [integral_sub (Integrable.of_bound B.hf_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using B.hf_bound x))
      (integrable_const _)]
    simp
  -- Complex Neumann series for w_c = ω (iω - L_{h,ε})^{-1} g
  let α : ℂ := ⟨1 + h * ε, h * ω⟩
  have hα_ge : 1 + h * ε ≤ ‖α‖ := by
    have hre : α.re = 1 + h * ε := rfl
    have := Complex.abs_re_le_norm α
    rw [hre, abs_of_pos (by positivity)] at this
    exact this
  have hα_gt1 : 1 < ‖α‖ := by linarith [mul_pos hh hε]
  have hα_ne : α ≠ 0 := norm_pos_iff.mp (by linarith)
  set q : ℝ := ‖α‖⁻¹
  have hq_nn : 0 ≤ q := inv_nonneg.mpr (by linarith)
  have hq_lt1 : q < 1 := inv_lt_one_of_one_lt₀ hα_gt1
  let coef : ℕ → ℂ := fun k => ((ω * h : ℝ) : ℂ) / α ^ (k + 1)
  have hcoef_norm : ∀ k : ℕ, ‖coef k‖ = ω * h * q ^ (k + 1) := fun k => by
    simp only [coef, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos hω hh), q]
    rw [div_eq_mul_inv, inv_pow]
  have hgeom : Summable (fun k : ℕ => (ω * h * q ^ (k + 1)) * 2) := by
    have h1 := (summable_geometric_of_lt_one hq_nn hq_lt1).mul_left (ω * h * q * 2)
    refine h1.congr fun k => by rw [pow_succ]; ring
  let wc : Ω → ℂ := fun x => ∑' k : ℕ, coef k * ((B.P (k * h) g x : ℝ) : ℂ)
  let wx : Ω → ℝ := fun x => (wc x).re
  let wy : Ω → ℝ := fun x => (wc x).im
  let Wbound : ℝ := ∑' k : ℕ, (ω * h * q ^ (k + 1)) * 2
  have hW_nn : 0 ≤ Wbound := tsum_nonneg fun k => by positivity
  have hwc_summ : ∀ x : Ω, Summable (fun k : ℕ => coef k * ((B.P (k * h) g x : ℝ) : ℂ)) := fun x =>
    Summable.of_norm_bounded hgeom fun k => by
      rw [norm_mul, hcoef_norm, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (B.hP_bound (k * h) (by positivity) g 2 hg_bound x) (by positivity)
  have hwc_bound : ∀ x : Ω, ‖wc x‖ ≤ Wbound := fun x =>
    le_trans (norm_tsum_le_tsum_norm (hwc_summ x).norm) (Summable.tsum_le_tsum (fun k => by
      rw [norm_mul, hcoef_norm, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (B.hP_bound (k * h) (by positivity) g 2 hg_bound x) (by positivity))
      (hwc_summ x).norm hgeom)
  have hwx_bound : ∀ x, |wx x| ≤ Wbound := fun x => le_trans (Complex.abs_re_le_norm _) (hwc_bound x)
  have hwy_bound : ∀ x, |wy x| ≤ Wbound := fun x => le_trans (Complex.abs_im_le_norm _) (hwc_bound x)
  have hwc_meas : Measurable wc := Measurable.tsum fun k =>
    measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (B.hP_meas (k * h) (by positivity) g hg_meas ⟨2, hg_bound⟩))
  have hwx_meas : Measurable wx := Complex.continuous_re.measurable.comp hwc_meas
  have hwy_meas : Measurable wy := Complex.continuous_im.measurable.comp hwc_meas
  -- Mean 0 helper for any bounded-coeff series ∑' k, c k * P(k*h) g
  have hseries_mean : ∀ (c : ℕ → ℝ), (∀ k, |c k| ≤ ω * h * q ^ (k + 1)) →
      ∫ x, (∑' k : ℕ, c k * B.P (k * h) g x) ∂B.μ = 0 := by
    intro c hc
    rw [integral_tsum (f := fun (k : ℕ) (x : Ω) => c k * B.P (k * h) g x) (fun k : ℕ =>
      (measurable_const.mul (B.hP_meas (k * h) (by positivity) g hg_meas ⟨2, hg_bound⟩)).aestronglyMeasurable)]
    · have hzero : ∀ k : ℕ, ∫ x, c k * B.P (k * h) g x ∂B.μ = 0 := fun k => by
        rw [integral_const_mul, B.hP_stat (k * h) (by positivity) g hg_meas ⟨2, hg_bound⟩, hg_mean, mul_zero]
      simp_rw [hzero]
      exact tsum_zero
    · refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun k : ℕ => ENNReal.ofReal ((ω * h * q ^ (k + 1)) * 2)) fun k : ℕ => ?_) ?_)
      · calc ∫⁻ x, ‖c k * B.P (k * h) g x‖ₑ ∂B.μ
            ≤ ∫⁻ _x, ENNReal.ofReal ((ω * h * q ^ (k + 1)) * 2) ∂B.μ := lintegral_mono fun x => by
              rw [← ofReal_norm, Real.norm_eq_abs, abs_mul]
              exact ENNReal.ofReal_le_ofReal (mul_le_mul (hc k)
                (B.hP_bound (k * h) (by positivity) g 2 hg_bound x) (abs_nonneg _) (by positivity))
          _ = ENNReal.ofReal ((ω * h * q ^ (k + 1)) * 2) := by simp
      · rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hgeom]
        exact ENNReal.ofReal_lt_top
  have hre_tsum : wx = fun x => ∑' k : ℕ, (coef k).re * B.P (k * h) g x := by
    ext x; simp only [wx, wc]; rw [Complex.re_tsum (hwc_summ x)]; congr 1; ext k; simp
  have him_tsum : wy = fun x => ∑' k : ℕ, (coef k).im * B.P (k * h) g x := by
    ext x; simp only [wy, wc]; rw [Complex.im_tsum (hwc_summ x)]; congr 1; ext k; simp
  have hwx_mean : ∫ x, wx x ∂B.μ = 0 := by
    rw [hre_tsum]; exact hseries_mean _ (fun k => le_trans (Complex.abs_re_le_norm _) (le_of_eq (hcoef_norm k)))
  have hwy_mean : ∫ x, wy x ∂B.μ = 0 := by
    rw [him_tsum]; exact hseries_mean _ (fun k => le_trans (Complex.abs_im_le_norm _) (le_of_eq (hcoef_norm k)))
  -- P_h commutes with uniformly convergent series
  have hPh_tsum : ∀ (c : ℕ → ℝ), (∀ k, |c k| ≤ ω * h * q ^ (k + 1)) →
      ∀ x : Ω, B.P h (fun y => ∑' k : ℕ, c k * B.P (k * h) g y) x =
        ∑' k : ℕ, c k * B.P ((k + 1 : ℕ) * h) g x := by
    intro c hc x
    have hsum_u : ∀ y, Summable (fun k => c k * B.P (k * h) g y) := fun y =>
      Summable.of_norm_bounded hgeom fun k => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hc k) (B.hP_bound (k * h) (by positivity) g 2 hg_bound y) (abs_nonneg _) (by positivity)
    have hsum_v : Summable (fun k => c k * B.P ((k + 1 : ℕ) * h) g x) :=
      Summable.of_norm_bounded hgeom fun k => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hc k) (B.hP_bound ((k + 1 : ℕ) * h) (by positivity) g 2 hg_bound x) (abs_nonneg _) (by positivity)
    let u : Ω → ℝ := fun y => ∑' k : ℕ, c k * B.P (k * h) g y
    let S : ℕ → Ω → ℝ := fun N y => ∑ k ∈ Finset.range N, c k * B.P (k * h) g y
    have hu_meas : Measurable u := Measurable.tsum fun k =>
      measurable_const.mul (B.hP_meas (k * h) (by positivity) g hg_meas ⟨2, hg_bound⟩)
    have hu_bound : ∀ y, |u y| ≤ Wbound := fun y => by
      have := norm_tsum_le_tsum_norm (hsum_u y).norm
      refine le_trans (by simpa [Real.norm_eq_abs] using this) (Summable.tsum_le_tsum (fun k => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hc k) (B.hP_bound (k * h) (by positivity) g 2 hg_bound y) (abs_nonneg _) (by positivity))
        (hsum_u y).norm hgeom)
    have hPS : ∀ N, B.P h (S N) x = ∑ k ∈ Finset.range N, c k * B.P ((k + 1 : ℕ) * h) g x := by
      intro N
      induction N with
      | zero =>
        have h0 : S 0 = fun _ => 0 := by ext y; simp [S]
        rw [h0, B.hP_const h (le_of_lt hh) 0]; simp
      | succ N ih =>
        have hSN_meas : Measurable (S N) := Finset.measurable_sum _ fun k _ =>
          measurable_const.mul (B.hP_meas (k * h) (by positivity) g hg_meas ⟨2, hg_bound⟩)
        have hSN_bd : ∃ M, ∀ y, |S N y| ≤ M := ⟨Wbound, fun y =>
          le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum fun k _ => by
            rw [abs_mul]; exact mul_le_mul (hc k) (B.hP_bound (k * h) (by positivity) g 2 hg_bound y) (abs_nonneg _) (by positivity))
            (hgeom.sum_le_tsum (Finset.range N) (fun k _ => by positivity)))⟩
        have hterm_meas : Measurable (fun y => c N * B.P (N * h) g y) :=
          measurable_const.mul (B.hP_meas (N * h) (by positivity) g hg_meas ⟨2, hg_bound⟩)
        have hterm_bd : ∃ M, ∀ y, |c N * B.P (N * h) g y| ≤ M := ⟨(ω * h * q ^ (N + 1)) * 2, fun y => by
          rw [abs_mul]; exact mul_le_mul (hc N) (B.hP_bound (N * h) (by positivity) g 2 hg_bound y) (abs_nonneg _) (by positivity)⟩
        have hsplit : S (N + 1) = fun y => S N y + c N * B.P (N * h) g y := by
          ext y; simp [S, Finset.sum_range_succ]
        rw [hsplit, B.hP_linear_add h (le_of_lt hh) _ _ hSN_meas hSN_bd hterm_meas hterm_bd]
        dsimp only []
        rw [ih, B.hP_linear_smul h (le_of_lt hh) (c N) _ (B.hP_meas (N * h) (by positivity) g hg_meas ⟨2, hg_bound⟩) ⟨2, B.hP_bound (N * h) (by positivity) g 2 hg_bound⟩]
        dsimp only []
        rw [← B.hP_add h (le_of_lt hh) (N * h) (by positivity) g hg_meas ⟨2, hg_bound⟩, Finset.sum_range_succ]
        congr 2; congr 1; push_cast; ring
    have htail_tendsto : Tendsto (fun N => ∑' k : ℕ, (ω * h * q ^ (k + N + 1)) * 2) atTop (nhds 0) := by
      have h1 : ∀ N, (∑' k : ℕ, (ω * h * q ^ (k + N + 1)) * 2) = q ^ N * Wbound := fun N => by
        rw [← tsum_mul_left]; congr 1; ext k; rw [show k + N + 1 = N + (k + 1) by omega, pow_add]; ring
      simp_rw [h1]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt1).mul_const Wbound
    have hdiff_tendsto : Tendsto (fun N => B.P h (S N) x) atTop (nhds (B.P h u x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) htail_tendsto
      have hSN_meas : Measurable (S N) := Finset.measurable_sum _ fun k _ =>
        measurable_const.mul (B.hP_meas (k * h) (by positivity) g hg_meas ⟨2, hg_bound⟩)
      have hSN_bd : ∃ M, ∀ y, |S N y| ≤ M := ⟨Wbound, fun y =>
        le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum fun k _ => by
          rw [abs_mul]; exact mul_le_mul (hc k) (B.hP_bound (k * h) (by positivity) g 2 hg_bound y) (abs_nonneg _) (by positivity))
          (hgeom.sum_le_tsum (Finset.range N) (fun k _ => by positivity)))⟩
      have hsub_eq : B.P h (S N) x - B.P h u x = B.P h (fun y => S N y + (-1) * u y) x := by
        rw [B.hP_linear_add h (le_of_lt hh) _ _ hSN_meas hSN_bd (hu_meas.const_mul _)
          ⟨Wbound, fun y => by rw [abs_mul, abs_neg, abs_one, one_mul]; exact hu_bound y⟩,
            B.hP_linear_smul h (le_of_lt hh) (-1) u hu_meas ⟨Wbound, hu_bound⟩]
        dsimp only []; ring
      rw [Real.norm_eq_abs, hsub_eq]
      refine B.hP_bound h (le_of_lt hh) _ (∑' k : ℕ, (ω * h * q ^ (k + N + 1)) * 2) (fun y => ?_) x
      have htail_eq : S N y + (-1) * u y = -(∑' k : ℕ, c (k + N) * B.P ((k + N : ℕ) * h) g y) := by
        have := (hsum_u y).sum_add_tsum_nat_add N
        simp only [u, S] at this ⊢; linarith
      rw [htail_eq, abs_neg]
      have hshift_summ : Summable (fun k => c (k + N) * B.P ((k + N : ℕ) * h) g y) :=
        (hsum_u y).comp_injective (add_left_injective N)
      have hgeom_shift : Summable (fun k => (ω * h * q ^ (k + N + 1)) * 2) :=
        hgeom.comp_injective (add_left_injective N)
      have := norm_tsum_le_tsum_norm hshift_summ.norm
      refine le_trans (by simpa [Real.norm_eq_abs] using this)
        (Summable.tsum_le_tsum (fun k => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hc (k + N)) (B.hP_bound _ (by positivity) g 2 hg_bound y) (abs_nonneg _) (by positivity))
          hshift_summ.norm hgeom_shift)
    have hPS_tendsto : Tendsto (fun N => B.P h (S N) x) atTop (nhds (∑' k : ℕ, c k * B.P ((k + 1 : ℕ) * h) g x)) := by
      simp_rw [hPS]; exact hsum_v.hasSum.tendsto_sum_nat
    exact tendsto_nhds_unique hdiff_tendsto hPS_tendsto
  -- Resolvent equations for shifted wf = (wx, wy - c0)
  let wf : Ω → ℝ × ℝ := fun x => (wx x, wy x - c0)
  have hL_eq : ∀ x : Ω,
      ((B.P h (fun y => (wf y).1) x - (wf x).1) / h + ε * ((∫ y, (wf y).1 ∂B.μ) - (wf x).1) =
        -ω * (wf x).2 - ω * B.f x) ∧
      ((B.P h (fun y => (wf y).2) x - (wf x).2) / h + ε * ((∫ y, (wf y).2 ∂B.μ) - (wf x).2) =
        ω * (wf x).1) := by
    intro x
    have hPh_x : B.P h wx x = ∑' k : ℕ, (coef k).re * B.P ((k + 1 : ℕ) * h) g x := by
      rw [hre_tsum]; exact hPh_tsum _ (fun k => le_trans (Complex.abs_re_le_norm _) (le_of_eq (hcoef_norm k))) x
    have hPh_y : B.P h wy x = ∑' k : ℕ, (coef k).im * B.P ((k + 1 : ℕ) * h) g x := by
      rw [him_tsum]; exact hPh_tsum _ (fun k => le_trans (Complex.abs_im_le_norm _) (le_of_eq (hcoef_norm k))) x
    have htele : α * wc x = ((ω * h : ℝ) : ℂ) * (g x : ℂ) +
        ∑' k : ℕ, coef k * ((B.P ((k + 1 : ℕ) * h) g x : ℝ) : ℂ) := by
      have h1 := ((hwc_summ x).hasSum.mul_left α)
      rw [← hasSum_nat_add_iff' 1] at h1
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, B.hP_zero] at h1
      have hterm0 : α * (coef 0 * (g x : ℂ)) = ((ω * h : ℝ) : ℂ) * (g x : ℂ) := by
        simp only [coef, zero_add, pow_one]; field_simp [hα_ne]
      rw [hterm0] at h1
      have hshift_eq : (fun k : ℕ => α * (coef (k + 1) * ((B.P ((k + 1 : ℕ) * h) g x : ℝ) : ℂ))) =
          fun k : ℕ => coef k * ((B.P ((k + 1 : ℕ) * h) g x : ℝ) : ℂ) := by
        ext k; simp only [coef, pow_succ]; field_simp [hα_ne]
      rw [hshift_eq] at h1
      have := h1.tsum_eq
      linear_combination -this
    have hPh_c : (⟨B.P h wx x, B.P h wy x⟩ : ℂ) =
        ∑' k : ℕ, coef k * ((B.P ((k + 1 : ℕ) * h) g x : ℝ) : ℂ) := by
      have hsumm_shift : Summable (fun k : ℕ => coef k * ((B.P ((k + 1 : ℕ) * h) g x : ℝ) : ℂ)) :=
        Summable.of_norm_bounded hgeom fun k => by
          rw [norm_mul, hcoef_norm, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (B.hP_bound _ (by positivity) g 2 hg_bound x) (by positivity)
      apply Complex.ext
      · simp only [hPh_x, Complex.re_tsum hsumm_shift]; congr 1; ext k; simp
      · simp only [hPh_y, Complex.im_tsum hsumm_shift]; congr 1; ext k; simp
    have hre_tele := congr_arg Complex.re htele
    have him_tele := congr_arg Complex.im htele
    rw [← hPh_c] at hre_tele him_tele
    simp only [α, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre_tele him_tele
    have hPh_wf2 : B.P h (fun y => wy y - c0) x = B.P h wy x - c0 := by
      have : (fun y => wy y - c0) = fun y => wy y + (-c0) := by ext y; ring
      rw [this, B.hP_linear_add h (le_of_lt hh) wy (fun _ => -c0) hwy_meas ⟨Wbound, hwy_bound⟩
        measurable_const ⟨|-c0|, fun _ => le_rfl⟩, B.hP_const h (le_of_lt hh) (-c0)]
      dsimp only []; ring
    have hint_wf2 : ∫ y, (wy y - c0) ∂B.μ = -c0 := by
      rw [integral_sub (Integrable.of_bound hwy_meas.aestronglyMeasurable Wbound
        (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hwy_bound y))
        (integrable_const c0), hwy_mean]
      simp
    simp only [wf, hwx_mean, hPh_wf2, hint_wf2]
    constructor
    · change (B.P h wx x - wx x) / h + ε * (0 - wx x) = -ω * (wy x - c0) - ω * B.f x
      have hg_x : g x = B.f x - c0 := rfl
      rw [hg_x] at hre_tele
      field_simp [ne_of_gt hh]; linarith
    · field_simp [ne_of_gt hh]; linarith
  -- Identify R = ∫ f * wx dμ with ω * ∫_0^∞ poissonizedAutocov (borelAutocov B) h ε t * cos(ω t) dt
  have hR_eq_laplace : ∫ x, B.f x * (wf x).1 ∂B.μ =
      ω * ∫ t in Set.Ioi (0 : ℝ), poissonizedAutocov (borelAutocov B) h ε t * Real.cos (ω * t) := by
    have hR_eq_g : ∫ x, B.f x * wx x ∂B.μ = ∫ x, g x * wx x ∂B.μ := by
      have h1 : ∀ x, g x * wx x = B.f x * wx x - c0 * wx x := fun x => by simp [g, borelCentered]; ring
      simp_rw [h1]
      have hf_wx_int : Integrable (fun x => B.f x * wx x) B.μ :=
        Integrable.of_bound (B.hf_meas.mul hwx_meas).aestronglyMeasurable Wbound (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul]
          calc |B.f x| * |wx x| ≤ 1 * Wbound := mul_le_mul (B.hf_bound x) (hwx_bound x) (abs_nonneg _) zero_le_one
            _ = Wbound := one_mul _)
      have hc0_wx_int : Integrable (fun x => c0 * wx x) B.μ :=
        (Integrable.of_bound hwx_meas.aestronglyMeasurable Wbound (Filter.Eventually.of_forall fun x => by
          simpa [Real.norm_eq_abs] using hwx_bound x)).const_mul c0
      rw [integral_sub hf_wx_int hc0_wx_int, integral_const_mul, hwx_mean, mul_zero, sub_zero]
    change ∫ x, B.f x * wx x ∂B.μ = _
    rw [hR_eq_g]
    have hg_tsum : ∀ x, g x * wx x = ∑' k : ℕ, (coef k).re * (g x * B.P (k * h) g x) := fun x => by
      rw [hre_tsum, ← tsum_mul_left]; congr 1; ext k; ring
    simp_rw [hg_tsum]
    have hgeom4 : Summable (fun k : ℕ => (ω * h * q ^ (k + 1)) * 4) :=
      (hgeom.mul_right 2).congr fun k => by ring
    rw [integral_tsum (f := fun (k : ℕ) (x : Ω) => (coef k).re * (g x * B.P (k * h) g x)) (fun k : ℕ =>
      (measurable_const.mul (hg_meas.mul (B.hP_meas (k * h) (by positivity) g hg_meas ⟨2, hg_bound⟩))).aestronglyMeasurable)]
    swap
    · refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun k : ℕ => ENNReal.ofReal ((ω * h * q ^ (k + 1)) * 4)) fun k : ℕ => ?_) ?_)
      · calc ∫⁻ x, ‖(coef k).re * (g x * B.P (k * h) g x)‖ₑ ∂B.μ
            ≤ ∫⁻ _x, ENNReal.ofReal ((ω * h * q ^ (k + 1)) * 4) ∂B.μ := lintegral_mono fun x => by
              rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_mul]
              have h1 := le_trans (Complex.abs_re_le_norm _) (le_of_eq (hcoef_norm k))
              have h2 : |g x| * |B.P (k * h) g x| ≤ 4 := by
                calc |g x| * |B.P (k * h) g x| ≤ 2 * 2 := mul_le_mul (hg_bound x) (B.hP_bound (k * h) (by positivity) g 2 hg_bound x) (abs_nonneg _) (by norm_num)
                  _ = 4 := by norm_num
              exact ENNReal.ofReal_le_ofReal (mul_le_mul h1 h2 (by positivity) (by positivity))
          _ = ENNReal.ofReal ((ω * h * q ^ (k + 1)) * 4) := by simp
      · rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hgeom4]
        exact ENNReal.ofReal_lt_top
    simp_rw [integral_const_mul]
    have hC_bd4 : ∀ t ≥ 0, |borelAutocov B t| ≤ 4 := fun t ht => by
      unfold borelAutocov
      have h1 := norm_integral_le_integral_norm (f := fun x => g x * B.P t g x) (μ := B.μ)
      have h2 : ∫ x, ‖g x * B.P t g x‖ ∂B.μ ≤ ∫ _x, (4 : ℝ) ∂B.μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) (integrable_const 4)
          (Filter.Eventually.of_forall fun x => by
            dsimp only []
            rw [Real.norm_eq_abs, abs_mul]
            calc |g x| * |B.P t g x| ≤ 2 * 2 := mul_le_mul (hg_bound x) (B.hP_bound t ht g 2 hg_bound x) (abs_nonneg _) (by norm_num)
              _ = 4 := by norm_num)
      simpa [Real.norm_eq_abs] using le_trans h1 h2
    have hpoint_eq : ∀ t : ℝ, poissonizedAutocov (borelAutocov B) h ε t * Real.cos (ω * t) =
        ∑' k : ℕ, Real.exp (-(ε + 1 / h) * t) * ((t / h) ^ k / (k.factorial : ℝ)) *
          Real.cos (ω * t) * borelAutocov B (k * h) := fun t => by
      unfold poissonizedAutocov
      rw [← tsum_mul_left, ← tsum_mul_right]
      congr 1; ext k
      have hexp : Real.exp (-ε * t) * Real.exp (-t / h) = Real.exp (-(ε + 1 / h) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-ε * t) * (Real.exp (-t / h) * ((t / h) ^ k / (k.factorial : ℝ)) * borelAutocov B (k * h)) * Real.cos (ω * t)
          = (Real.exp (-ε * t) * Real.exp (-t / h)) * ((t / h) ^ k / (k.factorial : ℝ)) * Real.cos (ω * t) * borelAutocov B (k * h) := by ring
        _ = _ := by rw [hexp]
    have ha_pos : 0 < ε + 1 / h := by positivity
    have hdom_k : ∀ k : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ),
        ‖Real.exp (-(ε + 1 / h) * t) * ((t / h) ^ k / (k.factorial : ℝ)) * Real.cos (ω * t) *
          borelAutocov B (k * h)‖ₑ ≤ ENNReal.ofReal (4 * (h / (1 + h * ε) ^ (k + 1))) := by
      intro k
      obtain ⟨hcomp_int, hlap⟩ := complex_laplace_monomial ha_pos 0 k
      have hreal_int : ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-(ε + 1 / h) * t) * ((t / h) ^ k / (k.factorial : ℝ)) =
          h / (1 + h * ε) ^ (k + 1) := by
        have hre := congr_arg Complex.re hlap
        have hfun_eq : (fun t : ℝ => (Complex.exp (-((⟨ε + 1 / h, 0⟩ : ℂ) * (t : ℂ))) *
              ((t : ℂ) ^ k / (k.factorial : ℂ))).re) =
            fun t : ℝ => Real.exp (-(ε + 1 / h) * t) * (t ^ k / (k.factorial : ℝ)) := by
          ext t
          have h1 : -((⟨ε + 1 / h, 0⟩ : ℂ) * (t : ℂ)) = ((-(ε + 1 / h) * t : ℝ) : ℂ) := by
            apply Complex.ext
            · simp; ring
            · simp
          rw [h1, ← Complex.ofReal_exp, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
              ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]
        have hre_comm : ∫ t in Set.Ioi (0 : ℝ), (Complex.exp (-((⟨ε + 1 / h, 0⟩ : ℂ) * (t : ℂ))) *
              ((t : ℂ) ^ k / (k.factorial : ℂ))).re =
            (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-((⟨ε + 1 / h, 0⟩ : ℂ) * (t : ℂ))) *
              ((t : ℂ) ^ k / (k.factorial : ℂ))).re :=
          Complex.reCLM.integral_comp_comm hcomp_int
        rw [← hre_comm, hfun_eq] at hre
        have hrhs_re : (1 / (⟨ε + 1 / h, 0⟩ : ℂ) ^ (k + 1)).re = 1 / (ε + 1 / h) ^ (k + 1) := by
          have : (⟨ε + 1 / h, 0⟩ : ℂ) = ((ε + 1 / h : ℝ) : ℂ) := by apply Complex.ext <;> simp
          rw [this, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
        rw [hrhs_re] at hre
        have hdiv_pow : (fun t : ℝ => Real.exp (-(ε + 1 / h) * t) * ((t / h) ^ k / (k.factorial : ℝ))) =
            fun t : ℝ => (1 / h ^ k) * (Real.exp (-(ε + 1 / h) * t) * (t ^ k / (k.factorial : ℝ))) := by
          ext t; rw [div_pow]; ring
        rw [hdiv_pow, integral_const_mul, hre]
        have hεh : ε + 1 / h = (1 + h * ε) / h := by field_simp [ne_of_gt hh]; ring
        rw [hεh, div_pow, pow_succ]
        field_simp [ne_of_gt hh, ne_of_gt (show 0 < 1 + h * ε by positivity)]
        rw [pow_succ]
      have hint_real : IntegrableOn (fun t : ℝ =>
          4 * (Real.exp (-(ε + 1 / h) * t) * ((t / h) ^ k / (k.factorial : ℝ))))
          (Set.Ioi 0) volume := by
        have h1 : IntegrableOn (fun t : ℝ => (Complex.exp (-((⟨ε + 1 / h, 0⟩ : ℂ) * (t : ℂ))) *
              ((t : ℂ) ^ k / (k.factorial : ℂ))).re) (Set.Ioi 0) volume := hcomp_int.re
        have hfun_eq : (fun t : ℝ => (Complex.exp (-((⟨ε + 1 / h, 0⟩ : ℂ) * (t : ℂ))) *
              ((t : ℂ) ^ k / (k.factorial : ℂ))).re) =
            fun t : ℝ => Real.exp (-(ε + 1 / h) * t) * (t ^ k / (k.factorial : ℝ)) := by
          ext t
          have h1' : -((⟨ε + 1 / h, 0⟩ : ℂ) * (t : ℂ)) = ((-(ε + 1 / h) * t : ℝ) : ℂ) := by
            apply Complex.ext
            · simp; ring
            · simp
          rw [h1', ← Complex.ofReal_exp, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
              ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]
        rw [hfun_eq] at h1
        exact (h1.const_mul (4 / h ^ k)).congr (Filter.Eventually.of_forall fun t => by dsimp only []; rw [div_pow]; ring)
      have hle_lint : ∫⁻ t in Set.Ioi (0 : ℝ),
          ‖Real.exp (-(ε + 1 / h) * t) * ((t / h) ^ k / (k.factorial : ℝ)) * Real.cos (ω * t) *
            borelAutocov B (k * h)‖ₑ ≤
          ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (4 * (Real.exp (-(ε + 1 / h) * t) * ((t / h) ^ k / (k.factorial : ℝ)))) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        have htk_nn : 0 ≤ (t / h) ^ k / (k.factorial : ℝ) :=
          div_nonneg (pow_nonneg (div_nonneg (le_of_lt ht) (le_of_lt hh)) _) (Nat.cast_nonneg _)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
            abs_of_pos (Real.exp_pos _), abs_of_nonneg htk_nn]
        have h3 : |Real.cos (ω * t)| * |borelAutocov B (k * h)| ≤ 4 := by
          calc |Real.cos (ω * t)| * |borelAutocov B (k * h)|
              ≤ 1 * 4 := mul_le_mul (Real.abs_cos_le_one _) (hC_bd4 (k * h) (by positivity)) (abs_nonneg _) zero_le_one
            _ = 4 := one_mul 4
        have hm := mul_le_mul_of_nonneg_left h3 (mul_nonneg (le_of_lt (Real.exp_pos (-(ε + 1 / h) * t))) htk_nn)
        linarith
      refine le_trans hle_lint ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hint_real (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have : 0 ≤ (t / h) ^ k / (k.factorial : ℝ) :=
          div_nonneg (pow_nonneg (div_nonneg (le_of_lt ht) (le_of_lt hh)) _) (Nat.cast_nonneg _)
        positivity)]
      rw [integral_const_mul, hreal_int]
    have hrhs_tsum : ∫ t in Set.Ioi (0 : ℝ),
          poissonizedAutocov (borelAutocov B) h ε t * Real.cos (ω * t) =
        ∑' k : ℕ, ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-(ε + 1 / h) * t) * ((t / h) ^ k / (k.factorial : ℝ)) * Real.cos (ω * t) *
            borelAutocov B (k * h) := by
      simp_rw [hpoint_eq]
      rw [integral_tsum (f := fun (k : ℕ) (t : ℝ) =>
        Real.exp (-(ε + 1 / h) * t) * ((t / h) ^ k / (k.factorial : ℝ)) * Real.cos (ω * t) *
          borelAutocov B (k * h))]
      · intro k
        refine ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          ((continuous_id.div_const h).pow k |>.div_const _)).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
          continuous_const).aestronglyMeasurable
      · refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hdom_k) ?_)
        have hgeom_real : Summable (fun k : ℕ => 4 * (h / (1 + h * ε) ^ (k + 1))) := by
          have h1 := (summable_geometric_of_lt_one (by positivity : 0 ≤ (1 + h * ε)⁻¹)
            (inv_lt_one_of_one_lt₀ (by linarith [mul_pos hh hε]))).mul_left (4 * h * (1 + h * ε)⁻¹)
          refine h1.congr fun k => by rw [pow_succ, div_eq_mul_inv, mul_inv, inv_pow]; ring
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hgeom_real]
        exact ENNReal.ofReal_lt_top
    rw [hrhs_tsum, ← tsum_mul_left]
    congr 1; ext k
    rw [integral_mul_const]
    obtain ⟨hcomp_int, hlap⟩ := complex_laplace_monomial ha_pos ω k
    have hre := congr_arg Complex.re hlap
    have hre_comm : ∫ t in Set.Ioi (0 : ℝ), (Complex.exp (-((⟨ε + 1 / h, ω⟩ : ℂ) * (t : ℂ))) *
          ((t : ℂ) ^ k / (k.factorial : ℂ))).re =
        (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-((⟨ε + 1 / h, ω⟩ : ℂ) * (t : ℂ))) *
          ((t : ℂ) ^ k / (k.factorial : ℂ))).re :=
      Complex.reCLM.integral_comp_comm hcomp_int
    rw [← hre_comm] at hre
    have hfun_eq : (fun t : ℝ => (Complex.exp (-((⟨ε + 1 / h, ω⟩ : ℂ) * (t : ℂ))) *
          ((t : ℂ) ^ k / (k.factorial : ℂ))).re) =
        fun t : ℝ => Real.exp (-(ε + 1 / h) * t) * (t ^ k / (k.factorial : ℝ)) * Real.cos (ω * t) := by
      ext t
      have h1 : -((⟨ε + 1 / h, ω⟩ : ℂ) * (t : ℂ)) = ⟨-(ε + 1 / h) * t, -(ω * t)⟩ := by
        apply Complex.ext
        · simp; ring
        · simp
      rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
          h1, Complex.mul_re, Complex.exp_re, Complex.exp_im, Complex.ofReal_re,
          Complex.ofReal_im, Real.cos_neg]; ring
    rw [hfun_eq] at hre
    have hdiv_pow : (fun t : ℝ => Real.exp (-(ε + 1 / h) * t) * ((t / h) ^ k / (k.factorial : ℝ)) * Real.cos (ω * t)) =
        fun t : ℝ => (1 / h ^ k) * (Real.exp (-(ε + 1 / h) * t) * (t ^ k / (k.factorial : ℝ)) * Real.cos (ω * t)) := by
      ext t; rw [div_pow]; ring
    rw [hdiv_pow, integral_const_mul, hre]
    have hα_rel : (⟨ε + 1 / h, ω⟩ : ℂ) = α / (h : ℂ) := by
      apply Complex.ext
      · simp [α, Complex.div_re]; field_simp [ne_of_gt hh]; ring
      · simp [α, Complex.div_im]; field_simp [ne_of_gt hh]
    have hcoef_rel : ((ω * (1 / h ^ k) : ℝ) * (1 / (⟨ε + 1 / h, ω⟩ : ℂ) ^ (k + 1)).re) = (coef k).re := by
      rw [hα_rel, div_pow, one_div_div]
      have hrew : ((h : ℂ) ^ (k + 1) / α ^ (k + 1)) = ((h ^ k : ℝ) : ℂ) * (((h : ℝ) : ℂ) / α ^ (k + 1)) := by
        rw [pow_succ, Complex.ofReal_pow]; ring
      rw [hrew, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hcoef_re : (coef k).re = ω * (((h : ℝ) : ℂ) / α ^ (k + 1)).re := by
        have h1 : coef k = ((ω : ℝ) : ℂ) * (((h : ℝ) : ℂ) / α ^ (k + 1)) := by
          simp only [coef, Complex.ofReal_mul]; ring
        rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hcoef_re]
      field_simp [ne_of_gt hh]
    unfold borelAutocov
    have : ω * (1 / h ^ k * (1 / (⟨ε + 1 / h, ω⟩ : ℂ) ^ (k + 1)).re *
        ∫ x, g x * B.P (k * h) g x ∂B.μ) =
        (ω * (1 / h ^ k) * (1 / (⟨ε + 1 / h, ω⟩ : ℂ) ^ (k + 1)).re) *
        ∫ x, g x * B.P (k * h) g x ∂B.μ := by ring
    rw [this, hcoef_rel]
  rw [← hR_eq_laplace]
  exact borel_step1_from_resolvent B hω n hε wf (Wbound + 1) (by linarith)
    hwx_meas (hwy_meas.sub measurable_const)
    (fun x => by linarith [hwx_bound x])
    (fun x => by calc |wy x - c0| ≤ |wy x| + |c0| := abs_sub _ _
      _ ≤ Wbound + 1 := add_le_add (hwy_bound x) hc0_abs)
    hL_eq

/-! ### Part 5: Finite-Window DCT Passage Helpers -/

private lemma poisson_measurable {C : ℝ → ℝ} (h ε : ℝ) :
    Measurable (poissonizedAutocov C h ε) := by
  unfold poissonizedAutocov
  refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul ?_
  refine Measurable.tsum fun k => ?_
  exact (((Real.continuous_exp.comp (continuous_neg.div_const h)).mul
    ((continuous_id.div_const h).pow k |>.div_const _)).mul continuous_const).measurable

private lemma poisson_interval_tendsto_n {C : ℝ → ℝ} {V : ℝ} (hV : 0 < V)
    (hC_cont : ContinuousOn C (Set.Ici 0)) (hC_bd : ∀ t ≥ 0, |C t| ≤ V)
    {hSeq : ℕ → ℝ} (hh_pos : ∀ n, 0 < hSeq n) (hh_tendsto : Tendsto hSeq atTop (nhds 0))
    {a b shift ε : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hshift : 0 ≤ shift) (hε : 0 < ε)
    {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun n => ∫ t in a..b, g t * poissonizedAutocov C (hSeq n) ε (t + shift))
      atTop (nhds (∫ t in a..b, g t * (Real.exp (-ε * (t + shift)) * C (t + shift)))) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  obtain ⟨Mg, hMg⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hg.continuousOn
  have hMg_nn : 0 ≤ Mg := le_trans (norm_nonneg (g a)) (hMg a ⟨le_rfl, hab⟩)
  refine tendsto_integral_of_dominated_convergence (fun _ => Mg * V) ?_ ?_ ?_ ?_
  · intro n
    exact (hg.measurable.mul ((poisson_measurable (hSeq n) ε).comp (measurable_id.add_const shift))).aestronglyMeasurable
  · exact integrableOn_const (by simp)
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_mem : t ∈ Set.Icc a b := ⟨le_of_lt ht.1, ht.2⟩
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |g t| ≤ Mg := by simpa [Real.norm_eq_abs] using hMg t ht_mem
    have h2 : |poissonizedAutocov C (hSeq n) ε (t + shift)| ≤ V := by
      have hbd := poissonizedAutocov_bound (ε := ε) (t := t + shift) (le_of_lt hV) hC_bd (hh_pos n) (by linarith [ht_mem.1])
      have hexp : Real.exp (-ε * (t + shift)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht_mem.1])
      nlinarith [hV]
    exact mul_le_mul h1 h2 (abs_nonneg _) hMg_nn
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (poissonizedAutocov_tendsto (le_of_lt hV) hC_cont hC_bd hh_pos hh_tendsto
      (by linarith [ht.1])).const_mul (g t)

private lemma poisson_interval_tendsto_eps {C : ℝ → ℝ} {V : ℝ} (hV : 0 < V)
    (hC_cont : ContinuousOn C (Set.Ici 0)) (hC_bd : ∀ t ≥ 0, |C t| ≤ V)
    {a b shift : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hshift : 0 ≤ shift)
    {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun ε : ℝ => ∫ t in a..b, g t * (Real.exp (-ε * (t + shift)) * C (t + shift)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ t in a..b, g t * C (t + shift))) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  obtain ⟨Mg, hMg⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hg.continuousOn
  have hMg_nn : 0 ≤ Mg := le_trans (norm_nonneg (g a)) (hMg a ⟨le_rfl, hab⟩)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => Mg * V) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε _
    have hcont_int : ContinuousOn (fun t => g t * (Real.exp (-ε * (t + shift)) * C (t + shift))) (Set.Icc a b) :=
      hg.continuousOn.mul ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.add continuous_const))).continuousOn.mul
        (hC_cont.comp (continuous_id.add continuous_const).continuousOn fun t ht => by show 0 ≤ t + shift; linarith [ht.1]))
    exact (hcont_int.aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_mem : t ∈ Set.Icc a b := ⟨le_of_lt ht.1, ht.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |g t| ≤ Mg := by simpa [Real.norm_eq_abs] using hMg t ht_mem
    have h2 : Real.exp (-ε * (t + shift)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hε.out, ht_mem.1])
    have h3 : |C (t + shift)| ≤ V := hC_bd _ (by linarith [ht_mem.1])
    have h4 : Real.exp (-ε * (t + shift)) * |C (t + shift)| ≤ V := by nlinarith [Real.exp_pos (-ε * (t + shift))]
    exact mul_le_mul h1 h4 (by positivity) hMg_nn
  · exact integrableOn_const (by simp)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
    have h1 : Tendsto (fun ε : ℝ => Real.exp (-ε * (t + shift))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have : Tendsto (fun ε : ℝ => Real.exp (-ε * (t + shift))) (nhds 0) (nhds (Real.exp (-(0 : ℝ) * (t + shift)))) :=
        (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).continuousAt
      simpa using this.mono_left nhdsWithin_le_nhds
    simpa using (h1.mul_const (C (t + shift))).const_mul (g t)

private lemma poisson_delta_tendsto_n {C : ℝ → ℝ} {V ω : ℝ} (hV : 0 < V) (hω : 0 < ω)
    (hC_cont : ContinuousOn C (Set.Ici 0)) (hC_bd : ∀ t ≥ 0, |C t| ≤ V)
    {hSeq : ℕ → ℝ} (hh_pos : ∀ n, 0 < hSeq n) (hh_tendsto : Tendsto hSeq atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => onePeriodDelta (poissonizedAutocov C (hSeq n) ε) V ω (2 * Real.pi / ω))
      atTop (nhds (onePeriodDelta (fun t => Real.exp (-ε * t) * C t) V ω (2 * Real.pi / ω))) := by
  set T := 2 * Real.pi / ω
  have hT_nn : 0 ≤ T := by positivity
  unfold onePeriodDelta
  apply Tendsto.const_sub; apply Tendsto.const_mul
  simp_rw [intervalIntegral.integral_of_le hT_nn]
  refine tendsto_integral_of_dominated_convergence (fun _ => T * V) ?_ (integrableOn_const (by simp)) ?_ ?_
  · intro n
    have hm2 : Measurable (fun p : ℝ × ℝ => Real.cos (ω * (p.1 - p.2)) *
        poissonizedAutocov C (hSeq n) ε |p.1 - p.2|) :=
      (Real.continuous_cos.measurable.comp (measurable_const.mul (measurable_fst.sub measurable_snd))).mul
        ((poisson_measurable (hSeq n) ε).comp (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)))
    exact (hm2.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc 0 T))).aestronglyMeasurable
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
    have hle := norm_setIntegral_le_of_norm_le_const (s := Set.Ioc 0 T) (hs := measure_Ioc_lt_top (μ := volume))
      (C := V) (f := fun s => Real.cos (ω * (t - s)) * poissonizedAutocov C (hSeq n) ε |t - s|) (fun s _ => by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 := Real.abs_cos_le_one (ω * (t - s))
        have h2 := poissonizedAutocov_bound (ε := ε) (le_of_lt hV) hC_bd (hh_pos n) (abs_nonneg (t - s))
        have hexp : Real.exp (-ε * |t - s|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (t - s)])
        have h2' : |(poissonizedAutocov C (hSeq n) ε |t - s|)| ≤ V := by nlinarith
        exact le_trans (mul_le_mul h1 h2' (abs_nonneg _) zero_le_one) (by linarith))
    simp only [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT_nn] at hle
    rwa [mul_comm] at hle
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
    refine tendsto_integral_of_dominated_convergence (fun _ => V) ?_ (integrableOn_const (by simp)) ?_ ?_
    · intro n
      exact ((Real.continuous_cos.measurable.comp (measurable_const.mul (measurable_const.sub measurable_id))).mul
        ((poisson_measurable (hSeq n) ε).comp (continuous_abs.measurable.comp (measurable_const.sub measurable_id)))).aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := Real.abs_cos_le_one (ω * (t - s))
      have h2 := poissonizedAutocov_bound (ε := ε) (le_of_lt hV) hC_bd (hh_pos n) (abs_nonneg (t - s))
      have hexp : Real.exp (-ε * |t - s|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (t - s)])
      have h2' : |(poissonizedAutocov C (hSeq n) ε |t - s|)| ≤ V := by nlinarith
      exact le_trans (mul_le_mul h1 h2' (abs_nonneg _) zero_le_one) (by linarith)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
      exact (poissonizedAutocov_tendsto (le_of_lt hV) hC_cont hC_bd hh_pos hh_tendsto
        (abs_nonneg (t - s))).const_mul _

private lemma poisson_delta_tendsto_eps {C : ℝ → ℝ} {V ω : ℝ} (hV : 0 < V) (hω : 0 < ω)
    (hC_cont : ContinuousOn C (Set.Ici 0)) (hC_bd : ∀ t ≥ 0, |C t| ≤ V) :
    Tendsto (fun ε : ℝ => onePeriodDelta (fun t => Real.exp (-ε * t) * C t) V ω (2 * Real.pi / ω))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (onePeriodDelta C V ω (2 * Real.pi / ω))) := by
  set T := 2 * Real.pi / ω
  have hT_nn : 0 ≤ T := by positivity
  unfold onePeriodDelta
  apply Tendsto.const_sub; apply Tendsto.const_mul
  simp_rw [intervalIntegral.integral_of_le hT_nn]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => T * V) ?_ ?_ (integrableOn_const (by simp)) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε _
    have hcont_2d : Continuous (fun p : ℝ × ℝ => Real.cos (ω * (p.1 - p.2)) *
        (Real.exp (-ε * |p.1 - p.2|) * C |p.1 - p.2|)) := by
      have h1 : Continuous (fun p : ℝ × ℝ => Real.cos (ω * (p.1 - p.2))) :=
        Real.continuous_cos.comp (continuous_const.mul (continuous_fst.sub continuous_snd))
      have h2 : Continuous (fun p : ℝ × ℝ => Real.exp (-ε * |p.1 - p.2|)) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp (continuous_fst.sub continuous_snd)))
      have h3 : Continuous (fun p : ℝ × ℝ => C |p.1 - p.2|) :=
        hC_cont.comp_continuous (continuous_abs.comp (continuous_fst.sub continuous_snd)) (fun _ => abs_nonneg _)
      exact h1.mul (h2.mul h3)
    exact (hcont_2d.measurable.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc 0 T))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
    have hle := norm_setIntegral_le_of_norm_le_const (s := Set.Ioc 0 T) (hs := measure_Ioc_lt_top (μ := volume))
      (C := V) (f := fun s => Real.cos (ω * (t - s)) * (Real.exp (-ε * |t - s|) * C |t - s|)) (fun s _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h1 := Real.abs_cos_le_one (ω * (t - s))
        have h2 : Real.exp (-ε * |t - s|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hε.out, abs_nonneg (t - s)])
        have h3 := hC_bd |t - s| (abs_nonneg _)
        have h23 : Real.exp (-ε * |t - s|) * |(C |t - s|)| ≤ V := by nlinarith [Real.exp_pos (-ε * |t - s|)]
        exact le_trans (mul_le_mul h1 h23 (by positivity) zero_le_one) (by linarith))
    simp only [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT_nn] at hle
    rwa [mul_comm] at hle
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => V) ?_ ?_ (integrableOn_const (by simp)) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      have hcont_1d : Continuous (fun s : ℝ => Real.cos (ω * (t - s)) *
          (Real.exp (-ε * |t - s|) * C |t - s|)) :=
        (Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
          ((Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp (continuous_const.sub continuous_id)))).mul
            (hC_cont.comp_continuous (continuous_abs.comp (continuous_const.sub continuous_id)) (fun _ => abs_nonneg _)))
      exact hcont_1d.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 := Real.abs_cos_le_one (ω * (t - s))
      have h2 : Real.exp (-ε * |t - s|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hε.out, abs_nonneg (t - s)])
      have h3 := hC_bd |t - s| (abs_nonneg _)
      have h23 : Real.exp (-ε * |t - s|) * |(C |t - s|)| ≤ V := by nlinarith [Real.exp_pos (-ε * |t - s|)]
      exact le_trans (mul_le_mul h1 h23 (by positivity) zero_le_one) (by linarith)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
      have h1 : Tendsto (fun ε : ℝ => Real.exp (-ε * |t - s|)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have : Tendsto (fun ε : ℝ => Real.exp (-ε * |t - s|)) (nhds 0) (nhds (Real.exp (-(0 : ℝ) * |t - s|))) :=
          (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).continuousAt
        simpa using this.mono_left nhdsWithin_le_nhds
      simpa using (h1.mul_const (C |t - s|)).const_mul (Real.cos (ω * (t - s)))

private lemma finite_window_passage_thm2 {C : ℝ → ℝ} {V ω σ : ℝ} {hSeq : ℕ → ℝ}
    (hV : 0 < V) (hω : 0 < ω)
    (hC_cont : ContinuousOn C (Set.Ici 0)) (hC_bd : ∀ t ≥ 0, |C t| ≤ V)
    (hh_pos : ∀ n, 0 < hSeq n) (hh_tendsto : Tendsto hSeq atTop (nhds 0))
    (hη0 : 0 < onePeriodEta C V (2 * Real.pi / ω))
    (hη1 : onePeriodEta C V (2 * Real.pi / ω) < 1)
    (hall : ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε0, ∃ N0 : ℕ, ∀ n ≥ N0,
      clippedWitnessRHS (poissonizedAutocov C (hSeq n) ε) V ω ≤ σ ∧
      simpleWitnessRHS (poissonizedAutocov C (hSeq n) ε) V ω ≤ σ ∧
      improvedWitnessRHS (poissonizedAutocov C (hSeq n) ε) V ω ≤ σ) :
    clippedWitnessRHS C V ω ≤ σ ∧ simpleWitnessRHS C V ω ≤ σ ∧ improvedWitnessRHS C V ω ≤ σ := by
  obtain ⟨ε0, hε0, hall⟩ := hall
  set T := 2 * Real.pi / ω
  have hT_pos : 0 < T := by positivity
  have hη_pass : ∀ ε > 0, Tendsto (fun n => onePeriodEta (poissonizedAutocov C (hSeq n) ε) V T)
      atTop (nhds (onePeriodEta (fun t => Real.exp (-ε * t) * C t) V T)) := fun ε _ =>
    tendsto_const_nhds.sub
      ((poissonizedAutocov_tendsto (le_of_lt hV) hC_cont hC_bd hh_pos hh_tendsto (le_of_lt hT_pos)).div_const V)
  have hη_eps : Tendsto (fun ε : ℝ => onePeriodEta (fun t => Real.exp (-ε * t) * C t) V T)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (onePeriodEta C V T)) := by
    unfold onePeriodEta
    have h1 : Tendsto (fun ε : ℝ => Real.exp (-ε * T)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have : Tendsto (fun ε : ℝ => Real.exp (-ε * T)) (nhds 0) (nhds (Real.exp (-(0 : ℝ) * T))) :=
        (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).continuousAt
      simpa using this.mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.sub ((h1.mul_const (C T)).div_const V)
  have hK0_pass : ∀ ε > 0, Tendsto (fun n => onePeriodK0 (poissonizedAutocov C (hSeq n) ε) V ω T)
      atTop (nhds (onePeriodK0 (fun t => Real.exp (-ε * t) * C t) V ω T)) := fun ε hε => by
    unfold onePeriodK0
    have h1 := poisson_interval_tendsto_n (g := fun t => Real.sin (ω * t))
      hV hC_cont hC_bd hh_pos hh_tendsto le_rfl (le_of_lt hT_pos) le_rfl hε
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    simpa only [add_zero] using h1.const_mul (-(4 / (V * T)))
  have hK0_eps : Tendsto (fun ε : ℝ => onePeriodK0 (fun t => Real.exp (-ε * t) * C t) V ω T)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (onePeriodK0 C V ω T)) := by
    unfold onePeriodK0
    have h1 := poisson_interval_tendsto_eps (g := fun t => Real.sin (ω * t))
      hV hC_cont hC_bd le_rfl (le_of_lt hT_pos) le_rfl
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    simpa only [add_zero] using h1.const_mul (-(4 / (V * T)))
  have hβ_cont : Continuous betaClip :=
    (continuous_const.mul continuous_id |>.div_const _).rpow_const fun _ => Or.inr (by norm_num)
  have hε_bounds : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      clippedWitnessRHS (fun t => Real.exp (-ε * t) * C t) V ω ≤ σ ∧
      simpleWitnessRHS (fun t => Real.exp (-ε * t) * C t) V ω ≤ σ ∧
      improvedWitnessRHS (fun t => Real.exp (-ε * t) * C t) V ω ≤ σ := by
    filter_upwards [hη_eps.eventually (Ioi_mem_nhds hη0), hη_eps.eventually (Iio_mem_nhds hη1),
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually (Iio_mem_nhds hε0),
      self_mem_nhdsWithin] with ε hηε0 hηε1 hε_lt hε_pos
    obtain ⟨N0, hN0⟩ := hall ε ⟨hε_pos, hε_lt⟩
    have hδ_t := poisson_delta_tendsto_n hV hω hC_cont hC_bd hh_pos hh_tendsto hε_pos
    have hη_t := hη_pass ε hε_pos
    have hη_ne : T * onePeriodEta (fun t => Real.exp (-ε * t) * C t) V T ≠ 0 := by positivity
    have hτ_pos : 0 < onePeriodTau (onePeriodEta (fun t => Real.exp (-ε * t) * C t) V T) := by
      unfold onePeriodTau; nlinarith
    have hτ_ne : T * onePeriodTau (onePeriodEta (fun t => Real.exp (-ε * t) * C t) V T) ≠ 0 := by positivity
    have hτ_t : Tendsto (fun n => onePeriodTau (onePeriodEta (poissonizedAutocov C (hSeq n) ε) V T))
        atTop (nhds (onePeriodTau (onePeriodEta (fun t => Real.exp (-ε * t) * C t) V T))) :=
      (hη_t.const_mul 2).sub (hη_t.pow 2)
    have hclip_t : Tendsto (fun n => clippedWitnessRHS (poissonizedAutocov C (hSeq n) ε) V ω)
        atTop (nhds (clippedWitnessRHS (fun t => Real.exp (-ε * t) * C t) V ω)) := by
      unfold clippedWitnessRHS
      refine (tendsto_const_nhds.div (hη_t.const_mul T) hη_ne).mul ?_
      refine (Tendsto.max tendsto_const_nhds ?_).pow 2
      have hδtot := hδ_t.add (hη_t.const_mul 2)
      have hβt := (hβ_cont.tendsto _).comp hδ_t
      have hsqt := (Real.continuous_sqrt.tendsto _).comp hη_t
      exact ((((tendsto_const_nhds (x := (1 : ℝ))).sub hδtot).sub hβt).const_mul (ω * T) |>.sub (hsqt.const_mul 2)).sub hη_t
    have hsimp_t : Tendsto (fun n => simpleWitnessRHS (poissonizedAutocov C (hSeq n) ε) V ω)
        atTop (nhds (simpleWitnessRHS (fun t => Real.exp (-ε * t) * C t) V ω)) := by
      unfold simpleWitnessRHS
      refine ((tendsto_const_nhds.div (hη_t.const_mul T) hη_ne).const_mul _).mul ?_
      refine (Tendsto.max tendsto_const_nhds ?_).pow 2
      have hδtot := hδ_t.add (hη_t.const_mul 2)
      have hsqt := (Real.continuous_sqrt.tendsto _).comp hη_t
      exact (((tendsto_const_nhds (x := (1 : ℝ))).sub hδtot).const_mul (ω * T)).sub (hsqt.const_mul 2)
    have himp_t : Tendsto (fun n => improvedWitnessRHS (poissonizedAutocov C (hSeq n) ε) V ω)
        atTop (nhds (improvedWitnessRHS (fun t => Real.exp (-ε * t) * C t) V ω)) := by
      unfold improvedWitnessRHS
      refine ((tendsto_const_nhds.div (hτ_t.const_mul T) hτ_ne).const_mul _).mul ?_
      refine (Tendsto.max tendsto_const_nhds ?_).pow 2
      exact (((((tendsto_const_nhds (x := (1 : ℝ))).sub hδ_t).sub hτ_t).const_mul (ω * T)).add (hK0_pass ε hε_pos)).sub
        (hτ_t.const_mul (Real.sqrt 2))
    exact ⟨le_of_tendsto hclip_t (eventually_atTop.mpr ⟨N0, fun n hn => (hN0 n hn).1⟩),
           le_of_tendsto hsimp_t (eventually_atTop.mpr ⟨N0, fun n hn => (hN0 n hn).2.1⟩),
           le_of_tendsto himp_t (eventually_atTop.mpr ⟨N0, fun n hn => (hN0 n hn).2.2⟩)⟩
  have hδ_eps := poisson_delta_tendsto_eps hV hω hC_cont hC_bd
  have hη_ne : T * onePeriodEta C V T ≠ 0 := by positivity
  have hτ_pos : 0 < onePeriodTau (onePeriodEta C V T) := by unfold onePeriodTau; nlinarith
  have hτ_ne : T * onePeriodTau (onePeriodEta C V T) ≠ 0 := by positivity
  have hτ_eps : Tendsto (fun ε : ℝ => onePeriodTau (onePeriodEta (fun t => Real.exp (-ε * t) * C t) V T))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (onePeriodTau (onePeriodEta C V T))) :=
    (hη_eps.const_mul 2).sub (hη_eps.pow 2)
  have hclip_eps : Tendsto (fun ε : ℝ => clippedWitnessRHS (fun t => Real.exp (-ε * t) * C t) V ω)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (clippedWitnessRHS C V ω)) := by
    unfold clippedWitnessRHS
    refine (tendsto_const_nhds.div (hη_eps.const_mul T) hη_ne).mul ?_
    refine (Tendsto.max tendsto_const_nhds ?_).pow 2
    have hδtot := hδ_eps.add (hη_eps.const_mul 2)
    have hβt := (hβ_cont.tendsto _).comp hδ_eps
    have hsqt := (Real.continuous_sqrt.tendsto _).comp hη_eps
    exact ((((tendsto_const_nhds (x := (1 : ℝ))).sub hδtot).sub hβt).const_mul (ω * T) |>.sub (hsqt.const_mul 2)).sub hη_eps
  have hsimp_eps : Tendsto (fun ε : ℝ => simpleWitnessRHS (fun t => Real.exp (-ε * t) * C t) V ω)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (simpleWitnessRHS C V ω)) := by
    unfold simpleWitnessRHS
    refine ((tendsto_const_nhds.div (hη_eps.const_mul T) hη_ne).const_mul _).mul ?_
    refine (Tendsto.max tendsto_const_nhds ?_).pow 2
    have hδtot := hδ_eps.add (hη_eps.const_mul 2)
    have hsqt := (Real.continuous_sqrt.tendsto _).comp hη_eps
    exact (((tendsto_const_nhds (x := (1 : ℝ))).sub hδtot).const_mul (ω * T)).sub (hsqt.const_mul 2)
  have himp_eps : Tendsto (fun ε : ℝ => improvedWitnessRHS (fun t => Real.exp (-ε * t) * C t) V ω)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (improvedWitnessRHS C V ω)) := by
    unfold improvedWitnessRHS
    refine ((tendsto_const_nhds.div (hτ_eps.const_mul T) hτ_ne).const_mul _).mul ?_
    refine (Tendsto.max tendsto_const_nhds ?_).pow 2
    exact (((((tendsto_const_nhds (x := (1 : ℝ))).sub hδ_eps).sub hτ_eps).const_mul (ω * T)).add hK0_eps).sub
      (hτ_eps.const_mul (Real.sqrt 2))
  exact ⟨le_of_tendsto hclip_eps (hε_bounds.mono fun _ h => h.1),
         le_of_tendsto hsimp_eps (hε_bounds.mono fun _ h => h.2.1),
         le_of_tendsto himp_eps (hε_bounds.mono fun _ h => h.2.2)⟩

private lemma finite_window_passage_prop31 {C : ℝ → ℝ} {V ω σ : ℝ} {hSeq : ℕ → ℝ}
    (hV : 0 < V) (hω : 0 < ω)
    (hC_cont : ContinuousOn C (Set.Ici 0)) (hC_bd : ∀ t ≥ 0, |C t| ≤ V)
    (hh_pos : ∀ n, 0 < hSeq n) (hh_tendsto : Tendsto hSeq atTop (nhds 0))
    {m : ℕ} (lags : Fin m → ℝ) (hlags : ∀ r, lags r ∈ Set.Icc (0 : ℝ) (Real.pi / ω))
    (hηm0 : 0 < halfWindowEtaMinus C V (Real.pi / ω))
    (hηm2 : halfWindowEtaMinus C V (Real.pi / ω) < 2)
    (hall : ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε0, ∃ N0 : ℕ, ∀ n ≥ N0,
      ∀ u1 u2 : Fin m → ℝ,
        halfWindowWitnessRHS (poissonizedAutocov C (hSeq n) ε) V ω lags u1 u2 ≤ σ)
    (u1 u2 : Fin m → ℝ) :
    halfWindowWitnessRHS C V ω lags u1 u2 ≤ σ := by
  obtain ⟨ε0, hε0, hall⟩ := hall
  set U := Real.pi / ω
  have hU_pos : 0 < U := by positivity
  have hηm_pass : ∀ ε > 0, Tendsto (fun n => halfWindowEtaMinus (poissonizedAutocov C (hSeq n) ε) V U)
      atTop (nhds (halfWindowEtaMinus (fun t => Real.exp (-ε * t) * C t) V U)) := fun ε _ =>
    tendsto_const_nhds.add
      ((poissonizedAutocov_tendsto (le_of_lt hV) hC_cont hC_bd hh_pos hh_tendsto (le_of_lt hU_pos)).div_const V)
  have hηm_eps : Tendsto (fun ε : ℝ => halfWindowEtaMinus (fun t => Real.exp (-ε * t) * C t) V U)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (halfWindowEtaMinus C V U)) := by
    unfold halfWindowEtaMinus
    have h1 : Tendsto (fun ε : ℝ => Real.exp (-ε * U)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have : Tendsto (fun ε : ℝ => Real.exp (-ε * U)) (nhds 0) (nhds (Real.exp (-(0 : ℝ) * U))) :=
        (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).continuousAt
      simpa using this.mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.add ((h1.mul_const (C U)).div_const V)
  have hW_pass : ∀ ε > 0, Tendsto (fun n => halfWindowW (poissonizedAutocov C (hSeq n) ε) V ω lags u1 u2)
      atTop (nhds (halfWindowW (fun t => Real.exp (-ε * t) * C t) V ω lags u1 u2)) := by
    intro ε hε
    unfold halfWindowW
    have hm_t : ∀ r, Tendsto (fun n => halfWindowM (poissonizedAutocov C (hSeq n) ε) V ω U (lags r))
        atTop (nhds (halfWindowM (fun t => Real.exp (-ε * t) * C t) V ω U (lags r))) := fun r =>
      (poisson_interval_tendsto_n hV hC_cont hC_bd hh_pos hh_tendsto le_rfl (le_of_lt hU_pos) (hlags r).1 hε
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).const_mul _
    have hn_t : ∀ r, Tendsto (fun n => halfWindowN (poissonizedAutocov C (hSeq n) ε) V ω U (lags r))
        atTop (nhds (halfWindowN (fun t => Real.exp (-ε * t) * C t) V ω U (lags r))) := fun r =>
      ((poisson_interval_tendsto_n hV hC_cont hC_bd hh_pos hh_tendsto le_rfl (le_of_lt hU_pos) (hlags r).1 hε
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).const_mul _).add
        ((((poissonizedAutocov_tendsto (le_of_lt hV) hC_cont hC_bd hh_pos hh_tendsto (by linarith [(hlags r).1])).add
          (poissonizedAutocov_tendsto (le_of_lt hV) hC_cont hC_bd hh_pos hh_tendsto (hlags r).1)).div_const V).const_mul _)
    have hΓ_t : ∀ r s, Tendsto (fun n => halfWindowGamma (poissonizedAutocov C (hSeq n) ε) V lags r s)
        atTop (nhds (halfWindowGamma (fun t => Real.exp (-ε * t) * C t) V lags r s)) := fun r s =>
      (poissonizedAutocov_tendsto (le_of_lt hV) hC_cont hC_bd hh_pos hh_tendsto (abs_nonneg _)).div_const V
    refine (((((tendsto_finsetSum _ fun r _ => (hm_t r).const_mul (u1 r)).const_mul 2).sub
      (tendsto_finsetSum _ fun r _ => tendsto_finsetSum _ fun s _ => ((hΓ_t r s).const_mul (u1 r)).mul_const (u1 s))).add
      ((tendsto_finsetSum _ fun r _ => (hn_t r).const_mul (u2 r)).const_mul 2)).sub
      (tendsto_finsetSum _ fun r _ => tendsto_finsetSum _ fun s _ => ((hΓ_t r s).const_mul (u2 r)).mul_const (u2 s))).sub
      ((hηm_pass ε hε).const_mul _)
  have hW_eps : Tendsto (fun ε : ℝ => halfWindowW (fun t => Real.exp (-ε * t) * C t) V ω lags u1 u2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (halfWindowW C V ω lags u1 u2)) := by
    unfold halfWindowW
    have hexp_1 : ∀ x : ℝ, Tendsto (fun ε : ℝ => Real.exp (-ε * x)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := fun x => by
      have : Tendsto (fun ε : ℝ => Real.exp (-ε * x)) (nhds 0) (nhds (Real.exp (-(0 : ℝ) * x))) :=
        (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).continuousAt
      simpa using this.mono_left nhdsWithin_le_nhds
    have hm_t : ∀ r, Tendsto (fun ε : ℝ => halfWindowM (fun t => Real.exp (-ε * t) * C t) V ω U (lags r))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (halfWindowM C V ω U (lags r))) := fun r =>
      (poisson_interval_tendsto_eps hV hC_cont hC_bd le_rfl (le_of_lt hU_pos) (hlags r).1
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).const_mul _
    have hn_t : ∀ r, Tendsto (fun ε : ℝ => halfWindowN (fun t => Real.exp (-ε * t) * C t) V ω U (lags r))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (halfWindowN C V ω U (lags r))) := fun r => by
      unfold halfWindowN
      refine ((poisson_interval_tendsto_eps hV hC_cont hC_bd le_rfl (le_of_lt hU_pos) (hlags r).1
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).const_mul _).add ?_
      have h1 : Tendsto (fun ε : ℝ => Real.exp (-ε * (U + lags r)) * C (U + lags r))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (C (U + lags r))) := by
        simpa using (hexp_1 (U + lags r)).mul_const (C (U + lags r))
      have h2 : Tendsto (fun ε : ℝ => Real.exp (-ε * lags r) * C (lags r))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (C (lags r))) := by
        simpa using (hexp_1 (lags r)).mul_const (C (lags r))
      exact ((h1.add h2).div_const V).const_mul _
    have hΓ_t : ∀ r s, Tendsto (fun ε : ℝ => halfWindowGamma (fun t => Real.exp (-ε * t) * C t) V lags r s)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (halfWindowGamma C V lags r s)) := fun r s => by
      unfold halfWindowGamma
      have h1 : Tendsto (fun ε : ℝ => Real.exp (-ε * |lags r - lags s|) * C |lags r - lags s|)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (C |lags r - lags s|)) := by
        simpa using (hexp_1 |lags r - lags s|).mul_const (C |lags r - lags s|)
      exact h1.div_const V
    refine (((((tendsto_finsetSum _ fun r _ => (hm_t r).const_mul (u1 r)).const_mul 2).sub
      (tendsto_finsetSum _ fun r _ => tendsto_finsetSum _ fun s _ => ((hΓ_t r s).const_mul (u1 r)).mul_const (u1 s))).add
      ((tendsto_finsetSum _ fun r _ => (hn_t r).const_mul (u2 r)).const_mul 2)).sub
      (tendsto_finsetSum _ fun r _ => tendsto_finsetSum _ fun s _ => ((hΓ_t r s).const_mul (u2 r)).mul_const (u2 s))).sub
      (hηm_eps.const_mul _)
  have hε_bound : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      halfWindowWitnessRHS (fun t => Real.exp (-ε * t) * C t) V ω lags u1 u2 ≤ σ := by
    filter_upwards [hηm_eps.eventually (Ioi_mem_nhds hηm0), hηm_eps.eventually (Iio_mem_nhds hηm2),
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually (Iio_mem_nhds hε0),
      self_mem_nhdsWithin] with ε h1 h2 h3 hpos
    obtain ⟨N0, hN0⟩ := hall ε ⟨hpos, h3⟩
    have hτm_pos : 0 < onePeriodTau (halfWindowEtaMinus (fun t => Real.exp (-ε * t) * C t) V U) := by
      unfold onePeriodTau; nlinarith
    have hτm_t : Tendsto (fun n => onePeriodTau (halfWindowEtaMinus (poissonizedAutocov C (hSeq n) ε) V U))
        atTop (nhds (onePeriodTau (halfWindowEtaMinus (fun t => Real.exp (-ε * t) * C t) V U))) :=
      ((hηm_pass ε hpos).const_mul 2).sub ((hηm_pass ε hpos).pow 2)
    have hrhs_t : Tendsto (fun n => halfWindowWitnessRHS (poissonizedAutocov C (hSeq n) ε) V ω lags u1 u2)
        atTop (nhds (halfWindowWitnessRHS (fun t => Real.exp (-ε * t) * C t) V ω lags u1 u2)) :=
      ((tendsto_const_nhds.div hτm_t (ne_of_gt hτm_pos)).const_mul _).mul
        ((Tendsto.max tendsto_const_nhds (hW_pass ε hpos)).pow 2)
    exact le_of_tendsto hrhs_t (eventually_atTop.mpr ⟨N0, fun n hn => hN0 n hn u1 u2⟩)
  have hτm_pos : 0 < onePeriodTau (halfWindowEtaMinus C V U) := by unfold onePeriodTau; nlinarith
  have hτm_eps : Tendsto (fun ε : ℝ => onePeriodTau (halfWindowEtaMinus (fun t => Real.exp (-ε * t) * C t) V U))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (onePeriodTau (halfWindowEtaMinus C V U))) :=
    (hηm_eps.const_mul 2).sub (hηm_eps.pow 2)
  have hrhs_eps : Tendsto (fun ε : ℝ => halfWindowWitnessRHS (fun t => Real.exp (-ε * t) * C t) V ω lags u1 u2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (halfWindowWitnessRHS C V ω lags u1 u2)) :=
    ((tendsto_const_nhds.div hτm_eps (ne_of_gt hτm_pos)).const_mul _).mul
      ((Tendsto.max tendsto_const_nhds hW_eps).pow 2)
  exact le_of_tendsto hrhs_eps hε_bound

/-! ### Part 6: Public Statement #15 (`thm_3_borel_poisson_extension`) -/

theorem thm_3_borel_poisson_extension_proof :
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
        ∀ u1 u2 : Fin m → ℝ, halfWindowWitnessRHS C V ω lags u1 u2 ≤ σ)) := by
  refine ⟨fun a b c ha hb hc => log_sum_mono ha hb hc, ?_, ?_⟩
  · intro Ω _ B ω hω
    have : IsProbabilityMeasure B.μ := B.hμ_prob
    have hC_bd : ∀ t ≥ 0, |borelAutocov B t| ≤ 4 := fun t ht => by
      unfold borelAutocov borelCentered
      have hc0_abs : |∫ y, B.f y ∂B.μ| ≤ 1 := by
        have h1 := norm_integral_le_integral_norm (f := B.f) (μ := B.μ)
        have h2 : ∫ y, ‖B.f y‖ ∂B.μ ≤ ∫ _y, (1 : ℝ) ∂B.μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) (integrable_const 1)
            (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using B.hf_bound y)
        simpa [Real.norm_eq_abs] using le_trans h1 h2
      have hg_bd : ∀ x, |B.f x - ∫ y, B.f y ∂B.μ| ≤ 2 := fun x => by
        calc |B.f x - ∫ y, B.f y ∂B.μ| ≤ |B.f x| + |∫ y, B.f y ∂B.μ| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (B.hf_bound x) hc0_abs
          _ = 2 := by norm_num
      have h1 := norm_integral_le_integral_norm
        (f := fun x => (B.f x - ∫ y, B.f y ∂B.μ) * B.P t (fun y => B.f y - ∫ z, B.f z ∂B.μ) x) (μ := B.μ)
      have h2 : ∫ x, ‖(B.f x - ∫ y, B.f y ∂B.μ) * B.P t (fun y => B.f y - ∫ z, B.f z ∂B.μ) x‖ ∂B.μ ≤
          ∫ _x, (4 : ℝ) ∂B.μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) (integrable_const 4)
          (Filter.Eventually.of_forall fun x => by
            dsimp only []
            rw [Real.norm_eq_abs, abs_mul]
            calc |B.f x - ∫ y, B.f y ∂B.μ| * |B.P t (fun y => B.f y - ∫ z, B.f z ∂B.μ) x|
                ≤ 2 * 2 := mul_le_mul (hg_bd x) (B.hP_bound t ht _ 2 hg_bd x) (abs_nonneg _) (by norm_num)
              _ = 4 := by norm_num)
      simpa [Real.norm_eq_abs] using le_trans h1 h2
    have hStep2_both : ∀ ε : ℝ, 0 < ε →
        0 ≤ ω * ∫ t in Set.Ioi (0 : ℝ),
            Real.exp (-ε * t) * borelAutocov B t * Real.cos (ω * t) ∧
        ω * ∫ t in Set.Ioi (0 : ℝ),
            Real.exp (-ε * t) * borelAutocov B t * Real.cos (ω * t) ≤
          (4 / Real.pi ^ 2) * (B.σ / ω) + C0 := by
      intro ε hε
      have hdct : Tendsto (fun n : ℕ => ∫ t in Set.Ioi (0 : ℝ),
            poissonizedAutocov (borelAutocov B) (B.hSeq n) ε t * Real.cos (ω * t))
          atTop (nhds (∫ t in Set.Ioi (0 : ℝ), Real.exp (-ε * t) * borelAutocov B t * Real.cos (ω * t))) := by
        refine tendsto_integral_of_dominated_convergence (fun t => 4 * Real.exp (-ε * t)) ?_ ?_ ?_ ?_
        · intro n
          exact ((poisson_measurable (B.hSeq n) ε).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable
        · exact (integrableOn_exp_mul_Ioi (by linarith : -ε < 0) 0).const_mul 4
        · intro n
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [Real.norm_eq_abs, abs_mul]
          have h1 := poissonizedAutocov_bound (ε := ε) (by norm_num : (0 : ℝ) ≤ 4) hC_bd (B.hh_pos n) (le_of_lt ht)
          have h2 := Real.abs_cos_le_one (ω * t)
          have hm := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          linarith
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact (poissonizedAutocov_tendsto (by norm_num : (0 : ℝ) ≤ 4) B.hC_cont hC_bd B.hh_pos B.hh_tendsto
            (le_of_lt ht)).mul_const (Real.cos (ω * t))
      exact ⟨ge_of_tendsto (hdct.const_mul ω) (Filter.Eventually.of_forall fun n => (borel_poissonized_thm1 B hω n hε).1),
             le_of_tendsto (hdct.const_mul ω) (Filter.Eventually.of_forall fun n => (borel_poissonized_thm1 B hω n hε).2)⟩
    have hStep3 : Filter.limsup
          (fun ε : ℝ => ω * ∫ t in Set.Ioi (0 : ℝ),
            Real.exp (-ε * t) * borelAutocov B t * Real.cos (ω * t))
          (nhdsWithin 0 (Set.Ioi 0)) ≤
        (4 / Real.pi ^ 2) * (B.σ / ω) + C0 := by
      refine Filter.limsup_le_of_le ?_ ?_
      · refine Filter.isCoboundedUnder_le_of_eventually_le (nhdsWithin 0 (Set.Ioi 0)) (x := (0 : ℝ)) ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        exact (hStep2_both ε hε).1
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact (hStep2_both ε hε).2
    have hStep4 : IntegrableOn (borelAutocov B) (Set.Ioi (0 : ℝ)) volume →
        ω * ∫ t in Set.Ioi (0 : ℝ), borelAutocov B t * Real.cos (ω * t) ≤
          (4 / Real.pi ^ 2) * (B.σ / ω) + C0 := by
      intro hint_C
      have hdct : Tendsto (fun ε : ℝ => ∫ t in Set.Ioi (0 : ℝ),
            Real.exp (-ε * t) * borelAutocov B t * Real.cos (ω * t))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (∫ t in Set.Ioi (0 : ℝ), borelAutocov B t * Real.cos (ω * t))) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun t => |borelAutocov B t|) ?_ ?_ ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with ε _
          exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
            hint_C.aestronglyMeasurable).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          have h1 : Real.exp (-ε * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hε.out, ht.out])
          have h2 : |Real.cos (ω * t)| ≤ 1 := Real.abs_cos_le_one _
          have hm1 : Real.exp (-ε * t) * |borelAutocov B t| ≤ 1 * |borelAutocov B t| :=
            mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          have hm2 := mul_le_mul hm1 h2 (abs_nonneg _) (by positivity)
          linarith
        · exact hint_C.abs
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
          have h1 : Tendsto (fun ε : ℝ => Real.exp (-ε * t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
            have : Tendsto (fun ε : ℝ => Real.exp (-ε * t)) (nhds 0) (nhds (Real.exp (-(0 : ℝ) * t))) :=
              (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).continuousAt
            simpa using this.mono_left nhdsWithin_le_nhds
          simpa using (h1.mul_const (borelAutocov B t)).mul_const (Real.cos (ω * t))
      exact le_of_tendsto (hdct.const_mul ω) (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (hStep2_both ε hε).2)
    exact ⟨fun n ε hε => (borel_poissonized_thm1 B hω n hε).2,
           fun ε hε => (hStep2_both ε hε).2, hStep3, hStep4⟩
  · intro C V ω σ hSeq hV hω _ hC_cont hC_bd _ hh_pos hh_tendsto
    exact ⟨fun hη0 hη1 hall => finite_window_passage_thm2 hV hω hC_cont hC_bd hh_pos hh_tendsto hη0 hη1 hall,
           fun lags hlags hηm0 hηm2 hall u1 u2 =>
             finite_window_passage_prop31 hV hω hC_cont hC_bd hh_pos hh_tendsto lags hlags hηm0 hηm2 hall u1 u2⟩

end ClockBounds
