/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ClockBounds.Defs.Core
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Field.Basic

/-!
# Section 6: Equilibrium Scope Examples (Theorem 4)

Formal proofs of the three zero-dissipation equilibrium scope examples from Section 6
of *One Real Signal Reveals the Sharp Thermodynamic Cost of Stochastic Clocks*
1. `thm_4_scope_reset_harmonic_oscillator`: thermally reset classical harmonic oscillator.
2. `thm_4_scope_inertial_langevin_oscillator`: continuous inertial underdamped Langevin oscillator.
3. `thm_4_scope_thermal_reset_qubit`: equilibrium thermal-reset Lindblad qubit.
-/

@[expose] public section

namespace ClockBounds

open scoped BigOperators Matrix FourierTransform
open MeasureTheory Filter

/-! ### Private Helpers: Damped Trigonometric Improper Integrals -/

private lemma hasDerivAt_const_mul_id (c t : ℝ) : HasDerivAt (fun x : ℝ => c * x) c t := by
  have h := (hasDerivAt_id t).const_mul c
  rwa [mul_one] at h

private lemma integrableOn_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Set.Ioi 0) volume := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t => -(Real.exp (-a * t) / a)) (Real.exp (-a * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t => -a * t) (-a) x := hasDerivAt_const_mul_id (-a) x
    have h2 : HasDerivAt (fun t => Real.exp (-a * t)) (Real.exp (-a * x) * (-a)) x :=
      (Real.hasDerivAt_exp _).comp x h1
    have h3 : HasDerivAt (fun t => -(Real.exp (-a * t) / a))
        (-(Real.exp (-a * x) * (-a) / a)) x := (h2.div_const a).neg
    convert h3 using 1
    have ha0 : a ≠ 0 := ne_of_gt ha
    field_simp [ha0]
  have htend : Tendsto (fun t => -(Real.exp (-a * t) / a)) atTop (nhds 0) := by
    have hneg : Tendsto (fun t : ℝ => -a * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_id
    have hexp : Tendsto (fun t : ℝ => Real.exp (-a * t)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hneg
    simpa using (hexp.div_const a).neg
  have hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ Real.exp (-a * x) :=
    fun x _ => le_of_lt (Real.exp_pos _)
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend

private lemma integrableOn_exp_neg_mul_cos_Ioi {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-a * t) * Real.cos (b * t)) (Set.Ioi 0) volume := by
  refine (integrableOn_exp_neg_mul_Ioi ha).mono' ?_ ?_
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-a * t) * |Real.cos (b * t)|
        ≤ Real.exp (-a * t) * 1 := by
          gcongr; exact Real.abs_cos_le_one _
      _ = Real.exp (-a * t) := mul_one _

private lemma integrableOn_exp_neg_mul_sin_Ioi {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-a * t) * Real.sin (b * t)) (Set.Ioi 0) volume := by
  refine (integrableOn_exp_neg_mul_Ioi ha).mono' ?_ ?_
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-a * t) * |Real.sin (b * t)|
        ≤ Real.exp (-a * t) * 1 := by
          gcongr; exact Real.abs_sin_le_one _
      _ = Real.exp (-a * t) := mul_one _

private lemma integral_Ioi_exp_neg_mul_cos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t) * Real.cos (b * t) = a / (a ^ 2 + b ^ 2) := by
  have hd : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  let F : ℝ → ℝ := fun t =>
    Real.exp (-a * t) * (-a * Real.cos (b * t) + b * Real.sin (b * t)) / (a ^ 2 + b ^ 2)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt F (Real.exp (-a * t) * Real.cos (b * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x => Real.exp (-a * x)) (Real.exp (-a * t) * (-a)) t :=
      (Real.hasDerivAt_exp _).comp t (hasDerivAt_const_mul_id (-a) t)
    have h2 : HasDerivAt (fun x => Real.cos (b * x)) (-Real.sin (b * t) * b) t :=
      (Real.hasDerivAt_cos _).comp t (hasDerivAt_const_mul_id b t)
    have h3 : HasDerivAt (fun x => Real.sin (b * x)) (Real.cos (b * t) * b) t :=
      (Real.hasDerivAt_sin _).comp t (hasDerivAt_const_mul_id b t)
    have h4 : HasDerivAt (fun x => -a * Real.cos (b * x) + b * Real.sin (b * x))
        ((-a) * (-Real.sin (b * t) * b) + b * (Real.cos (b * t) * b)) t :=
      (h2.const_mul (-a)).add (h3.const_mul b)
    have h5 := (h1.mul h4).div_const (a ^ 2 + b ^ 2)
    convert h5 using 1
    field_simp [hd]
    ring
  have htend : Tendsto F atTop (nhds 0) := by
    have hneg : Tendsto (fun t : ℝ => -a * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_id
    have hexp : Tendsto (fun t : ℝ => Real.exp (-a * t)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hneg
    have hbound : Tendsto (fun t : ℝ => Real.exp (-a * t) * ((|a| + |b|) / (a ^ 2 + b ^ 2)))
        atTop (nhds 0) := by
      simpa using hexp.mul_const ((|a| + |b|) / (a ^ 2 + b ^ 2))
    refine squeeze_zero_norm (fun t => ?_) hbound
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (by positivity : 0 < a ^ 2 + b ^ 2)]
    rw [mul_div_assoc]
    gcongr
    calc |-a * Real.cos (b * t) + b * Real.sin (b * t)|
        ≤ |-a * Real.cos (b * t)| + |b * Real.sin (b * t)| := abs_add_le _ _
      _ = |a| * |Real.cos (b * t)| + |b| * |Real.sin (b * t)| := by
          rw [abs_mul, abs_neg, abs_mul]
      _ ≤ |a| * 1 + |b| * 1 := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_sin_le_one _
      _ = |a| + |b| := by ring
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_exp_neg_mul_cos_Ioi ha b) htend
  rw [hval]
  simp only [F, mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, mul_one,
    add_zero, one_mul, zero_sub]
  ring

private lemma integral_Ioi_exp_neg_mul_sin {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t) * Real.sin (b * t) = b / (a ^ 2 + b ^ 2) := by
  have hd : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  let F : ℝ → ℝ := fun t =>
    Real.exp (-a * t) * (-a * Real.sin (b * t) - b * Real.cos (b * t)) / (a ^ 2 + b ^ 2)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt F (Real.exp (-a * t) * Real.sin (b * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x => Real.exp (-a * x)) (Real.exp (-a * t) * (-a)) t :=
      (Real.hasDerivAt_exp _).comp t (hasDerivAt_const_mul_id (-a) t)
    have h2 : HasDerivAt (fun x => Real.sin (b * x)) (Real.cos (b * t) * b) t :=
      (Real.hasDerivAt_sin _).comp t (hasDerivAt_const_mul_id b t)
    have h3 : HasDerivAt (fun x => Real.cos (b * x)) (-Real.sin (b * t) * b) t :=
      (Real.hasDerivAt_cos _).comp t (hasDerivAt_const_mul_id b t)
    have h4 : HasDerivAt (fun x => -a * Real.sin (b * x) - b * Real.cos (b * x))
        ((-a) * (Real.cos (b * t) * b) - b * (-Real.sin (b * t) * b)) t :=
      (h2.const_mul (-a)).sub (h3.const_mul b)
    have h5 := (h1.mul h4).div_const (a ^ 2 + b ^ 2)
    convert h5 using 1
    field_simp [hd]
    ring
  have htend : Tendsto F atTop (nhds 0) := by
    have hneg : Tendsto (fun t : ℝ => -a * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_id
    have hexp : Tendsto (fun t : ℝ => Real.exp (-a * t)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hneg
    have hbound : Tendsto (fun t : ℝ => Real.exp (-a * t) * ((|a| + |b|) / (a ^ 2 + b ^ 2)))
        atTop (nhds 0) := by
      simpa using hexp.mul_const ((|a| + |b|) / (a ^ 2 + b ^ 2))
    refine squeeze_zero_norm (fun t => ?_) hbound
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (by positivity : 0 < a ^ 2 + b ^ 2)]
    rw [mul_div_assoc]
    gcongr
    calc |-a * Real.sin (b * t) - b * Real.cos (b * t)|
        ≤ |-a * Real.sin (b * t)| + |b * Real.cos (b * t)| := abs_sub _ _
      _ = |a| * |Real.sin (b * t)| + |b| * |Real.cos (b * t)| := by
          rw [abs_mul, abs_neg, abs_mul]
      _ ≤ |a| * 1 + |b| * 1 := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact Real.abs_cos_le_one _
      _ = |a| + |b| := by ring
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_exp_neg_mul_sin_Ioi ha b) htend
  rw [hval]
  simp only [F, mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, mul_one,
    zero_sub, one_mul]
  ring

private lemma integral_Ioi_exp_neg_mul_cos_mul_cos {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t) * Real.cos (b * t) * Real.cos (c * t) =
      (1 / 2 : ℝ) * (a / (a ^ 2 + (b - c) ^ 2) + a / (a ^ 2 + (b + c) ^ 2)) := by
  have heq : ∀ t : ℝ, Real.exp (-a * t) * Real.cos (b * t) * Real.cos (c * t) =
      (1 / 2 : ℝ) * (Real.exp (-a * t) * Real.cos ((b - c) * t)) +
      (1 / 2 : ℝ) * (Real.exp (-a * t) * Real.cos ((b + c) * t)) := by
    intro t
    have htrig : Real.cos (b * t) * Real.cos (c * t) =
        (Real.cos ((b - c) * t) + Real.cos ((b + c) * t)) / 2 := by
      have h1 := Real.cos_sub (b * t) (c * t)
      have h2 := Real.cos_add (b * t) (c * t)
      have hsub : b * t - c * t = (b - c) * t := by ring
      have hadd : b * t + c * t = (b + c) * t := by ring
      rw [hsub] at h1; rw [hadd] at h2
      linarith
    rw [mul_assoc, htrig]; ring
  simp_rw [heq]
  rw [integral_add ((integrableOn_exp_neg_mul_cos_Ioi ha (b - c)).const_mul _)
        ((integrableOn_exp_neg_mul_cos_Ioi ha (b + c)).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_Ioi_exp_neg_mul_cos ha (b - c),
      integral_Ioi_exp_neg_mul_cos ha (b + c)]
  ring

private lemma integral_Ioi_exp_neg_mul_sin_mul_cos {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t) * Real.sin (b * t) * Real.cos (c * t) =
      (1 / 2 : ℝ) * ((b - c) / (a ^ 2 + (b - c) ^ 2) + (b + c) / (a ^ 2 + (b + c) ^ 2)) := by
  have heq : ∀ t : ℝ, Real.exp (-a * t) * Real.sin (b * t) * Real.cos (c * t) =
      (1 / 2 : ℝ) * (Real.exp (-a * t) * Real.sin ((b - c) * t)) +
      (1 / 2 : ℝ) * (Real.exp (-a * t) * Real.sin ((b + c) * t)) := by
    intro t
    have htrig : Real.sin (b * t) * Real.cos (c * t) =
        (Real.sin ((b - c) * t) + Real.sin ((b + c) * t)) / 2 := by
      have h1 := Real.sin_sub (b * t) (c * t)
      have h2 := Real.sin_add (b * t) (c * t)
      have hsub : b * t - c * t = (b - c) * t := by ring
      have hadd : b * t + c * t = (b + c) * t := by ring
      rw [hsub] at h1; rw [hadd] at h2
      linarith
    rw [mul_assoc, htrig]; ring
  simp_rw [heq]
  rw [integral_add ((integrableOn_exp_neg_mul_sin_Ioi ha (b - c)).const_mul _)
        ((integrableOn_exp_neg_mul_sin_Ioi ha (b + c)).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_Ioi_exp_neg_mul_sin ha (b - c),
      integral_Ioi_exp_neg_mul_sin ha (b + c)]
  ring

private lemma two_mul_integral_exp_cos_sq {ω γ : ℝ} (hγ : 0 < γ) :
    2 * ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-γ * t) * Real.cos (ω * t)) * Real.cos (ω * t) =
      1 / γ + γ / (γ ^ 2 + 4 * ω ^ 2) := by
  rw [integral_Ioi_exp_neg_mul_cos_mul_cos hγ ω ω]
  have hγ0 : γ ≠ 0 := ne_of_gt hγ
  have hsub : ω - ω = 0 := sub_self ω
  have hadd : (ω + ω) ^ 2 = 4 * ω ^ 2 := by ring
  rw [hsub, hadd]
  field_simp [hγ0]
  ring

/-! ### Private Helpers: Generic Clipped One-Period Witness Lower Bound -/

private lemma integral_cos_sq_slice {ω : ℝ} (hω : 0 < ω) (t : ℝ) :
    ∫ s in (0 : ℝ)..(2 * Real.pi / ω), Real.cos (ω * (t - s)) ^ 2 = Real.pi / ω := by
  set T := 2 * Real.pi / ω
  have hω0 : ω ≠ 0 := ne_of_gt hω
  have htrig : ∀ s : ℝ, Real.cos (ω * (t - s)) ^ 2 =
      (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * ω * t - 2 * ω * s) := by
    intro s
    have h2 := Real.cos_two_mul (ω * (t - s))
    have harg : 2 * (ω * (t - s)) = 2 * ω * t - 2 * ω * s := by ring
    rw [harg] at h2
    linarith
  simp_rw [htrig]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun x : ℝ => -(1 / (4 * ω)) * Real.sin (2 * ω * t - 2 * ω * x))
        ((1 / 2 : ℝ) * Real.cos (2 * ω * t - 2 * ω * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ => 2 * ω * t - 2 * ω * x) (-(2 * ω)) s := by
      have ha := (hasDerivAt_const s (2 * ω * t)).sub (hasDerivAt_const_mul_id (2 * ω) s)
      rwa [zero_sub] at ha
    have h2 := ((Real.hasDerivAt_sin (2 * ω * t - 2 * ω * s)).comp s h1).const_mul (-(1 / (4 * ω)))
    have hval : -(1 / (4 * ω)) * (Real.cos (2 * ω * t - 2 * ω * s) * -(2 * ω)) =
        (1 / 2 : ℝ) * Real.cos (2 * ω * t - 2 * ω * s) := by
      field_simp [hω0]; ring
    rwa [hval] at h2
  have hint2 : IntervalIntegrable (fun s => (1 / 2 : ℝ) * Real.cos (2 * ω * t - 2 * ω * s))
      volume 0 T :=
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.sub (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const hint2,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2]
  have hper : 2 * ω * t - 2 * ω * T = (2 * ω * t - 2 * ω * 0) - ((2 : ℤ) : ℝ) * (2 * Real.pi) := by
    simp only [T]; push_cast; field_simp [hω0]; ring
  have hsin : Real.sin (2 * ω * t - 2 * ω * T) = Real.sin (2 * ω * t - 2 * ω * 0) := by
    rw [hper, Real.sin_sub_int_mul_two_pi]
  rw [hsin, sub_self, add_zero]
  simp only [T]
  ring

private lemma abs_onePeriodDelta_le_of_unif_err
    {C : ℝ → ℝ} {V ω M_err : ℝ} (hω : 0 < ω) (hV : 0 < V) (_hM : 0 ≤ M_err)
    (hC_cont : ContinuousOn C (Set.Icc 0 (2 * Real.pi / ω)))
    (herr : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi / ω), |C t / V - Real.cos (ω * t)| ≤ M_err) :
    |onePeriodDelta C V ω (2 * Real.pi / ω)| ≤ 2 * M_err := by
  set T := 2 * Real.pi / ω
  have hT : 0 < T := div_pos (by positivity) hω
  have hV0 : V ≠ 0 := ne_of_gt hV
  have hT0 : T ≠ 0 := ne_of_gt hT
  have hcont_inner : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ContinuousOn (fun s => Real.cos (ω * (t - s)) * C |t - s|) (Set.Icc 0 T) := by
    intro t ht
    refine ContinuousOn.mul ?_ ?_
    · exact (Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
    · refine hC_cont.comp (continuous_abs.comp (continuous_const.sub continuous_id)).continuousOn ?_
      intro s hs
      refine ⟨abs_nonneg _, ?_⟩
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
  have hcont_cos : ∀ t : ℝ,
      ContinuousOn (fun s => Real.cos (ω * (t - s)) ^ 2) (Set.Icc 0 T) := fun t =>
    ((Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub continuous_id))).pow 2).continuousOn
  have hinner_abs : ∀ t ∈ Set.Icc (0 : ℝ) T,
      |(∫ s in (0 : ℝ)..T, Real.cos (ω * (t - s)) ^ 2) -
        (∫ s in (0 : ℝ)..T, Real.cos (ω * (t - s)) * C |t - s|) / V| ≤ M_err * T := by
    intro t ht
    have hi1 : IntervalIntegrable (fun s => Real.cos (ω * (t - s)) ^ 2) volume 0 T :=
      (hcont_cos t).intervalIntegrable_of_Icc hT.le
    have hi2 : IntervalIntegrable (fun s => Real.cos (ω * (t - s)) * (C |t - s| / V)) volume 0 T := by
      have hdiv_cont : ContinuousOn (fun s => Real.cos (ω * (t - s)) * (C |t - s| / V)) (Set.Icc 0 T) := by
        have h := (hcont_inner t ht).div_const V
        exact h.congr (fun s _ => by ring)
      exact hdiv_cont.intervalIntegrable_of_Icc hT.le
    have heq_in : (∫ s in (0 : ℝ)..T, Real.cos (ω * (t - s)) * C |t - s|) / V =
        ∫ s in (0 : ℝ)..T, Real.cos (ω * (t - s)) * (C |t - s| / V) := by
      rw [← intervalIntegral.integral_div]; congr 1; ext s; ring
    rw [heq_in, ← intervalIntegral.integral_sub hi1 hi2]
    calc |∫ s in (0 : ℝ)..T, (Real.cos (ω * (t - s)) ^ 2 - Real.cos (ω * (t - s)) * (C |t - s| / V))|
        = ‖∫ s in (0 : ℝ)..T, (Real.cos (ω * (t - s)) ^ 2 - Real.cos (ω * (t - s)) * (C |t - s| / V))‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ M_err * |T - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs => ?_)
          rw [Set.uIoc_of_le hT.le] at hs
          have hs' : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
          have habs_mem : |t - s| ∈ Set.Icc (0 : ℝ) T := by
            refine ⟨abs_nonneg _, ?_⟩
            rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hs'.1, hs'.2]
          have hcos_abs : Real.cos (ω * |t - s|) = Real.cos (ω * (t - s)) := by
            rcases le_total 0 (t - s) with h | h
            · rw [abs_of_nonneg h]
            · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
          have hd := herr |t - s| habs_mem
          rw [hcos_abs] at hd
          rw [Real.norm_eq_abs]
          have hstep : Real.cos (ω * (t - s)) ^ 2 - Real.cos (ω * (t - s)) * (C |t - s| / V) =
              Real.cos (ω * (t - s)) * (Real.cos (ω * (t - s)) - C |t - s| / V) := by ring
          rw [hstep, abs_mul, abs_sub_comm]
          calc |Real.cos (ω * (t - s))| * |C |t - s| / V - Real.cos (ω * (t - s))|
              ≤ 1 * M_err := by gcongr; exact Real.abs_cos_le_one _
            _ = M_err := one_mul _
      _ = M_err * T := by rw [sub_zero, abs_of_pos hT]
  have houter_cont : ContinuousOn (fun t => ∫ s in (0 : ℝ)..T, Real.cos (ω * (t - s)) * C |t - s|)
      (Set.Icc 0 T) := by
    have hprod_cont : ContinuousOn
        (fun p : ℝ × ℝ => Real.cos (ω * (p.1 - p.2)) * C |p.1 - p.2|)
        (Set.Icc 0 T ×ˢ Set.Icc 0 T) := by
      refine ContinuousOn.mul ?_ ?_
      · exact (Real.continuous_cos.comp
          (continuous_const.mul (continuous_fst.sub continuous_snd))).continuousOn
      · refine hC_cont.comp (continuous_abs.comp (continuous_fst.sub continuous_snd)).continuousOn ?_
        rintro ⟨t, s⟩ ⟨ht, hs⟩
        refine ⟨abs_nonneg _, ?_⟩
        rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
    have hcomp := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hprod_cont
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hcomp (ε / (T + 1)) (by positivity)
    refine ⟨δ, hδpos, fun t' ht' htt' => ?_⟩
    rw [Real.dist_eq, ← intervalIntegral.integral_sub
      ((hcont_inner t' ht').intervalIntegrable_of_Icc hT.le)
      ((hcont_inner t ht).intervalIntegrable_of_Icc hT.le)]
    have hbound : |∫ s in (0 : ℝ)..T,
        (Real.cos (ω * (t' - s)) * C |t' - s| - Real.cos (ω * (t - s)) * C |t - s|)| ≤
        (ε / (T + 1)) * T := by
      calc |∫ s in (0 : ℝ)..T,
              (Real.cos (ω * (t' - s)) * C |t' - s| - Real.cos (ω * (t - s)) * C |t - s|)|
          = ‖∫ s in (0 : ℝ)..T,
              (Real.cos (ω * (t' - s)) * C |t' - s| - Real.cos (ω * (t - s)) * C |t - s|)‖ :=
              (Real.norm_eq_abs _).symm
        _ ≤ (ε / (T + 1)) * |T - 0| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs => ?_)
            rw [Set.uIoc_of_le hT.le] at hs
            have hs' : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
            have hdist : dist (t', s) (t, s) < δ := by
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
              exact htt'
            have hlt := hδ (t', s) ⟨ht', hs'⟩ (t, s) ⟨ht, hs'⟩ hdist
            rw [Real.dist_eq] at hlt
            exact hlt.le
        _ = (ε / (T + 1)) * T := by rw [sub_zero, abs_of_pos hT]
    have hlt2 : (ε / (T + 1)) * T < ε := by
      have h1 : T / (T + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      calc (ε / (T + 1)) * T = ε * (T / (T + 1)) := by ring
        _ < ε * 1 := mul_lt_mul_of_pos_left h1 hε
        _ = ε := mul_one ε
    exact lt_of_le_of_lt hbound hlt2
  have houter_cos_eq : (fun t => ∫ s in (0 : ℝ)..T, Real.cos (ω * (t - s)) ^ 2) = fun _ => T / 2 := by
    ext t; rw [integral_cos_sq_slice hω t]; simp only [T]; ring
  have houter_cos_int : IntervalIntegrable
      (fun t => ∫ s in (0 : ℝ)..T, Real.cos (ω * (t - s)) ^ 2) volume 0 T := by
    rw [houter_cos_eq]; exact intervalIntegrable_const
  have houter_C_int : IntervalIntegrable
      (fun t => (∫ s in (0 : ℝ)..T, Real.cos (ω * (t - s)) * C |t - s|) / V) volume 0 T :=
    (houter_cont.div_const V).intervalIntegrable_of_Icc hT.le
  have hcos_double : (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, Real.cos (ω * (t - s)) ^ 2) = T ^ 2 / 2 := by
    rw [houter_cos_eq, intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
  have hdouble_abs :
      |T ^ 2 / 2 - (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, Real.cos (ω * (t - s)) * C |t - s|) / V| ≤
      M_err * T ^ 2 := by
    rw [← hcos_double]
    have hdiv_out :
        (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, Real.cos (ω * (t - s)) * C |t - s|) / V =
        ∫ t in (0 : ℝ)..T, (∫ s in (0 : ℝ)..T, Real.cos (ω * (t - s)) * C |t - s|) / V := by
      rw [← intervalIntegral.integral_div]
    rw [hdiv_out, ← intervalIntegral.integral_sub houter_cos_int houter_C_int]
    calc |∫ t in (0 : ℝ)..T,
            ((∫ s in (0 : ℝ)..T, Real.cos (ω * (t - s)) ^ 2) -
              (∫ s in (0 : ℝ)..T, Real.cos (ω * (t - s)) * C |t - s|) / V)|
        = ‖∫ t in (0 : ℝ)..T,
            ((∫ s in (0 : ℝ)..T, Real.cos (ω * (t - s)) ^ 2) -
              (∫ s in (0 : ℝ)..T, Real.cos (ω * (t - s)) * C |t - s|) / V)‖ :=
            (Real.norm_eq_abs _).symm
      _ ≤ (M_err * T) * |T - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => ?_)
          rw [Set.uIoc_of_le hT.le] at ht
          rw [Real.norm_eq_abs]
          exact hinner_abs t ⟨ht.1.le, ht.2⟩
      _ = M_err * T ^ 2 := by rw [sub_zero, abs_of_pos hT]; ring
  unfold onePeriodDelta
  have hrew : 1 - 2 / (V * T ^ 2) *
      (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, Real.cos (ω * (t - s)) * C |t - s|) =
      (2 / T ^ 2) * (T ^ 2 / 2 -
        (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, Real.cos (ω * (t - s)) * C |t - s|) / V) := by
    field_simp [hV0, hT0]
  rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 2 / T ^ 2)]
  calc (2 / T ^ 2) * |T ^ 2 / 2 -
          (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, Real.cos (ω * (t - s)) * C |t - s|) / V|
      ≤ (2 / T ^ 2) * (M_err * T ^ 2) := by gcongr
    _ = 2 * M_err := by field_simp [hT0]

private lemma rpow_le_rpow_of_abs_le {x B p : ℝ} (_hB : 0 ≤ B) (hp : 0 ≤ p) (hx : |x| ≤ B) :
    x ^ p ≤ B ^ p := by
  rcases le_or_gt 0 x with hx0 | hx0
  · exact Real.rpow_le_rpow hx0 (le_trans (le_abs_self x) hx) hp
  · rw [Real.rpow_def_of_neg hx0]
    have hneg_pos : 0 < -x := neg_pos.mpr hx0
    have hneg_le : -x ≤ B := by
      have := abs_of_neg hx0; linarith
    have hlog : Real.log x = Real.log (-x) := (Real.log_neg_eq_log x).symm
    have hexp_eq : Real.exp (Real.log (-x) * p) = (-x) ^ p := (Real.rpow_def_of_pos hneg_pos p).symm
    rw [hlog, hexp_eq]
    calc (-x) ^ p * Real.cos (p * Real.pi)
        ≤ (-x) ^ p * 1 := by
          gcongr
          exact Real.cos_le_one _
      _ = (-x) ^ p := mul_one _
      _ ≤ B ^ p := Real.rpow_le_rpow hneg_pos.le hneg_le hp

private lemma clippedWitnessRHS_lower_of_small_params
    {C : ℝ → ℝ} {V ω η_hi δ_hi : ℝ} (hω : 0 < ω) (hV : 0 < V)
    (hη_pos : 0 < onePeriodEta C V (2 * Real.pi / ω))
    (hη_le : onePeriodEta C V (2 * Real.pi / ω) ≤ η_hi)
    (hδ_abs : |onePeriodDelta C V ω (2 * Real.pi / ω)| ≤ δ_hi)
    (hη_hi_pos : 0 < η_hi)
    (hδ_hi_nonneg : 0 ≤ δ_hi)
    (hsmall : 2 * Real.pi * (δ_hi + 2 * η_hi + betaClip δ_hi) + 2 * Real.sqrt η_hi + η_hi ≤
      Real.pi) :
    Real.pi * ω * V / η_hi ≤ clippedWitnessRHS C V ω := by
  unfold clippedWitnessRHS
  set T := 2 * Real.pi / ω
  set η := onePeriodEta C V T
  set δ := onePeriodDelta C V ω T
  have hT : 0 < T := div_pos (by positivity) hω
  have hωT : ω * T = 2 * Real.pi := by simp only [T]; field_simp [ne_of_gt hω]
  have hbeta_le : betaClip δ ≤ betaClip δ_hi := by
    unfold betaClip
    refine rpow_le_rpow_of_abs_le (by positivity) (by norm_num) ?_
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15),
      abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < 32 * Real.sqrt 2)]
    gcongr
  have hδ_le : δ ≤ δ_hi := le_trans (le_abs_self δ) hδ_abs
  have hsqrt_le : Real.sqrt η ≤ Real.sqrt η_hi := Real.sqrt_le_sqrt hη_le
  have harg : Real.pi ≤ ω * T * (1 - (δ + 2 * η) - betaClip δ) - 2 * Real.sqrt η - η := by
    rw [hωT]
    have h1 : 2 * Real.pi * (δ + 2 * η + betaClip δ) ≤
        2 * Real.pi * (δ_hi + 2 * η_hi + betaClip δ_hi) := by
      gcongr
    linarith
  have hmax : Real.pi ≤ max 0 (ω * T * (1 - (δ + 2 * η) - betaClip δ) - 2 * Real.sqrt η - η) :=
    le_trans harg (le_max_right _ _)
  have hpref : 2 * V / (T * η_hi) ≤ 2 * V / (T * η) := by
    gcongr
  have hsq : Real.pi ^ 2 ≤
      (max 0 (ω * T * (1 - (δ + 2 * η) - betaClip δ) - 2 * Real.sqrt η - η)) ^ 2 := by
    nlinarith [Real.pi_pos]
  calc Real.pi * ω * V / η_hi
      = (2 * V / (T * η_hi)) * Real.pi ^ 2 := by
        simp only [T]; field_simp [ne_of_gt hω, ne_of_gt hη_hi_pos, ne_of_gt Real.pi_pos]
    _ ≤ (2 * V / (T * η)) *
        (max 0 (ω * T * (1 - (δ + 2 * η) - betaClip δ) - 2 * Real.sqrt η - η)) ^ 2 := by
        gcongr

private lemma tendsto_id_nhdsGT_zero :
    Tendsto (fun x : ℝ => x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := nhds (0 : ℝ)))

private lemma tendsto_clippedWitnessRHS_dampedCosine
    {V ω : ℝ} (hV : 0 < V) (hω : 0 < ω) :
    Tendsto (fun γ : ℝ => clippedWitnessRHS (fun t => V * Real.exp (-γ * t) * Real.cos (ω * t)) V ω)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  set T := 2 * Real.pi / ω
  have hT : 0 < T := div_pos (by positivity) hω
  have hω0 : ω ≠ 0 := ne_of_gt hω
  have hV0 : V ≠ 0 := ne_of_gt hV
  have hsmall_tend : Tendsto (fun γ : ℝ =>
      2 * Real.pi * (2 * (γ * T) + 2 * (γ * T) + betaClip (2 * (γ * T))) +
        2 * Real.sqrt (γ * T) + γ * T) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hγT : Tendsto (fun γ : ℝ => γ * T) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using tendsto_id_nhdsGT_zero.mul_const T
    have hbeta : Tendsto (fun γ : ℝ => betaClip (2 * (γ * T)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      unfold betaClip
      have harg : Tendsto (fun γ : ℝ => 15 * Real.pi * (2 * (γ * T)) / (32 * Real.sqrt 2))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using ((hγT.const_mul 2).const_mul (15 * Real.pi)).div_const (32 * Real.sqrt 2)
      have hrp : ContinuousAt (fun x : ℝ => x ^ ((2 : ℝ) / 5)) 0 :=
        Real.continuousAt_rpow_const 0 ((2 : ℝ) / 5) (Or.inr (by norm_num))
      have hcomp := hrp.tendsto.comp harg
      rw [Real.zero_rpow (by norm_num : ((2 : ℝ) / 5) ≠ 0)] at hcomp
      exact hcomp
    have hsqrt : Tendsto (fun γ : ℝ => Real.sqrt (γ * T)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hcomp := (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp hγT
      rw [Real.sqrt_zero] at hcomp
      exact hcomp
    have hsum : Tendsto (fun γ : ℝ =>
        2 * Real.pi * (2 * (γ * T) + 2 * (γ * T) + betaClip (2 * (γ * T))) +
          2 * Real.sqrt (γ * T) + γ * T) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (2 * Real.pi * (2 * 0 + 2 * 0 + 0) + 2 * 0 + 0)) := by
      exact ((((hγT.const_mul 2).add (hγT.const_mul 2)).add hbeta).const_mul (2 * Real.pi)).add
        (hsqrt.const_mul 2) |>.add hγT
    simpa using hsum
  have hev_small : ∀ᶠ γ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      2 * Real.pi * (2 * (γ * T) + 2 * (γ * T) + betaClip (2 * (γ * T))) +
        2 * Real.sqrt (γ * T) + γ * T ≤ Real.pi :=
    hsmall_tend.eventually (ge_mem_nhds Real.pi_pos)
  have hev_pos : ∀ᶠ γ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < γ :=
    eventually_nhdsWithin_of_forall (fun _ h => h)
  have hdiv_top : Tendsto (fun γ : ℝ => Real.pi * ω * V / (γ * T))
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have hrew : (fun γ : ℝ => Real.pi * ω * V / (γ * T)) =
        fun γ => (Real.pi * ω * V / T) * γ⁻¹ := by
      ext γ; ring
    rw [hrew]
    exact Tendsto.const_mul_atTop (by positivity) tendsto_inv_nhdsGT_zero
  refine tendsto_atTop_mono' _ ?_ hdiv_top
  filter_upwards [hev_small, hev_pos] with γ hsm hγ
  have hC_cont : ContinuousOn (fun t => V * Real.exp (-γ * t) * Real.cos (ω * t)) (Set.Icc 0 T) :=
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn
  have hcosT : Real.cos (ω * T) = 1 := by
    have : ω * T = 2 * Real.pi := by simp only [T]; field_simp [hω0]
    rw [this, Real.cos_two_pi]
  have hη_eq : onePeriodEta (fun t => V * Real.exp (-γ * t) * Real.cos (ω * t)) V T =
      1 - Real.exp (-γ * T) := by
    unfold onePeriodEta
    dsimp only
    rw [hcosT, mul_one, mul_div_cancel_left₀ _ hV0]
  have hη_pos : 0 < onePeriodEta (fun t => V * Real.exp (-γ * t) * Real.cos (ω * t)) V T := by
    rw [hη_eq]
    have : Real.exp (-γ * T) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have hη_le : onePeriodEta (fun t => V * Real.exp (-γ * t) * Real.cos (ω * t)) V T ≤ γ * T := by
    rw [hη_eq]
    have := Real.add_one_le_exp (-γ * T)
    linarith
  have hδ_abs : |onePeriodDelta (fun t => V * Real.exp (-γ * t) * Real.cos (ω * t)) V ω T| ≤
      2 * (γ * T) := by
    refine abs_onePeriodDelta_le_of_unif_err hω hV (by positivity) hC_cont (fun t ht => ?_)
    rw [mul_assoc, mul_div_cancel_left₀ _ hV0]
    have hfac : Real.exp (-γ * t) * Real.cos (ω * t) - Real.cos (ω * t) =
        -(1 - Real.exp (-γ * t)) * Real.cos (ω * t) := by ring
    rw [hfac, abs_mul, abs_neg]
    have hle1 : Real.exp (-γ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    rw [abs_of_nonneg (by linarith)]
    have h1 : 1 - Real.exp (-γ * t) ≤ γ * t := by
      have := Real.add_one_le_exp (-γ * t); linarith
    have h2 : γ * t ≤ γ * T := by nlinarith [ht.2]
    calc (1 - Real.exp (-γ * t)) * |Real.cos (ω * t)|
        ≤ (γ * T) * 1 := by gcongr; linarith; exact Real.abs_cos_le_one _
      _ = γ * T := mul_one _
  exact clippedWitnessRHS_lower_of_small_params hω hV hη_pos hη_le hδ_abs (by positivity)
    (by positivity) hsm

/-! ### Private Helpers: Fourier Representation & Odd-Power Positivity for Inertial Oscillator -/

private noncomputable def inertialDensity (ω γ ν : ℝ) : ℝ :=
  4 * γ * (γ ^ 2 + ω ^ 2) /
    ((γ ^ 2 + (ω - 2 * Real.pi * ν) ^ 2) * (γ ^ 2 + (ω + 2 * Real.pi * ν) ^ 2))

private lemma inertialDensity_pos {ω γ : ℝ} (hγ : 0 < γ) (ν : ℝ) :
    0 < inertialDensity ω γ ν := by
  unfold inertialDensity
  positivity

private lemma integrable_inertialDensity {ω γ : ℝ} (hγ : 0 < γ) :
    Integrable (inertialDensity ω γ) volume := by
  have h1 : Integrable (fun ν : ℝ => (1 + ν ^ 2)⁻¹) volume := integrable_inv_one_add_sq
  refine (h1.const_mul (4 * γ * (γ ^ 2 + ω ^ 2) /
      (γ ^ 2 * min (γ ^ 2 / 2) (Real.pi ^ 2)))).mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    unfold inertialDensity
    refine continuous_const.div ?_ (fun ν => by positivity)
    exact (continuous_const.add ((continuous_const.sub (continuous_const.mul continuous_id)).pow 2)).mul
      (continuous_const.add ((continuous_const.add (continuous_const.mul continuous_id)).pow 2))
  · filter_upwards with ν
    rw [Real.norm_eq_abs, abs_of_pos (inertialDensity_pos hγ ν)]
    unfold inertialDensity
    set c := min (γ ^ 2 / 2) (Real.pi ^ 2)
    have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
    have hsum_sq : (ω - 2 * Real.pi * ν) ^ 2 + (ω + 2 * Real.pi * ν) ^ 2 =
        2 * ω ^ 2 + 8 * Real.pi ^ 2 * ν ^ 2 := by ring
    have hmax_sq : 4 * Real.pi ^ 2 * ν ^ 2 ≤
        max ((ω - 2 * Real.pi * ν) ^ 2) ((ω + 2 * Real.pi * ν) ^ 2) := by
      have h1' : 8 * Real.pi ^ 2 * ν ^ 2 ≤
          (ω - 2 * Real.pi * ν) ^ 2 + (ω + 2 * Real.pi * ν) ^ 2 := by
        nlinarith
      rcases le_total ((ω - 2 * Real.pi * ν) ^ 2) ((ω + 2 * Real.pi * ν) ^ 2) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    have hdenom : γ ^ 2 * c * (1 + ν ^ 2) ≤
        (γ ^ 2 + (ω - 2 * Real.pi * ν) ^ 2) * (γ ^ 2 + (ω + 2 * Real.pi * ν) ^ 2) := by
      have hc1 : c ≤ γ ^ 2 / 2 := min_le_left _ _
      have hc2 : c ≤ Real.pi ^ 2 := min_le_right _ _
      rcases le_total ((ω - 2 * Real.pi * ν) ^ 2) ((ω + 2 * Real.pi * ν) ^ 2) with h | h
      · have hbig : 4 * Real.pi ^ 2 * ν ^ 2 ≤ (ω + 2 * Real.pi * ν) ^ 2 := by
          rwa [max_eq_right h] at hmax_sq
        have hfac1 : γ ^ 2 ≤ γ ^ 2 + (ω - 2 * Real.pi * ν) ^ 2 := by nlinarith
        have hfac2 : c * (1 + ν ^ 2) ≤ γ ^ 2 + (ω + 2 * Real.pi * ν) ^ 2 := by nlinarith
        calc γ ^ 2 * c * (1 + ν ^ 2) = γ ^ 2 * (c * (1 + ν ^ 2)) := by ring
          _ ≤ (γ ^ 2 + (ω - 2 * Real.pi * ν) ^ 2) * (γ ^ 2 + (ω + 2 * Real.pi * ν) ^ 2) :=
              mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
      · have hbig : 4 * Real.pi ^ 2 * ν ^ 2 ≤ (ω - 2 * Real.pi * ν) ^ 2 := by
          rwa [max_eq_left h] at hmax_sq
        have hfac1 : c * (1 + ν ^ 2) ≤ γ ^ 2 + (ω - 2 * Real.pi * ν) ^ 2 := by nlinarith
        have hfac2 : γ ^ 2 ≤ γ ^ 2 + (ω + 2 * Real.pi * ν) ^ 2 := by nlinarith
        calc γ ^ 2 * c * (1 + ν ^ 2) = (c * (1 + ν ^ 2)) * γ ^ 2 := by ring
          _ ≤ (γ ^ 2 + (ω - 2 * Real.pi * ν) ^ 2) * (γ ^ 2 + (ω + 2 * Real.pi * ν) ^ 2) :=
              mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
    rw [← div_eq_mul_inv, div_div]
    gcongr

private lemma inertialCorr_abs_le {ω γ t : ℝ} (hω : 0 < ω) (hγ : 0 < γ) :
    |inertialCorr ω γ t| ≤ (1 + γ / ω) * Real.exp (-γ * t) := by
  unfold inertialCorr
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-γ * t) * |Real.cos (ω * t) + γ / ω * Real.sin (ω * t)|
      ≤ Real.exp (-γ * t) * (|Real.cos (ω * t)| + |γ / ω * Real.sin (ω * t)|) := by
        gcongr; exact abs_add_le _ _
    _ ≤ Real.exp (-γ * t) * (1 + γ / ω * 1) := by
        gcongr
        · exact Real.abs_cos_le_one _
        · rw [abs_mul, abs_of_pos (div_pos hγ hω)]
          gcongr; exact Real.abs_sin_le_one _
    _ = (1 + γ / ω) * Real.exp (-γ * t) := by ring

private lemma two_mul_integral_inertialCorr_cos {ω γ : ℝ} (hω : 0 < ω) (hγ : 0 < γ) (b : ℝ) :
    2 * ∫ t in Set.Ioi (0 : ℝ), inertialCorr ω γ t * Real.cos (b * t) =
      4 * γ * (γ ^ 2 + ω ^ 2) / ((γ ^ 2 + (ω - b) ^ 2) * (γ ^ 2 + (ω + b) ^ 2)) := by
  have heq : ∀ t : ℝ, inertialCorr ω γ t * Real.cos (b * t) =
      Real.exp (-γ * t) * Real.cos (ω * t) * Real.cos (b * t) +
      (γ / ω) * (Real.exp (-γ * t) * Real.sin (ω * t) * Real.cos (b * t)) := by
    intro t; unfold inertialCorr; ring
  simp_rw [heq]
  have hi1 : IntegrableOn (fun t => Real.exp (-γ * t) * Real.cos (ω * t) * Real.cos (b * t))
      (Set.Ioi 0) volume := by
    refine (integrableOn_exp_neg_mul_Ioi hγ).mono' ?_ ?_
    · exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-γ * t) * |Real.cos (ω * t)| * |Real.cos (b * t)|
          ≤ Real.exp (-γ * t) * 1 * 1 := by
            gcongr; exact Real.abs_cos_le_one _; exact Real.abs_cos_le_one _
        _ = Real.exp (-γ * t) := by ring
  have hi2 : IntegrableOn (fun t => Real.exp (-γ * t) * Real.sin (ω * t) * Real.cos (b * t))
      (Set.Ioi 0) volume := by
    refine (integrableOn_exp_neg_mul_Ioi hγ).mono' ?_ ?_
    · exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-γ * t) * |Real.sin (ω * t)| * |Real.cos (b * t)|
          ≤ Real.exp (-γ * t) * 1 * 1 := by
            gcongr; exact Real.abs_sin_le_one _; exact Real.abs_cos_le_one _
        _ = Real.exp (-γ * t) := by ring
  rw [integral_add hi1 (hi2.const_mul (γ / ω)), integral_const_mul,
    integral_Ioi_exp_neg_mul_cos_mul_cos hγ ω b,
    integral_Ioi_exp_neg_mul_sin_mul_cos hγ ω b]
  have hd1 : γ ^ 2 + (ω - b) ^ 2 ≠ 0 := by positivity
  have hd2 : γ ^ 2 + (ω + b) ^ 2 ≠ 0 := by positivity
  have hω0 : ω ≠ 0 := ne_of_gt hω
  field_simp [hd1, hd2, hω0]
  ring

private lemma inertialCorr_eq_integral_density {ω γ : ℝ} (hω : 0 < ω) (hγ : 0 < γ) :
    ∀ t : ℝ, 0 ≤ t →
      inertialCorr ω γ t = ∫ ν : ℝ, inertialDensity ω γ ν * Real.cos (2 * Real.pi * ν * t) := by
  let f : ℝ → ℂ := fun t => ((inertialCorr ω γ |t| : ℝ) : ℂ)
  have hf_cont : Continuous f := by
    refine Complex.continuous_ofReal.comp ?_
    unfold inertialCorr
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
      ((Real.continuous_cos.comp (continuous_const.mul continuous_abs)).add
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_abs))))
  have hexp_abs_int : Integrable (fun t : ℝ => Real.exp (-γ * |t|)) volume := by
    have hpos : IntegrableOn (fun t : ℝ => Real.exp (-γ * |t|)) (Set.Ioi 0) volume :=
      (integrableOn_exp_neg_mul_Ioi hγ).congr_fun
        (fun t ht => by rw [abs_of_pos ht]) measurableSet_Ioi
    have hneg : IntegrableOn (fun t : ℝ => Real.exp (-γ * |t|)) (Set.Iic 0) volume := by
      have hsub := hpos.comp_neg
      have hset_eq : -Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
        ext x; simp
      rw [hset_eq] at hsub
      have h2 : IntegrableOn (fun t : ℝ => Real.exp (-γ * |t|)) (Set.Iio 0) volume :=
        hsub.congr_fun (fun t _ => by dsimp only; rw [abs_neg]) measurableSet_Iio
      have hdiff : (Set.Iic (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.Iio (0 : ℝ) := Iio_ae_eq_Iic.symm
      exact h2.congr_set_ae hdiff
    have hunion : (Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) = Set.univ := Set.Iic_union_Ioi
    rw [← integrableOn_univ, ← hunion]
    exact hneg.union hpos
  have hf_int : Integrable f volume := by
    refine (hexp_abs_int.const_mul (1 + γ / ω)).mono' hf_cont.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact inertialCorr_abs_le hω hγ
  have hF_eq : ∀ ν : ℝ, (𝓕 f ν) = ((inertialDensity ω γ ν : ℝ) : ℂ) := by
    intro ν
    have hdef : 𝓕 f ν = ∫ t : ℝ, Real.fourierChar (-(t * ν)) • f t := by
      simp only [FourierTransform.fourier, VectorFourier.fourierIntegral, innerₗ_apply_apply,
        RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hdef]
    have hpt : ∀ t : ℝ, Real.fourierChar (-(t * ν)) • f t =
        ((Real.cos (2 * Real.pi * ν * t) * inertialCorr ω γ |t| : ℝ) : ℂ) +
        ((-(Real.sin (2 * Real.pi * ν * t) * inertialCorr ω γ |t|) : ℝ) : ℂ) * Complex.I := by
      intro t
      rw [Circle.smul_def, Real.fourierChar_apply]
      simp only [f, smul_eq_mul]
      rw [show (↑(2 * Real.pi * -(t * ν)) : ℂ) = (-(2 * Real.pi * ν * t) : ℝ) by push_cast; ring]
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    simp_rw [hpt]
    have hre_int : Integrable (fun t : ℝ => Real.cos (2 * Real.pi * ν * t) * inertialCorr ω γ |t|)
        volume := by
      refine (hexp_abs_int.const_mul (1 + γ / ω)).mono' ?_ ?_
      · exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
          (Complex.continuous_re.comp hf_cont)).aestronglyMeasurable
      · filter_upwards with t
        rw [Real.norm_eq_abs, abs_mul]
        calc |Real.cos (2 * Real.pi * ν * t)| * |(inertialCorr ω γ |t|)|
            ≤ 1 * ((1 + γ / ω) * Real.exp (-γ * |t|)) :=
              mul_le_mul (Real.abs_cos_le_one _) (inertialCorr_abs_le hω hγ) (abs_nonneg _) zero_le_one
          _ = (1 + γ / ω) * Real.exp (-γ * |t|) := one_mul _
    have him_int : Integrable (fun t : ℝ => -(Real.sin (2 * Real.pi * ν * t) * inertialCorr ω γ |t|))
        volume := by
      refine (hexp_abs_int.const_mul (1 + γ / ω)).mono' ?_ ?_
      · exact (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
          (Complex.continuous_re.comp hf_cont)).neg).aestronglyMeasurable
      · filter_upwards with t
        rw [Real.norm_eq_abs, abs_neg, abs_mul]
        calc |Real.sin (2 * Real.pi * ν * t)| * |(inertialCorr ω γ |t|)|
            ≤ 1 * ((1 + γ / ω) * Real.exp (-γ * |t|)) :=
              mul_le_mul (Real.abs_sin_le_one _) (inertialCorr_abs_le hω hγ) (abs_nonneg _) zero_le_one
          _ = (1 + γ / ω) * Real.exp (-γ * |t|) := one_mul _
    have hreC : Integrable (fun t : ℝ => ((Real.cos (2 * Real.pi * ν * t) * inertialCorr ω γ |t| : ℝ) : ℂ)) volume :=
      hre_int.ofReal
    have himC : Integrable (fun t : ℝ => ((-(Real.sin (2 * Real.pi * ν * t) * inertialCorr ω γ |t|) : ℝ) : ℂ) * Complex.I) volume :=
      him_int.ofReal.mul_const Complex.I
    have hre_eq := Complex.ofRealCLM.integral_comp_comm hre_int
    have him_eq := Complex.ofRealCLM.integral_comp_comm him_int
    simp only [Complex.ofRealCLM_apply] at hre_eq him_eq
    rw [integral_add hreC himC, integral_mul_const, hre_eq, him_eq]
    have him_zero : ∫ t : ℝ, -(Real.sin (2 * Real.pi * ν * t) * inertialCorr ω γ |t|) = 0 := by
      have hsplit0 : ∫ t : ℝ, -(Real.sin (2 * Real.pi * ν * t) * inertialCorr ω γ |t|) =
          (∫ t in Set.Iic (0 : ℝ), -(Real.sin (2 * Real.pi * ν * t) * inertialCorr ω γ |t|)) +
          (∫ t in Set.Ioi (0 : ℝ), -(Real.sin (2 * Real.pi * ν * t) * inertialCorr ω γ |t|)) := by
        rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          him_int.integrableOn him_int.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
      have hcomp0 := integral_comp_neg_Ioi (c := (0 : ℝ))
        (f := fun t : ℝ => -(Real.sin (2 * Real.pi * ν * t) * inertialCorr ω γ |t|))
      simp only [neg_zero] at hcomp0
      rw [hsplit0, ← hcomp0]
      have hneg_eq : (∫ t in Set.Ioi (0 : ℝ), -(Real.sin (2 * Real.pi * ν * (-t)) * inertialCorr ω γ |(-t)|)) =
          -(∫ t in Set.Ioi (0 : ℝ), -(Real.sin (2 * Real.pi * ν * t) * inertialCorr ω γ |t|)) := by
        rw [← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
        rw [mul_neg, Real.sin_neg, abs_neg]; ring
      rw [hneg_eq, neg_add_cancel]
    have hre_val : ∫ t : ℝ, Real.cos (2 * Real.pi * ν * t) * inertialCorr ω γ |t| =
        inertialDensity ω γ ν := by
      have hsplit : ∫ t : ℝ, Real.cos (2 * Real.pi * ν * t) * inertialCorr ω γ |t| =
          (∫ t in Set.Iic (0 : ℝ), Real.cos (2 * Real.pi * ν * t) * inertialCorr ω γ |t|) +
          (∫ t in Set.Ioi (0 : ℝ), Real.cos (2 * Real.pi * ν * t) * inertialCorr ω γ |t|) := by
        rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          hre_int.integrableOn hre_int.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
      have hleft : ∫ t in Set.Iic (0 : ℝ), Real.cos (2 * Real.pi * ν * t) * inertialCorr ω γ |t| =
          ∫ t in Set.Ioi (0 : ℝ), Real.cos (2 * Real.pi * ν * t) * inertialCorr ω γ |t| := by
        have hcomp := integral_comp_neg_Ioi (c := (0 : ℝ))
          (f := fun t : ℝ => Real.cos (2 * Real.pi * ν * t) * inertialCorr ω γ |t|)
        simp only [neg_zero] at hcomp
        rw [← hcomp]
        refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
        rw [mul_neg, Real.cos_neg, abs_neg]
      rw [hsplit, hleft, ← two_mul]
      have hcongr : ∫ t in Set.Ioi (0 : ℝ), Real.cos (2 * Real.pi * ν * t) * inertialCorr ω γ |t| =
          ∫ t in Set.Ioi (0 : ℝ), inertialCorr ω γ t * Real.cos ((2 * Real.pi * ν) * t) := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
        rw [abs_of_pos ht, mul_comm]
      rw [hcongr, two_mul_integral_inertialCorr_cos hω hγ (2 * Real.pi * ν)]
      rfl
    rw [him_zero, hre_val]
    simp
  have hFf_int : Integrable (𝓕 f) volume := by
    have : 𝓕 f = fun ν => ((inertialDensity ω γ ν : ℝ) : ℂ) := funext hF_eq
    rw [this]
    exact (integrable_inertialDensity hγ).ofReal
  have hinv := hf_cont.fourierInv_fourier_eq hf_int hFf_int
  intro t ht
  have ht_eq := congrArg (fun g : ℝ → ℂ => (g t).re) hinv
  have hLHS : (f t).re = inertialCorr ω γ t := by
    simp only [f, Complex.ofReal_re, abs_of_nonneg ht]
  rw [hLHS] at ht_eq
  rw [← ht_eq]
  have hdef2 : 𝓕⁻ (𝓕 f) t = ∫ ν : ℝ, Real.fourierChar (ν * t) • 𝓕 f ν := by
    simp only [FourierTransformInv.fourierInv, VectorFourier.fourierIntegral,
      LinearMap.neg_apply, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, neg_neg, mul_comm]
  rw [hdef2]
  have h_re_int : (∫ ν : ℝ, Real.fourierChar (ν * t) • 𝓕 f ν).re =
      ∫ ν : ℝ, (Real.fourierChar (ν * t) • 𝓕 f ν).re := by
    have hsmul_int : Integrable (fun ν : ℝ => Real.fourierChar (ν * t) • 𝓕 f ν) volume := by
      refine hFf_int.norm.mono' ?_ ?_
      · exact ((Real.continuous_fourierChar.comp (continuous_id.mul continuous_const)).smul
          (by rw [show 𝓕 f = fun ν => ((inertialDensity ω γ ν : ℝ) : ℂ) from funext hF_eq]
              exact Complex.continuous_ofReal.comp (by
                unfold inertialDensity
                exact continuous_const.div
                  ((continuous_const.add ((continuous_const.sub (continuous_const.mul continuous_id)).pow 2)).mul
                   (continuous_const.add ((continuous_const.add (continuous_const.mul continuous_id)).pow 2)))
                  (fun ν => by positivity)))).aestronglyMeasurable
      · filter_upwards with ν
        rw [Circle.norm_smul]
    exact (Complex.reCLM.integral_comp_comm hsmul_int).symm
  rw [h_re_int]
  congr 1
  ext ν
  rw [hF_eq ν, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
  have : 2 * Real.pi * (ν * t) = 2 * Real.pi * ν * t := by ring
  rw [this, mul_comm]

private lemma measurePreserving_shear_sub :
    MeasurePreserving (fun q : ℝ × ℝ => (q.1, q.2 - q.1))
      ((volume : Measure ℝ).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have hm : Measurable (fun q : ℝ × ℝ => (q.1, q.2 - q.1)) :=
    (continuous_fst.prodMk (continuous_snd.sub continuous_fst)).measurable
  refine ⟨hm, ?_⟩
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply hm (hs.prod ht), Measure.prod_apply ((hs.prod ht).preimage hm)]
  have hslice : ∀ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹'
      ((fun q : ℝ × ℝ => (q.1, q.2 - q.1)) ⁻¹' (s ×ˢ t))) =
      s.indicator (fun _ => (volume : Measure ℝ) t) x := by
    intro x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      have hset : Prod.mk x ⁻¹' ((fun q : ℝ × ℝ => (q.1, q.2 - q.1)) ⁻¹' (s ×ˢ t)) =
          (fun y => y - x) ⁻¹' t := by
        ext y; simp [hx]
      rw [hset]
      exact (MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ) x).measure_preimage
        ht.nullMeasurableSet
    · rw [Set.indicator_of_notMem hx]
      have hset : Prod.mk x ⁻¹' ((fun q : ℝ × ℝ => (q.1, q.2 - q.1)) ⁻¹' (s ×ˢ t)) = ∅ := by
        ext y; simp [hx]
      rw [hset, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator hs, setLIntegral_const, mul_comm]

private lemma measurePreserving_shear_add :
    MeasurePreserving (fun q : ℝ × ℝ => (q.1, q.2 + q.1))
      ((volume : Measure ℝ).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have hm : Measurable (fun q : ℝ × ℝ => (q.1, q.2 + q.1)) :=
    (continuous_fst.prodMk (continuous_snd.add continuous_fst)).measurable
  refine ⟨hm, ?_⟩
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply hm (hs.prod ht), Measure.prod_apply ((hs.prod ht).preimage hm)]
  have hslice : ∀ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹'
      ((fun q : ℝ × ℝ => (q.1, q.2 + q.1)) ⁻¹' (s ×ˢ t))) =
      s.indicator (fun _ => (volume : Measure ℝ) t) x := by
    intro x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      have hset : Prod.mk x ⁻¹' ((fun q : ℝ × ℝ => (q.1, q.2 + q.1)) ⁻¹' (s ×ˢ t)) =
          (fun y => y + x) ⁻¹' t := by
        ext y; simp [hx]
      rw [hset]
      exact (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) x).measure_preimage
        ht.nullMeasurableSet
    · rw [Set.indicator_of_notMem hx]
      have hset : Prod.mk x ⁻¹' ((fun q : ℝ × ℝ => (q.1, q.2 + q.1)) ⁻¹' (s ×ˢ t)) = ∅ := by
        ext y; simp [hx]
      rw [hset, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator hs, setLIntegral_const, mul_comm]

private lemma inertialCorr_pow_eq_integral_pos_density {ω γ : ℝ} (hω : 0 < ω) (hγ : 0 < γ) :
    ∀ k : ℕ, ∃ p : ℝ → ℝ, (∀ ν, 0 ≤ p ν) ∧ Integrable p volume ∧
      (∀ t : ℝ, 0 ≤ t →
        (inertialCorr ω γ t) ^ (k + 1) = ∫ ν : ℝ, p ν * Real.cos (2 * Real.pi * ν * t)) := by
  intro k
  induction k with
  | zero =>
    refine ⟨inertialDensity ω γ, fun ν => (inertialDensity_pos hγ ν).le,
      integrable_inertialDensity hγ, fun t ht => ?_⟩
    simpa [pow_one] using inertialCorr_eq_integral_density hω hγ t ht
  | succ k ih =>
    rcases ih with ⟨pk, hpk_nonneg, hpk_int, hpk_eq⟩
    let p1 := inertialDensity ω γ
    have hp1_nonneg : ∀ ν, 0 ≤ p1 ν := fun ν => (inertialDensity_pos hγ ν).le
    have hp1_int : Integrable p1 volume := integrable_inertialDensity hγ
    let pnext : ℝ → ℝ := fun ν =>
      (1 / 2 : ℝ) * ∫ u : ℝ, pk u * (p1 (ν - u) + p1 (ν + u))
    have hprod_sub_int : Integrable (fun q : ℝ × ℝ => pk q.1 * p1 (q.2 - q.1))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      have h1 : Integrable (fun q : ℝ × ℝ => pk q.1 * p1 q.2)
          ((volume : Measure ℝ).prod (volume : Measure ℝ)) := hpk_int.mul_prod hp1_int
      exact measurePreserving_shear_sub.integrable_comp_of_integrable h1
    have hprod_add_int : Integrable (fun q : ℝ × ℝ => pk q.1 * p1 (q.2 + q.1))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      have h1 : Integrable (fun q : ℝ × ℝ => pk q.1 * p1 q.2)
          ((volume : Measure ℝ).prod (volume : Measure ℝ)) := hpk_int.mul_prod hp1_int
      exact measurePreserving_shear_add.integrable_comp_of_integrable h1
    have hprod_sum_int : Integrable (fun q : ℝ × ℝ => pk q.1 * (p1 (q.2 - q.1) + p1 (q.2 + q.1)))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      have h := hprod_sub_int.add hprod_add_int
      refine h.congr (Filter.Eventually.of_forall fun q => ?_)
      dsimp only [Pi.add_apply]; ring
    have hpnext_nonneg : ∀ ν, 0 ≤ pnext ν := by
      intro ν
      refine mul_nonneg (by norm_num) ?_
      exact integral_nonneg (fun u => mul_nonneg (hpk_nonneg u) (add_nonneg (hp1_nonneg _) (hp1_nonneg _)))
    have hpnext_int : Integrable pnext volume := by
      have hswap := hprod_sum_int.swap
      have h := hswap.integral_prod_left
      exact h.const_mul (1 / 2 : ℝ)
    refine ⟨pnext, hpnext_nonneg, hpnext_int, fun t ht => ?_⟩
    have hmul_int : Integrable (fun q : ℝ × ℝ =>
        (1 / 2 : ℝ) * (pk q.1 * (p1 (q.2 - q.1) + p1 (q.2 + q.1))) * Real.cos (2 * Real.pi * q.2 * t))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      refine (hprod_sum_int.const_mul (1 / 2 : ℝ)).mono' ?_ ?_
      · exact ((hprod_sum_int.const_mul (1 / 2 : ℝ)).aestronglyMeasurable).mul
          (Real.continuous_cos.comp ((continuous_const.mul continuous_snd).mul continuous_const)).aestronglyMeasurable
      · filter_upwards with q
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num)
          (mul_nonneg (hpk_nonneg _) (add_nonneg (hp1_nonneg _) (hp1_nonneg _))))]
        calc (1 / 2 : ℝ) * (pk q.1 * (p1 (q.2 - q.1) + p1 (q.2 + q.1))) *
              |Real.cos (2 * Real.pi * q.2 * t)|
            ≤ (1 / 2 : ℝ) * (pk q.1 * (p1 (q.2 - q.1) + p1 (q.2 + q.1))) * 1 := by
              gcongr
              · exact mul_nonneg (by norm_num) (mul_nonneg (hpk_nonneg _) (add_nonneg (hp1_nonneg _) (hp1_nonneg _)))
              · exact Real.abs_cos_le_one _
          _ = (1 / 2 : ℝ) * (pk q.1 * (p1 (q.2 - q.1) + p1 (q.2 + q.1))) := mul_one _
    have hswap_eq : ∫ ν : ℝ, pnext ν * Real.cos (2 * Real.pi * ν * t) =
        ∫ u : ℝ, ∫ ν : ℝ,
          (1 / 2 : ℝ) * (pk u * (p1 (ν - u) + p1 (ν + u))) * Real.cos (2 * Real.pi * ν * t) := by
      have h1 : (fun ν : ℝ => pnext ν * Real.cos (2 * Real.pi * ν * t)) =
          fun ν => ∫ u : ℝ,
            (1 / 2 : ℝ) * (pk u * (p1 (ν - u) + p1 (ν + u))) * Real.cos (2 * Real.pi * ν * t) := by
        ext ν
        simp only [pnext]
        rw [← integral_const_mul, ← integral_mul_const]
      rw [h1]
      exact (integral_integral_swap hmul_int).symm
    rw [hswap_eq]
    have hinner : ∀ u : ℝ,
        ∫ ν : ℝ, (1 / 2 : ℝ) * (pk u * (p1 (ν - u) + p1 (ν + u))) * Real.cos (2 * Real.pi * ν * t) =
        (pk u * Real.cos (2 * Real.pi * u * t)) * inertialCorr ω γ t := by
      intro u
      have hpt : ∀ ν : ℝ,
          (1 / 2 : ℝ) * (pk u * (p1 (ν - u) + p1 (ν + u))) * Real.cos (2 * Real.pi * ν * t) =
          (pk u / 2) * (p1 (ν - u) * Real.cos (2 * Real.pi * ν * t)) +
          (pk u / 2) * (p1 (ν + u) * Real.cos (2 * Real.pi * ν * t)) := by
        intro ν; ring
      simp_rw [hpt]
      have hi_sub : Integrable (fun ν : ℝ => p1 (ν - u) * Real.cos (2 * Real.pi * ν * t)) volume := by
        refine (hp1_int.comp_sub_right u).mono' ?_ ?_
        · exact ((hp1_int.comp_sub_right u).aestronglyMeasurable).mul
            (Real.continuous_cos.comp ((continuous_const.mul continuous_id).mul continuous_const)).aestronglyMeasurable
        · filter_upwards with ν
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp1_nonneg _)]
          calc p1 (ν - u) * |Real.cos (2 * Real.pi * ν * t)|
              ≤ p1 (ν - u) * 1 := by gcongr; exact hp1_nonneg _; exact Real.abs_cos_le_one _
            _ = p1 (ν - u) := mul_one _
      have hi_add : Integrable (fun ν : ℝ => p1 (ν + u) * Real.cos (2 * Real.pi * ν * t)) volume := by
        refine (hp1_int.comp_add_right u).mono' ?_ ?_
        · exact ((hp1_int.comp_add_right u).aestronglyMeasurable).mul
            (Real.continuous_cos.comp ((continuous_const.mul continuous_id).mul continuous_const)).aestronglyMeasurable
        · filter_upwards with ν
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp1_nonneg _)]
          calc p1 (ν + u) * |Real.cos (2 * Real.pi * ν * t)|
              ≤ p1 (ν + u) * 1 := by gcongr; exact hp1_nonneg _; exact Real.abs_cos_le_one _
            _ = p1 (ν + u) := mul_one _
      rw [integral_add (hi_sub.const_mul _) (hi_add.const_mul _),
        integral_const_mul, integral_const_mul]
      have hshift1 : ∫ ν : ℝ, p1 (ν - u) * Real.cos (2 * Real.pi * ν * t) =
          ∫ w : ℝ, p1 w * Real.cos (2 * Real.pi * (w + u) * t) := by
        have := integral_add_right_eq_self (μ := (volume : Measure ℝ))
          (fun ν : ℝ => p1 (ν - u) * Real.cos (2 * Real.pi * ν * t)) u
        simpa [add_sub_cancel_right] using this.symm
      have hshift2 : ∫ ν : ℝ, p1 (ν + u) * Real.cos (2 * Real.pi * ν * t) =
          ∫ w : ℝ, p1 w * Real.cos (2 * Real.pi * (w - u) * t) := by
        have := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
          (fun ν : ℝ => p1 (ν + u) * Real.cos (2 * Real.pi * ν * t)) u
        simpa [sub_add_cancel] using this.symm
      rw [hshift1, hshift2]
      have hi1' : Integrable (fun w : ℝ => p1 w * Real.cos (2 * Real.pi * (w + u) * t)) volume := by
        refine hp1_int.mono' ?_ ?_
        · exact hp1_int.aestronglyMeasurable.mul
            (Real.continuous_cos.comp ((continuous_const.mul (continuous_id.add continuous_const)).mul continuous_const)).aestronglyMeasurable
        · filter_upwards with w
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp1_nonneg _)]
          calc p1 w * |Real.cos (2 * Real.pi * (w + u) * t)|
              ≤ p1 w * 1 := by gcongr; exact hp1_nonneg _; exact Real.abs_cos_le_one _
            _ = p1 w := mul_one _
      have hi2' : Integrable (fun w : ℝ => p1 w * Real.cos (2 * Real.pi * (w - u) * t)) volume := by
        refine hp1_int.mono' ?_ ?_
        · exact hp1_int.aestronglyMeasurable.mul
            (Real.continuous_cos.comp ((continuous_const.mul (continuous_id.sub continuous_const)).mul continuous_const)).aestronglyMeasurable
        · filter_upwards with w
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp1_nonneg _)]
          calc p1 w * |Real.cos (2 * Real.pi * (w - u) * t)|
              ≤ p1 w * 1 := by gcongr; exact hp1_nonneg _; exact Real.abs_cos_le_one _
            _ = p1 w := mul_one _
      rw [← mul_add, ← integral_add hi1' hi2']
      have hcomb : ∀ w : ℝ,
          p1 w * Real.cos (2 * Real.pi * (w + u) * t) +
          p1 w * Real.cos (2 * Real.pi * (w - u) * t) =
          (2 * Real.cos (2 * Real.pi * u * t)) * (p1 w * Real.cos (2 * Real.pi * w * t)) := by
        intro w
        have h1 := Real.cos_add (2 * Real.pi * w * t) (2 * Real.pi * u * t)
        have h2 := Real.cos_sub (2 * Real.pi * w * t) (2 * Real.pi * u * t)
        have ha1 : 2 * Real.pi * (w + u) * t = 2 * Real.pi * w * t + 2 * Real.pi * u * t := by ring
        have ha2 : 2 * Real.pi * (w - u) * t = 2 * Real.pi * w * t - 2 * Real.pi * u * t := by ring
        rw [ha1, ha2, h1, h2]; ring
      simp_rw [hcomb]
      rw [integral_const_mul, ← inertialCorr_eq_integral_density hω hγ t ht]
      ring
    simp_rw [hinner]
    rw [integral_mul_const, ← hpk_eq t ht, pow_succ]

private lemma inertialCorr_pow_psd_nonneg {ω γ : ℝ} (hω : 0 < ω) (hγ : 0 < γ) (k : ℕ) :
    0 ≤ ∫ t in Set.Ioi (0 : ℝ), (inertialCorr ω γ t) ^ (k + 1) * Real.cos (ω * t) := by
  obtain ⟨pk, hpk_nonneg, hpk_int, hpk_eq⟩ :=
    inertialCorr_pow_eq_integral_pos_density hω hγ k
  have hε_nonneg : ∀ ε : ℝ, 0 < ε →
      0 ≤ ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-ε * t) * ((inertialCorr ω γ t) ^ (k + 1) * Real.cos (ω * t)) := by
    intro ε hε
    have hprod_int : Integrable (fun q : ℝ × ℝ =>
        Real.exp (-ε * q.1) * Real.cos (ω * q.1) * (pk q.2 * Real.cos (2 * Real.pi * q.2 * q.1)))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
      have hdom : Integrable (fun q : ℝ × ℝ => Real.exp (-ε * q.1) * pk q.2)
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
        (integrableOn_exp_neg_mul_Ioi hε).mul_prod hpk_int
      refine hdom.mono' ?_ ?_
      · have hm1 : AEStronglyMeasurable (fun q : ℝ × ℝ => Real.exp (-ε * q.1) * Real.cos (ω * q.1))
            ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
          ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_fst))).aestronglyMeasurable
        have hm2 : AEStronglyMeasurable (fun q : ℝ × ℝ => pk q.2)
            ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
          hpk_int.aestronglyMeasurable.comp_snd
        have hm3 : AEStronglyMeasurable (fun q : ℝ × ℝ => Real.cos (2 * Real.pi * q.2 * q.1))
            ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
          (Real.continuous_cos.comp ((continuous_const.mul continuous_snd).mul continuous_fst)).aestronglyMeasurable
        exact hm1.mul (hm2.mul hm3)
      · filter_upwards with q
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_pos (Real.exp_pos _), abs_of_nonneg (hpk_nonneg _)]
        have hc1 : |Real.cos (ω * q.1)| ≤ 1 := Real.abs_cos_le_one _
        have hc2 : |Real.cos (2 * Real.pi * q.2 * q.1)| ≤ 1 := Real.abs_cos_le_one _
        have hpk0 : 0 ≤ pk q.2 := hpk_nonneg q.2
        have hexp0 : 0 ≤ Real.exp (-ε * q.1) := (Real.exp_pos _).le
        have hstep1 : pk q.2 * |Real.cos (2 * Real.pi * q.2 * q.1)| ≤ pk q.2 := by
          nlinarith
        have hstep2 : Real.exp (-ε * q.1) * |Real.cos (ω * q.1)| ≤ Real.exp (-ε * q.1) := by
          nlinarith
        exact mul_le_mul hstep2 hstep1 (by positivity) hexp0
    have heq_fub :
        ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-ε * t) * ((inertialCorr ω γ t) ^ (k + 1) * Real.cos (ω * t)) =
        ∫ ν : ℝ, ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-ε * t) * Real.cos (ω * t) * (pk ν * Real.cos (2 * Real.pi * ν * t)) := by
      have h1 : ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-ε * t) * ((inertialCorr ω γ t) ^ (k + 1) * Real.cos (ω * t)) =
          ∫ t in Set.Ioi (0 : ℝ), ∫ ν : ℝ,
            Real.exp (-ε * t) * Real.cos (ω * t) * (pk ν * Real.cos (2 * Real.pi * ν * t)) := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
        rw [hpk_eq t (le_of_lt ht)]
        have hrearr : Real.exp (-ε * t) * ((∫ ν : ℝ, pk ν * Real.cos (2 * Real.pi * ν * t)) * Real.cos (ω * t)) =
            (Real.exp (-ε * t) * Real.cos (ω * t)) * ∫ ν : ℝ, pk ν * Real.cos (2 * Real.pi * ν * t) := by
          ring
        rw [hrearr, ← integral_const_mul]
      rw [h1]
      exact integral_integral_swap hprod_int
    rw [heq_fub]
    refine integral_nonneg (fun ν => ?_)
    have hpull : (∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-ε * t) * Real.cos (ω * t) * (pk ν * Real.cos (2 * Real.pi * ν * t))) =
        pk ν * ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-ε * t) * Real.cos (ω * t) * Real.cos ((2 * Real.pi * ν) * t) := by
      rw [← integral_const_mul]
      congr 1; ext t; ring
    rw [hpull, integral_Ioi_exp_neg_mul_cos_mul_cos hε ω (2 * Real.pi * ν)]
    have hpk0 := hpk_nonneg ν
    positivity
  have hdom_int : IntegrableOn (fun t : ℝ => ((1 + γ / ω) ^ (k + 1)) * Real.exp (-((k + 1 : ℝ) * γ) * t))
      (Set.Ioi 0) volume :=
    (integrableOn_exp_neg_mul_Ioi (by positivity : 0 < ((k + 1 : ℝ) * γ))).const_mul _
  have htend : Tendsto (fun ε : ℝ =>
      ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-ε * t) * ((inertialCorr ω γ t) ^ (k + 1) * Real.cos (ω * t)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ t in Set.Ioi (0 : ℝ), (inertialCorr ω γ t) ^ (k + 1) * Real.cos (ω * t))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => ((1 + γ / ω) ^ (k + 1)) * Real.exp (-((k + 1 : ℝ) * γ) * t)) ?_ ?_ hdom_int ?_
    · refine eventually_nhdsWithin_of_forall (fun ε _ => ?_)
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).add
           (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))))).pow (k + 1)
         |>.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall (fun ε hε => ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hεpos : 0 < ε := hε
      have htpos : 0 < t := ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
      have hexp1 : Real.exp (-ε * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hpow : |inertialCorr ω γ t| ^ (k + 1) ≤
          ((1 + γ / ω) * Real.exp (-γ * t)) ^ (k + 1) :=
        pow_le_pow_left₀ (abs_nonneg _) (inertialCorr_abs_le hω hγ) (k + 1)
      have hpow_eq : ((1 + γ / ω) * Real.exp (-γ * t)) ^ (k + 1) =
          (1 + γ / ω) ^ (k + 1) * Real.exp (-((k + 1 : ℝ) * γ) * t) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2; push_cast; ring
      rw [hpow_eq] at hpow
      calc Real.exp (-ε * t) * (|inertialCorr ω γ t| ^ (k + 1) * |Real.cos (ω * t)|)
          ≤ 1 * (((1 + γ / ω) ^ (k + 1) * Real.exp (-((k + 1 : ℝ) * γ) * t)) * 1) := by
            gcongr
            exact Real.abs_cos_le_one _
        _ = (1 + γ / ω) ^ (k + 1) * Real.exp (-((k + 1 : ℝ) * γ) * t) := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      have hmul : Tendsto (fun ε : ℝ => -ε * t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using (tendsto_id_nhdsGT_zero.neg).mul_const t
      have h0 : Tendsto (fun ε : ℝ => Real.exp (-ε * t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have hcomp := (Real.continuous_exp.continuousAt (x := (0 : ℝ))).tendsto.comp hmul
        rw [Real.exp_zero] at hcomp
        exact hcomp
      simpa [one_mul] using h0.mul_const ((inertialCorr ω γ t) ^ (k + 1) * Real.cos (ω * t))
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall hε_nonneg)

/-! ### Private Helpers: Factored Lemmas for Theorem 4(2) -/

private lemma hasSum_sinh_odd_series (x : ℝ) :
    HasSum (fun m : ℕ => x ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) (Real.sinh x) := by
  have hexp1 : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have hexp2 : HasSum (fun n : ℕ => (-x) ^ n / (n.factorial : ℝ)) (Real.exp (-x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-x)
  have h1 := hexp1.sub hexp2
  have h2 := h1.div_const 2
  have hsinh_eq : (Real.exp x - Real.exp (-x)) / 2 = Real.sinh x := (Real.sinh_eq x).symm
  rw [hsinh_eq] at h2
  have hsum_even_odd : ∀ N : ℕ,
      ∑ m ∈ Finset.range N, x ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) =
      ∑ n ∈ Finset.range (2 * N), (x ^ n / (n.factorial : ℝ) - (-x) ^ n / (n.factorial : ℝ)) / 2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have h2N : 2 * (N + 1) = (2 * N + 1) + 1 := by ring
      rw [h2N, Finset.sum_range_succ, Finset.sum_range_succ]
      have heven : (-x) ^ (2 * N) = x ^ (2 * N) := by
        rw [pow_mul, neg_sq, ← pow_mul]
      have hodd' : (-x) ^ (2 * N + 1) = -(x ^ (2 * N + 1)) := by
        rw [pow_succ, heven]; ring
      rw [heven, hodd']; ring
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · simp_rw [hsum_even_odd]
    have hlim := h2.tendsto_sum_nat
    exact hlim.comp (tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_left N (by norm_num)) tendsto_id)
  · refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_)
      ((Real.summable_pow_div_factorial |x|).comp_injective
        (i := fun m : ℕ => 2 * m + 1) (fun a b hab => by dsimp only at hab; omega))
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_pos (Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos _))]
    exact le_rfl

private lemma inertial_sinh_psd_lower {ω γ κ0 : ℝ} (hω : 0 < ω) (hγ : 0 < γ) (hκ0 : 0 < κ0)
    (hfund_lb : 1 / γ ≤ 2 * ∫ t in Set.Ioi (0 : ℝ), inertialCorr ω γ t * Real.cos (ω * t)) :
    Real.exp (-(κ0 ^ 2)) * κ0 ^ 2 / γ ≤
      2 * ∫ t in Set.Ioi (0 : ℝ), inertialAutocov ω γ κ0 t * Real.cos (ω * t) := by
  set a := κ0 ^ 2
  have ha : 0 < a := sq_pos_of_pos hκ0
  let F : ℕ → ℝ → ℝ := fun m t =>
    (a ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) *
      ((inertialCorr ω γ t) ^ (2 * m + 1) * Real.cos (ω * t))
  have hM_def : ∀ m : ℕ, IntegrableOn (F m) (Set.Ioi 0) volume := by
    intro m
    refine ((integrableOn_exp_neg_mul_Ioi (by positivity : 0 < ((2 * m + 1 : ℝ) * γ))).const_mul
      ((a * (1 + γ / ω)) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ))).mono' ?_ ?_
    · refine (continuous_const.mul ?_).aestronglyMeasurable
      exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).add
         (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))))).pow (2 * m + 1)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    · filter_upwards with t
      simp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
        abs_of_pos (div_pos (pow_pos ha _) (Nat.cast_pos.mpr (Nat.factorial_pos _)))]
      have hpow := pow_le_pow_left₀ (abs_nonneg _) (inertialCorr_abs_le (t := t) hω hγ) (2 * m + 1)
      have hpow_eq : ((1 + γ / ω) * Real.exp (-γ * t)) ^ (2 * m + 1) =
          (1 + γ / ω) ^ (2 * m + 1) * Real.exp (-((2 * m + 1 : ℝ) * γ) * t) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      rw [hpow_eq] at hpow
      calc a ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) *
            (|inertialCorr ω γ t| ^ (2 * m + 1) * |Real.cos (ω * t)|)
          ≤ a ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) *
            (((1 + γ / ω) ^ (2 * m + 1) * Real.exp (-((2 * m + 1 : ℝ) * γ) * t)) * 1) := by
            gcongr; exact Real.abs_cos_le_one _
        _ = (a * (1 + γ / ω)) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) *
            Real.exp (-((2 * m + 1 : ℝ) * γ) * t) := by
            rw [mul_pow]; ring
  have hnorm_bound : ∀ m : ℕ,
      ∫ t in Set.Ioi (0 : ℝ), ‖F m t‖ ≤
        (a * (1 + γ / ω)) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) * (1 / γ) := by
    intro m
    have hle : ∫ t in Set.Ioi (0 : ℝ), ‖F m t‖ ≤
        ∫ t in Set.Ioi (0 : ℝ),
          ((a * (1 + γ / ω)) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) *
            Real.exp (-γ * t) := by
      refine setIntegral_mono_on (hM_def m).norm
        ((integrableOn_exp_neg_mul_Ioi hγ).const_mul _) measurableSet_Ioi (fun t ht => ?_)
      simp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
        abs_of_pos (div_pos (pow_pos ha _) (Nat.cast_pos.mpr (Nat.factorial_pos _)))]
      have hpow := pow_le_pow_left₀ (abs_nonneg _) (inertialCorr_abs_le (t := t) hω hγ) (2 * m + 1)
      have hexp_le : (Real.exp (-γ * t)) ^ (2 * m + 1) ≤ Real.exp (-γ * t) := by
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have h2m : (1 : ℝ) ≤ (2 * m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos (2 * m)
        have hgt : 0 < γ * t := mul_pos hγ ht
        nlinarith
      calc a ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) *
            (|inertialCorr ω γ t| ^ (2 * m + 1) * |Real.cos (ω * t)|)
          ≤ a ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) *
            (((1 + γ / ω) ^ (2 * m + 1) * (Real.exp (-γ * t)) ^ (2 * m + 1)) * 1) := by
            gcongr
            · exact le_trans hpow (by rw [mul_pow])
            · exact Real.abs_cos_le_one _
        _ ≤ a ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) *
            (((1 + γ / ω) ^ (2 * m + 1) * Real.exp (-γ * t)) * 1) := by
            gcongr
        _ = (a * (1 + γ / ω)) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) *
            Real.exp (-γ * t) := by rw [mul_pow]; ring
    refine le_trans hle ?_
    rw [integral_const_mul]
    have hexp_int : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-γ * t) = 1 / γ := by
      have h := integral_Ioi_exp_neg_mul_cos hγ 0
      simp only [zero_mul, Real.cos_zero, mul_one, sq, add_zero] at h
      rw [h]; field_simp [ne_of_gt hγ]
    rw [hexp_int]
  have hsummable_norm : Summable (fun m : ℕ => ∫ t in Set.Ioi (0 : ℝ), ‖F m t‖) := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _)
      hnorm_bound ?_
    exact (((Real.summable_pow_div_factorial (a * (1 + γ / ω))).comp_injective
      (fun x y hxy => by omega)).mul_right (1 / γ))
  have hsum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hM_def hsummable_norm
  have htsum_pt : ∀ t : ℝ, ∑' m : ℕ, F m t =
      Real.sinh (a * inertialCorr ω γ t) * Real.cos (ω * t) := by
    intro t
    have h1 := (hasSum_sinh_odd_series (a * inertialCorr ω γ t)).mul_right (Real.cos (ω * t))
    have h2 : (fun m => (a * inertialCorr ω γ t) ^ (2 * m + 1) /
        ((2 * m + 1).factorial : ℝ) * Real.cos (ω * t)) = fun m => F m t := by
      ext m; simp only [F, mul_pow]; ring
    rw [h2] at h1
    exact h1.tsum_eq
  have htsum_eq : ∫ t in Set.Ioi (0 : ℝ), Real.sinh (a * inertialCorr ω γ t) * Real.cos (ω * t) =
      ∑' m : ℕ, ∫ t in Set.Ioi (0 : ℝ), F m t := by
    have hcongr : (fun t => Real.sinh (a * inertialCorr ω γ t) * Real.cos (ω * t)) =
        fun t => ∑' m : ℕ, F m t := funext fun t => (htsum_pt t).symm
    rw [hcongr]
    exact hsum_int.tsum_eq.symm
  have hterm_nonneg : ∀ m : ℕ, 0 ≤ ∫ t in Set.Ioi (0 : ℝ), F m t := by
    intro m
    simp only [F]
    rw [integral_const_mul]
    exact mul_nonneg (div_nonneg (pow_nonneg ha.le _) (Nat.cast_nonneg _))
      (inertialCorr_pow_psd_nonneg hω hγ (2 * m))
  have hge_zero : ∫ t in Set.Ioi (0 : ℝ), F 0 t ≤
      ∑' m : ℕ, ∫ t in Set.Ioi (0 : ℝ), F m t :=
    hsum_int.summable.le_tsum 0 (fun m _ => hterm_nonneg m)
  have hF0 : 2 * ∫ t in Set.Ioi (0 : ℝ), F 0 t ≥ a / γ := by
    simp only [F, mul_zero, zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    rw [integral_const_mul, ← mul_assoc, mul_comm 2 a, mul_assoc]
    calc a * (2 * ∫ t in Set.Ioi (0 : ℝ), inertialCorr ω γ t * Real.cos (ω * t))
        ≥ a * (1 / γ) := by gcongr
      _ = a / γ := by ring
  have hpull : 2 * ∫ t in Set.Ioi (0 : ℝ), inertialAutocov ω γ κ0 t * Real.cos (ω * t) =
      Real.exp (-a) * (2 * ∫ t in Set.Ioi (0 : ℝ),
        Real.sinh (a * inertialCorr ω γ t) * Real.cos (ω * t)) := by
    have : (fun t => inertialAutocov ω γ κ0 t * Real.cos (ω * t)) =
        fun t => Real.exp (-a) * (Real.sinh (a * inertialCorr ω γ t) * Real.cos (ω * t)) := by
      ext t; unfold inertialAutocov; ring
    rw [this, integral_const_mul]; ring
  rw [hpull, htsum_eq]
  calc Real.exp (-a) * a / γ = Real.exp (-a) * (a / γ) := by ring
    _ ≤ Real.exp (-a) * (2 * ∫ t in Set.Ioi (0 : ℝ), F 0 t) := by gcongr
    _ ≤ Real.exp (-a) * (2 * ∑' m : ℕ, ∫ t in Set.Ioi (0 : ℝ), F m t) := by gcongr

private lemma abs_sinh_sub_self_le_cube {x : ℝ} (hx : |x| ≤ 2) :
    |Real.sinh x - x| ≤ |x| ^ 3 := by
  have hpos : ∀ y : ℝ, 0 ≤ y → y ≤ 2 → 0 ≤ Real.sinh y - y ∧ Real.sinh y - y ≤ y ^ 3 := by
    intro y hy0 hy2
    have hderiv1 : ∀ u, HasDerivAt (fun t => Real.sinh t - t) (Real.cosh u - 1) u :=
      fun u => (Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)
    have hlow : 0 ≤ Real.sinh y - y := by
      have hm : MonotoneOn (fun t => Real.sinh t - t) (Set.Icc 0 y) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
          (Real.continuous_sinh.sub continuous_id).continuousOn
          (fun u _ => (hderiv1 u).differentiableAt.differentiableWithinAt)
          (fun u _ => by rw [(hderiv1 u).deriv]; linarith [Real.one_le_cosh u])
      have := hm ⟨le_refl 0, hy0⟩ ⟨hy0, le_refl y⟩ hy0
      simpa using this
    have he2 : Real.exp 2 < 8 := by
      have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have hcosh_le : ∀ u ∈ Set.Icc (0 : ℝ) 2, Real.cosh u ≤ 6 := by
      intro u hu
      rw [Real.cosh_eq]
      have h1 : Real.exp u ≤ Real.exp 2 := Real.exp_le_exp.mpr hu.2
      have h2 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.1])
      linarith
    have hsinh_le : ∀ u ∈ Set.Icc (0 : ℝ) 2, Real.sinh u ≤ 6 * u := by
      intro u hu
      have hm : MonotoneOn (fun t => 6 * t - Real.sinh t) (Set.Icc 0 2) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
          ((continuous_const.mul continuous_id).sub Real.continuous_sinh).continuousOn
          (fun v _ => ((hasDerivAt_const_mul_id 6 v).sub (Real.hasDerivAt_sinh v)).differentiableAt.differentiableWithinAt)
          (fun v hv => by
            have hd : HasDerivAt (fun t => 6 * t - Real.sinh t) (6 - Real.cosh v) v :=
              (hasDerivAt_const_mul_id 6 v).sub (Real.hasDerivAt_sinh v)
            rw [hd.deriv]
            rw [interior_Icc] at hv
            linarith [hcosh_le v ⟨hv.1.le, hv.2.le⟩])
      have := hm ⟨le_refl 0, by norm_num⟩ hu hu.1
      simp only [mul_zero, Real.sinh_zero, sub_self] at this
      linarith
    have hcosh_sub_le : ∀ u ∈ Set.Icc (0 : ℝ) 2, Real.cosh u - 1 ≤ 3 * u ^ 2 := by
      intro u hu
      have hm : MonotoneOn (fun t => 3 * t ^ 2 - (Real.cosh t - 1)) (Set.Icc 0 2) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
          ((continuous_const.mul (continuous_id.pow 2)).sub (Real.continuous_cosh.sub continuous_const)).continuousOn
          (fun v _ => (((hasDerivAt_pow 2 v).const_mul 3).sub ((Real.hasDerivAt_cosh v).sub (hasDerivAt_const v 1))).differentiableAt.differentiableWithinAt)
          (fun v hv => by
            have hd : HasDerivAt (fun t => 3 * t ^ 2 - (Real.cosh t - 1)) (6 * v - Real.sinh v) v := by
              have h1 := ((hasDerivAt_pow 2 v).const_mul 3).sub ((Real.hasDerivAt_cosh v).sub (hasDerivAt_const v 1))
              convert h1 using 1; ring
            rw [hd.deriv]
            rw [interior_Icc] at hv
            linarith [hsinh_le v ⟨hv.1.le, hv.2.le⟩])
      have := hm ⟨le_refl 0, by norm_num⟩ hu hu.1
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        Real.cosh_zero, sub_self] at this
      linarith
    have hup : Real.sinh y - y ≤ y ^ 3 := by
      have hm : MonotoneOn (fun t => t ^ 3 - (Real.sinh t - t)) (Set.Icc 0 2) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
          ((continuous_id.pow 3).sub (Real.continuous_sinh.sub continuous_id)).continuousOn
          (fun v _ => ((hasDerivAt_pow 3 v).sub (hderiv1 v)).differentiableAt.differentiableWithinAt)
          (fun v hv => by
            have hd : HasDerivAt (fun t => t ^ 3 - (Real.sinh t - t)) (3 * v ^ 2 - (Real.cosh v - 1)) v := by
              have h1 := (hasDerivAt_pow 3 v).sub (hderiv1 v)
              convert h1 using 1
            rw [hd.deriv]
            rw [interior_Icc] at hv
            linarith [hcosh_sub_le v ⟨hv.1.le, hv.2.le⟩])
      have := hm ⟨le_refl 0, by norm_num⟩ ⟨hy0, hy2⟩ hy0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.sinh_zero,
        sub_self] at this
      linarith
    exact ⟨hlow, hup⟩
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx ⊢
    have ⟨h1, h2⟩ := hpos x hx0 hx
    rw [abs_of_nonneg h1]; exact h2
  · have hneg_pos : 0 ≤ -x := by linarith
    have hneg_le : -x ≤ 2 := by rw [abs_of_neg hx0] at hx; exact hx
    have ⟨h1, h2⟩ := hpos (-x) hneg_pos hneg_le
    have heq : Real.sinh x - x = -(Real.sinh (-x) - (-x)) := by
      rw [Real.sinh_neg]; ring
    rw [heq, abs_neg, abs_of_nonneg h1, abs_of_neg hx0]
    exact h2

private lemma tendsto_inv_sqrt_nhdsGT_zero :
    Tendsto (fun γ : ℝ => (Real.sqrt γ)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hsqrt_tend : Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h := (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto
      rw [Real.sqrt_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall (fun γ (hγ : 0 < γ) => Real.sqrt_pos.mpr hγ)
  exact tendsto_inv_nhdsGT_zero.comp hsqrt_tend

private lemma inertial_clipped_tendsto_atTop {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun γ : ℝ =>
        let κ0 := (γ / ω) ^ ((1 : ℝ) / 4)
        clippedWitnessRHS (inertialAutocov ω γ κ0) (inertialAutocov ω γ κ0 0) ω)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  set T := 2 * Real.pi / ω
  have hT : 0 < T := div_pos (by positivity) hω
  have hω0 : ω ≠ 0 := ne_of_gt hω
  have hsmall_tend : Tendsto (fun γ : ℝ =>
      2 * Real.pi * (40 * (γ / ω) + 2 * (2 * γ * T) + betaClip (40 * (γ / ω))) +
        2 * Real.sqrt (2 * γ * T) + 2 * γ * T) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hq : Tendsto (fun γ : ℝ => γ / ω) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using tendsto_id_nhdsGT_zero.div_const ω
    have hγT : Tendsto (fun γ : ℝ => 2 * γ * T) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (tendsto_id_nhdsGT_zero.const_mul 2).mul_const T
    have hbeta : Tendsto (fun γ : ℝ => betaClip (40 * (γ / ω)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      unfold betaClip
      have harg : Tendsto (fun γ : ℝ => 15 * Real.pi * (40 * (γ / ω)) / (32 * Real.sqrt 2))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using ((hq.const_mul 40).const_mul (15 * Real.pi)).div_const (32 * Real.sqrt 2)
      have hrp : ContinuousAt (fun x : ℝ => x ^ ((2 : ℝ) / 5)) 0 :=
        Real.continuousAt_rpow_const 0 ((2 : ℝ) / 5) (Or.inr (by norm_num))
      have hcomp := hrp.tendsto.comp harg
      rw [Real.zero_rpow (by norm_num : ((2 : ℝ) / 5) ≠ 0)] at hcomp
      exact hcomp
    have hsqrt : Tendsto (fun γ : ℝ => Real.sqrt (2 * γ * T)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hcomp := (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp hγT
      rw [Real.sqrt_zero] at hcomp
      exact hcomp
    have hsum := (((((hq.const_mul 40).add (hγT.const_mul 2)).add hbeta).const_mul (2 * Real.pi)).add
      (hsqrt.const_mul 2)).add hγT
    simpa using hsum
  have hev_small : ∀ᶠ γ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      2 * Real.pi * (40 * (γ / ω) + 2 * (2 * γ * T) + betaClip (40 * (γ / ω))) +
        2 * Real.sqrt (2 * γ * T) + 2 * γ * T ≤ Real.pi :=
    hsmall_tend.eventually (ge_mem_nhds Real.pi_pos)
  have hev_q : ∀ᶠ γ in nhdsWithin (0 : ℝ) (Set.Ioi 0), γ / ω < 1 / 16 :=
    (by simpa using tendsto_id_nhdsGT_zero.div_const ω :
      Tendsto (fun γ : ℝ => γ / ω) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  have hev_pos : ∀ᶠ γ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < γ :=
    eventually_nhdsWithin_of_forall (fun _ h => h)
  have hlb_top : Tendsto (fun γ : ℝ =>
      Real.pi * ω * (Real.exp (-1) * Real.sqrt (γ / ω)) / (2 * γ * T))
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have heq_ev : (fun γ : ℝ => Real.pi * ω * (Real.exp (-1) * Real.sqrt (γ / ω)) / (2 * γ * T))
        =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun γ : ℝ => (Real.pi * ω * Real.exp (-1) / (2 * T * Real.sqrt ω)) * (Real.sqrt γ)⁻¹ := by
      filter_upwards [hev_pos] with γ (hγ : 0 < γ)
      rw [Real.sqrt_div hγ.le]
      have hsγ : Real.sqrt γ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hγ)
      have hsω : Real.sqrt ω ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hω)
      have hT0 : T ≠ 0 := ne_of_gt hT
      have hγeq : γ = Real.sqrt γ * Real.sqrt γ := (Real.mul_self_sqrt hγ.le).symm
      rw [div_eq_iff (by positivity : 2 * γ * T ≠ 0)]
      calc Real.pi * ω * (Real.exp (-1) * (Real.sqrt γ / Real.sqrt ω))
          = (Real.pi * ω * Real.exp (-1) / (2 * T * Real.sqrt ω)) * (Real.sqrt γ)⁻¹ *
              (2 * (Real.sqrt γ * Real.sqrt γ) * T) := by
            field_simp [hsγ, hsω, hT0]
        _ = (Real.pi * ω * Real.exp (-1) / (2 * T * Real.sqrt ω)) * (Real.sqrt γ)⁻¹ *
              (2 * γ * T) := by rw [← hγeq]
    refine Tendsto.congr' heq_ev.symm ?_
    exact Tendsto.const_mul_atTop (by positivity) tendsto_inv_sqrt_nhdsGT_zero
  refine tendsto_atTop_mono' _ ?_ hlb_top
  filter_upwards [hev_small, hev_q, hev_pos] with γ hsm hq hγ
  set κ0 := (γ / ω) ^ ((1 : ℝ) / 4)
  set a := κ0 ^ 2
  have hq_pos : 0 < γ / ω := div_pos hγ hω
  have ha_eq : a = Real.sqrt (γ / ω) := by
    simp only [a, κ0]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((γ / ω) ^ ((1 : ℝ) / 4)) 2,
      ← Real.rpow_mul hq_pos.le]
    norm_num
  have ha_pos : 0 < a := by rw [ha_eq]; exact Real.sqrt_pos.mpr hq_pos
  have ha_lt : a < 1 / 4 := by
    rw [ha_eq, Real.sqrt_lt' (by norm_num)]
    linarith
  have ha_sq : a ^ 2 = γ / ω := by
    rw [ha_eq, Real.sq_sqrt hq_pos.le]
  set V := inertialAutocov ω γ κ0 0
  have hr0 : inertialCorr ω γ 0 = 1 := by unfold inertialCorr; simp
  have hV_eq : V = Real.exp (-a) * Real.sinh a := by
    simp only [V, inertialAutocov, hr0, mul_one, a]
  have hsinh_ge_a : a ≤ Real.sinh a := by
    have hderiv : ∀ u, HasDerivAt (fun t => Real.sinh t - t) (Real.cosh u - 1) u :=
      fun u => (Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)
    have hm : MonotoneOn (fun t => Real.sinh t - t) (Set.Icc 0 a) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 a)
        (Real.continuous_sinh.sub continuous_id).continuousOn
        (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt)
        (fun u _ => by rw [(hderiv u).deriv]; linarith [Real.one_le_cosh u])
    have := hm ⟨le_refl 0, ha_pos.le⟩ ⟨ha_pos.le, le_refl a⟩ ha_pos.le
    simp only [Real.sinh_zero, sub_self] at this
    linarith
  have hsinh_pos : 0 < Real.sinh a := lt_of_lt_of_le ha_pos hsinh_ge_a
  have hV_pos : 0 < V := by rw [hV_eq]; positivity
  have hV_lb : Real.exp (-1) * Real.sqrt (γ / ω) ≤ V := by
    rw [hV_eq, ← ha_eq]
    have hexp : Real.exp (-1) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul hexp hsinh_ge_a ha_pos.le (Real.exp_pos _).le
  have hrT : inertialCorr ω γ T = Real.exp (-γ * T) := by
    unfold inertialCorr
    have hωT : ω * T = 2 * Real.pi := by simp only [T]; field_simp [hω0]
    rw [hωT, Real.cos_two_pi, Real.sin_two_pi]; ring
  have hη_eq : onePeriodEta (inertialAutocov ω γ κ0) V T =
      1 - Real.sinh (a * Real.exp (-γ * T)) / Real.sinh a := by
    unfold onePeriodEta
    rw [hV_eq]
    simp only [inertialAutocov, hrT, a]
    rw [mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos _))]
  have hη_pos : 0 < onePeriodEta (inertialAutocov ω γ κ0) V T := by
    rw [hη_eq]
    have hexp_lt : Real.exp (-γ * T) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have ha_lt' : a * Real.exp (-γ * T) < a := by nlinarith
    have hs_lt : Real.sinh (a * Real.exp (-γ * T)) < Real.sinh a := Real.sinh_strictMono ha_lt'
    rw [sub_pos, div_lt_one hsinh_pos]
    exact hs_lt
  have hη_le : onePeriodEta (inertialAutocov ω γ κ0) V T ≤ 2 * γ * T := by
    rw [hη_eq]
    set r := Real.exp (-γ * T)
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_le : r ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h1mr : 1 - r ≤ γ * T := by have := Real.add_one_le_exp (-γ * T); linarith
    have hcosh_le2 : ∀ u ∈ Set.Icc (0 : ℝ) a, Real.cosh u ≤ 2 := by
      intro u hu
      rw [Real.cosh_eq]
      have h1 : Real.exp u ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith [hu.2])
      have h2 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h3 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.1])
      linarith
    have hmvt : Real.sinh a - Real.sinh (a * r) ≤ 2 * a * (1 - r) := by
      have hm : MonotoneOn (fun t => 2 * t - Real.sinh t) (Set.Icc 0 a) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 a)
          ((continuous_const.mul continuous_id).sub Real.continuous_sinh).continuousOn
          (fun u _ => ((hasDerivAt_const_mul_id 2 u).sub (Real.hasDerivAt_sinh u)).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            have hd : HasDerivAt (fun t => 2 * t - Real.sinh t) (2 - Real.cosh u) u :=
              (hasDerivAt_const_mul_id 2 u).sub (Real.hasDerivAt_sinh u)
            rw [hd.deriv]
            rw [interior_Icc] at hu
            linarith [hcosh_le2 u ⟨hu.1.le, hu.2.le⟩])
      have har_mem : a * r ∈ Set.Icc 0 a := ⟨by positivity, by nlinarith⟩
      have ha_mem : a ∈ Set.Icc 0 a := ⟨ha_pos.le, le_refl a⟩
      have := hm har_mem ha_mem (by nlinarith)
      linarith
    have hdiv : 1 - Real.sinh (a * r) / Real.sinh a = (Real.sinh a - Real.sinh (a * r)) / Real.sinh a := by
      field_simp [ne_of_gt hsinh_pos]
    rw [hdiv]
    calc (Real.sinh a - Real.sinh (a * r)) / Real.sinh a
        ≤ (2 * a * (1 - r)) / a := by
          have h1 : (Real.sinh a - Real.sinh (a * r)) / Real.sinh a ≤
              (2 * a * (1 - r)) / Real.sinh a := by gcongr
          have h2 : (2 * a * (1 - r)) / Real.sinh a ≤ (2 * a * (1 - r)) / a :=
            div_le_div_of_nonneg_left (by nlinarith) ha_pos hsinh_ge_a
          exact le_trans h1 h2
      _ = 2 * (1 - r) := by field_simp [ne_of_gt ha_pos]
      _ ≤ 2 * (γ * T) := by linarith
      _ = 2 * γ * T := by ring
  have hC_cont : ContinuousOn (inertialAutocov ω γ κ0) (Set.Icc 0 T) := by
    unfold inertialAutocov inertialCorr
    exact (continuous_const.mul (Real.continuous_sinh.comp (continuous_const.mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).add
         (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))))))).continuousOn
  have hδ_abs : |onePeriodDelta (inertialAutocov ω γ κ0) V ω T| ≤ 40 * (γ / ω) := by
    have hstep := abs_onePeriodDelta_le_of_unif_err hω hV_pos (by positivity : 0 ≤ 20 * (γ / ω))
      hC_cont (fun t ht => ?_)
    · linarith
    · have hratio : inertialAutocov ω γ κ0 t / V =
          Real.sinh (a * inertialCorr ω γ t) / Real.sinh a := by
        rw [hV_eq]; unfold inertialAutocov
        simp only [a]
        rw [mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos _))]
      rw [hratio]
      set r := inertialCorr ω γ t
      have hr_abs : |r| ≤ 2 := by
        calc |r| ≤ (1 + γ / ω) * Real.exp (-γ * t) := inertialCorr_abs_le hω hγ
          _ ≤ (1 + 1 / 16) * 1 := by
              gcongr
              exact Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
          _ ≤ 2 := by norm_num
      have har_abs : |a * r| ≤ 2 := by
        rw [abs_mul, abs_of_pos ha_pos]; nlinarith
      have h1 : |Real.sinh (a * r) - a * r| ≤ (a * 2) ^ 3 := by
        calc |Real.sinh (a * r) - a * r| ≤ |a * r| ^ 3 := abs_sinh_sub_self_le_cube har_abs
          _ ≤ (a * 2) ^ 3 := by
              gcongr; rw [abs_mul, abs_of_pos ha_pos]; nlinarith
      have h2 : |Real.sinh a - a| ≤ a ^ 3 := by
        have := abs_sinh_sub_self_le_cube (x := a) (by rw [abs_of_pos ha_pos]; linarith)
        rwa [abs_of_pos ha_pos] at this
      have hdiff1 : |Real.sinh (a * r) / Real.sinh a - r| ≤ 10 * a ^ 2 := by
        have heq : Real.sinh (a * r) / Real.sinh a - r =
            ((Real.sinh (a * r) - a * r) - r * (Real.sinh a - a)) / Real.sinh a := by
          field_simp [ne_of_gt hsinh_pos]; ring
        rw [heq, abs_div, abs_of_pos hsinh_pos]
        have hnum : |(Real.sinh (a * r) - a * r) - r * (Real.sinh a - a)| ≤ 10 * a ^ 3 := by
          calc |(Real.sinh (a * r) - a * r) - r * (Real.sinh a - a)|
              ≤ |Real.sinh (a * r) - a * r| + |r * (Real.sinh a - a)| := abs_sub _ _
            _ = |Real.sinh (a * r) - a * r| + |r| * |Real.sinh a - a| := by rw [abs_mul]
            _ ≤ (a * 2) ^ 3 + 2 * a ^ 3 := by gcongr
            _ = 10 * a ^ 3 := by ring
        calc |(Real.sinh (a * r) - a * r) - r * (Real.sinh a - a)| / Real.sinh a
            ≤ (10 * a ^ 3) / a := by
              have hA : |(Real.sinh (a * r) - a * r) - r * (Real.sinh a - a)| / Real.sinh a ≤
                  (10 * a ^ 3) / Real.sinh a := by gcongr
              have hB : (10 * a ^ 3) / Real.sinh a ≤ (10 * a ^ 3) / a :=
                div_le_div_of_nonneg_left (by positivity) ha_pos hsinh_ge_a
              exact le_trans hA hB
          _ = 10 * a ^ 2 := by field_simp [ne_of_gt ha_pos]
      have hdiff2 : |r - Real.cos (ω * t)| ≤ 10 * (γ / ω) := by
        have heq : r - Real.cos (ω * t) =
            -(1 - Real.exp (-γ * t)) * Real.cos (ω * t) +
            (γ / ω) * (Real.exp (-γ * t) * Real.sin (ω * t)) := by
          simp only [r, inertialCorr]; ring
        rw [heq]
        have hgt_nn : 0 ≤ γ * t := mul_nonneg hγ.le ht.1
        have hgt_le : γ * t ≤ γ * T := mul_le_mul_of_nonneg_left ht.2 hγ.le
        have h1mr : 1 - Real.exp (-γ * t) ≤ γ * T := by
          have h1e := Real.add_one_le_exp (-γ * t)
          linarith
        have h1mr_nn : 0 ≤ 1 - Real.exp (-γ * t) := by
          have hle1 : Real.exp (-γ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          linarith
        have hexp_le1 : Real.exp (-γ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hγT_eq : γ * T = 2 * Real.pi * (γ / ω) := by simp only [T]; ring
        have hpi_le : Real.pi < 4 := Real.pi_lt_four
        have hcomb_bound : (2 * Real.pi + 1) * (γ / ω) ≤ 10 * (γ / ω) :=
          mul_le_mul_of_nonneg_right (by linarith) hq_pos.le
        calc |-(1 - Real.exp (-γ * t)) * Real.cos (ω * t) +
              (γ / ω) * (Real.exp (-γ * t) * Real.sin (ω * t))|
            ≤ |-(1 - Real.exp (-γ * t)) * Real.cos (ω * t)| +
              |(γ / ω) * (Real.exp (-γ * t) * Real.sin (ω * t))| := abs_add_le _ _
          _ = (1 - Real.exp (-γ * t)) * |Real.cos (ω * t)| +
              (γ / ω) * (Real.exp (-γ * t) * |Real.sin (ω * t)|) := by
              rw [abs_mul, abs_neg, abs_of_nonneg h1mr_nn, abs_mul, abs_of_pos hq_pos,
                abs_mul, abs_of_pos (Real.exp_pos _)]
          _ ≤ (γ * T) * 1 + (γ / ω) * (1 * 1) := by
              gcongr
              · exact Real.abs_cos_le_one _
              · exact Real.abs_sin_le_one _
          _ = (2 * Real.pi + 1) * (γ / ω) := by rw [hγT_eq]; ring
          _ ≤ 10 * (γ / ω) := hcomb_bound
      calc |Real.sinh (a * r) / Real.sinh a - Real.cos (ω * t)|
          = |(Real.sinh (a * r) / Real.sinh a - r) + (r - Real.cos (ω * t))| := by ring_nf
        _ ≤ |Real.sinh (a * r) / Real.sinh a - r| + |r - Real.cos (ω * t)| := abs_add_le _ _
        _ ≤ 10 * a ^ 2 + 10 * (γ / ω) := add_le_add hdiff1 hdiff2
        _ = 20 * (γ / ω) := by rw [ha_sq]; ring
  have hclip := clippedWitnessRHS_lower_of_small_params hω hV_pos hη_pos hη_le hδ_abs
    (by positivity : 0 < 2 * γ * T) (by positivity : 0 ≤ 40 * (γ / ω)) hsm
  refine le_trans ?_ hclip
  gcongr

/-! ### Theorem 4(1): Thermally Reset Classical Harmonic Oscillator -/

theorem thm_4_scope_reset_harmonic_oscillator_proof (ω : ℝ) (hω : 0 < ω) :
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
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hpolar : ∀ t : ℝ, (1 / (2 * Real.pi)) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.cos (θ - ω * t) =
      (1 / 2 : ℝ) * Real.cos (ω * t) := by
    intro t
    have hpt : ∀ θ : ℝ, Real.cos θ * Real.cos (θ - ω * t) =
        (1 / 2 : ℝ) * Real.cos (ω * t) + (1 / 2 : ℝ) * Real.cos (2 * θ - ω * t) := by
      intro θ
      have h1 := Real.cos_sub θ (θ - ω * t)
      have h2 := Real.cos_add θ (θ - ω * t)
      have ha1 : θ - (θ - ω * t) = ω * t := by ring
      have ha2 : θ + (θ - ω * t) = 2 * θ - ω * t := by ring
      rw [ha1] at h1; rw [ha2] at h2
      linarith
    simp_rw [hpt]
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun x : ℝ => (1 / 4 : ℝ) * Real.sin (2 * x - ω * t))
          ((1 / 2 : ℝ) * Real.cos (2 * θ - ω * t)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x : ℝ => 2 * x - ω * t) 2 θ := by
        have ha := (hasDerivAt_const_mul_id 2 θ).sub (hasDerivAt_const θ (ω * t))
        rwa [sub_zero] at ha
      have h2 := ((Real.hasDerivAt_sin (2 * θ - ω * t)).comp θ h1).const_mul (1 / 4 : ℝ)
      have hval : (1 / 4 : ℝ) * (Real.cos (2 * θ - ω * t) * 2) =
          (1 / 2 : ℝ) * Real.cos (2 * θ - ω * t) := by ring
      rwa [hval] at h2
    have hint2 : IntervalIntegrable (fun θ => (1 / 2 : ℝ) * Real.cos (2 * θ - ω * t))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).sub continuous_const))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add intervalIntegrable_const hint2,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2]
    have hper : 2 * (2 * Real.pi) - ω * t = (2 * 0 - ω * t) + ((2 : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    have hsin : Real.sin (2 * (2 * Real.pi) - ω * t) = Real.sin (2 * 0 - ω * t) := by
      rw [hper, Real.sin_add_int_mul_two_pi]
    rw [hsin, sub_self, add_zero]
    field_simp [ne_of_gt Real.pi_pos]
  have hpsd : ∀ γ : ℝ, 0 < γ →
      2 * ∫ t in Set.Ioi (0 : ℝ), resetOscAutocov ω γ t * Real.cos (ω * t) =
        (1 / 2 : ℝ) * (1 / γ + γ / (γ ^ 2 + 4 * ω ^ 2)) ∧
      1 / (2 * γ) ≤ 2 * ∫ t in Set.Ioi (0 : ℝ), resetOscAutocov ω γ t * Real.cos (ω * t) := by
    intro γ hγ
    have heq : 2 * ∫ t in Set.Ioi (0 : ℝ), resetOscAutocov ω γ t * Real.cos (ω * t) =
        (1 / 2 : ℝ) * (1 / γ + γ / (γ ^ 2 + 4 * ω ^ 2)) := by
      have hpull : (fun t => resetOscAutocov ω γ t * Real.cos (ω * t)) =
          fun t => (1 / 2 : ℝ) * ((Real.exp (-γ * t) * Real.cos (ω * t)) * Real.cos (ω * t)) := by
        ext t; unfold resetOscAutocov; ring
      rw [hpull, integral_const_mul, ← mul_assoc, mul_comm 2 (1 / 2 : ℝ), mul_assoc,
        two_mul_integral_exp_cos_sq hγ]
    refine ⟨heq, ?_⟩
    rw [heq]
    have hpos : 0 ≤ γ / (γ ^ 2 + 4 * ω ^ 2) := by positivity
    linarith [show (1 / 2 : ℝ) * (1 / γ) = 1 / (2 * γ) by ring]
  refine ⟨hpolar, hpsd, ?_, ?_⟩
  · refine tendsto_atTop_mono' _
      (eventually_nhdsWithin_of_forall fun γ hγ => (hpsd γ hγ).2) ?_
    have hrew : (fun γ : ℝ => 1 / (2 * γ)) = fun γ => (1 / 2 : ℝ) * γ⁻¹ := by ext γ; ring
    rw [hrew]
    exact Tendsto.const_mul_atTop (by norm_num) tendsto_inv_nhdsGT_zero
  · exact tendsto_clippedWitnessRHS_dampedCosine (by norm_num) hω

/-! ### Theorem 4(2): Continuous Inertial Underdamped Langevin Oscillator -/

theorem thm_4_scope_inertial_langevin_oscillator_proof (ω : ℝ) (hω : 0 < ω) :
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
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hfund : ∀ γ : ℝ, 0 < γ →
      2 * ∫ t in Set.Ioi (0 : ℝ), inertialCorr ω γ t * Real.cos (ω * t) =
        1 / γ + 3 * γ / (γ ^ 2 + 4 * ω ^ 2) ∧
      1 / γ ≤ 2 * ∫ t in Set.Ioi (0 : ℝ), inertialCorr ω γ t * Real.cos (ω * t) := by
    intro γ hγ
    have heq : 2 * ∫ t in Set.Ioi (0 : ℝ), inertialCorr ω γ t * Real.cos (ω * t) =
        1 / γ + 3 * γ / (γ ^ 2 + 4 * ω ^ 2) := by
      rw [two_mul_integral_inertialCorr_cos hω hγ ω]
      have hγ0 : γ ≠ 0 := ne_of_gt hγ
      have hsub : ω - ω = 0 := sub_self ω
      have hadd : (ω + ω) ^ 2 = 4 * ω ^ 2 := by ring
      have hd : γ ^ 2 + 4 * ω ^ 2 ≠ 0 := by positivity
      rw [hsub, hadd]
      field_simp [hγ0, hd]
      ring
    refine ⟨heq, ?_⟩
    rw [heq]
    have : 0 ≤ 3 * γ / (γ ^ 2 + 4 * ω ^ 2) := by positivity
    linarith
  have hodd : ∀ γ : ℝ, 0 < γ → ∀ m : ℕ,
      0 ≤ 2 * ∫ t in Set.Ioi (0 : ℝ), (inertialCorr ω γ t) ^ (2 * m + 1) * Real.cos (ω * t) :=
    fun γ hγ m => mul_nonneg (by norm_num) (inertialCorr_pow_psd_nonneg hω hγ (2 * m))
  have hsinh_lb : ∀ γ κ0 : ℝ, 0 < γ → 0 < κ0 →
      Real.exp (-(κ0 ^ 2)) * κ0 ^ 2 / γ ≤
        2 * ∫ t in Set.Ioi (0 : ℝ), inertialAutocov ω γ κ0 t * Real.cos (ω * t) :=
    fun γ κ0 hγ hκ0 => inertial_sinh_psd_lower hω hγ hκ0 (hfund γ hγ).2
  refine ⟨hfund, hodd, hsinh_lb, ?_, inertial_clipped_tendsto_atTop hω⟩
  have hlb_top : Tendsto (fun γ : ℝ =>
      Real.exp (-(((γ / ω) ^ ((1 : ℝ) / 4)) ^ 2)) * ((γ / ω) ^ ((1 : ℝ) / 4)) ^ 2 / γ)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have hexp_tend : Tendsto (fun γ : ℝ => Real.exp (-(((γ / ω) ^ ((1 : ℝ) / 4)) ^ 2)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h1 : Tendsto (fun γ : ℝ => γ / ω) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using tendsto_id_nhdsGT_zero.div_const ω
      have h2 : Tendsto (fun γ : ℝ => (γ / ω) ^ ((1 : ℝ) / 4)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hc : ContinuousAt (fun x : ℝ => x ^ ((1 : ℝ) / 4)) 0 :=
          Real.continuousAt_rpow_const 0 ((1 : ℝ) / 4) (Or.inr (by norm_num))
        have hcomp := hc.tendsto.comp h1
        rw [Real.zero_rpow (by norm_num : ((1 : ℝ) / 4) ≠ 0)] at hcomp
        exact hcomp
      have h3 : Tendsto (fun γ : ℝ => -(((γ / ω) ^ ((1 : ℝ) / 4)) ^ 2))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using (h2.pow 2).neg
      have hcomp := (Real.continuous_exp.continuousAt (x := (0 : ℝ))).tendsto.comp h3
      rw [Real.exp_zero] at hcomp
      exact hcomp
    have hfac_top : Tendsto (fun γ : ℝ => ((γ / ω) ^ ((1 : ℝ) / 4)) ^ 2 / γ)
        (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      have heq_ev : (fun γ : ℝ => ((γ / ω) ^ ((1 : ℝ) / 4)) ^ 2 / γ) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
          fun γ : ℝ => (1 / Real.sqrt ω) * (Real.sqrt γ)⁻¹ := by
        filter_upwards [eventually_nhdsWithin_of_forall (fun _ h => h)] with γ (hγ : 0 < γ)
        have hsq : ((γ / ω) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (γ / ω) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((γ / ω) ^ ((1 : ℝ) / 4)) 2,
            ← Real.rpow_mul (by positivity)]
          norm_num
        rw [hsq, Real.sqrt_div hγ.le]
        have hsγ : Real.sqrt γ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hγ)
        have hsω : Real.sqrt ω ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hω)
        have hγeq : γ = Real.sqrt γ * Real.sqrt γ := (Real.mul_self_sqrt hγ.le).symm
        rw [div_eq_iff (ne_of_gt hγ)]
        calc Real.sqrt γ / Real.sqrt ω
            = (1 / Real.sqrt ω) * (Real.sqrt γ)⁻¹ * (Real.sqrt γ * Real.sqrt γ) := by
              field_simp [hsγ, hsω]
          _ = (1 / Real.sqrt ω) * (Real.sqrt γ)⁻¹ * γ := by rw [← hγeq]
      refine Tendsto.congr' heq_ev.symm ?_
      exact Tendsto.const_mul_atTop (by positivity) tendsto_inv_sqrt_nhdsGT_zero
    have hmul := Tendsto.pos_mul_atTop zero_lt_one hexp_tend hfac_top
    exact hmul.congr (fun γ => by ring)
  refine tendsto_atTop_mono' _ ?_ hlb_top
  filter_upwards [eventually_nhdsWithin_of_forall (fun _ h => h)] with γ (hγ : 0 < γ)
  exact hsinh_lb γ ((γ / ω) ^ ((1 : ℝ) / 4)) hγ (Real.rpow_pos_of_pos (div_pos hγ hω) _)

/-! ### Theorem 4(3): Equilibrium Thermal-Reset Quantum Qubit -/

theorem thm_4_scope_thermal_reset_qubit_proof
    (ω p0 p1 : ℝ) (hω : 0 < ω) (_hp0 : 0 < p0) (_hp1 : 0 < p1) (hp : p0 + p1 = 1) :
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
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hpC : (p0 : ℂ) + (p1 : ℂ) = 1 := by exact_mod_cast hp
  have hmain : ∀ γ : ℝ, 0 < γ →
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
          (Real.exp (-γ * t) * Real.cos (ω * t)) * Real.cos (ω * t) := by
    intro γ hγ
    have hstat : qubitGKLS ω γ p0 p1 (qubitThermal p0 p1) = 0 := by
      unfold qubitGKLS qubitThermal pauliZ
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, hpC] <;> ring
    have hcomm : (((ω / 2 : ℝ) : ℂ) • pauliZ) * qubitThermal p0 p1 =
        qubitThermal p0 p1 * (((ω / 2 : ℝ) : ℂ) • pauliZ) := by
      unfold qubitThermal pauliZ
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    have hzero : qubitPauliXEvol ω γ 0 = pauliX := by
      unfold qubitPauliXEvol
      simp
    have hderiv : ∀ t : ℝ, HasDerivAt (qubitPauliXEvol ω γ)
        (qubitGKLSAdj ω γ p0 p1 (qubitPauliXEvol ω γ t)) t := by
      intro t
      have h1 : HasDerivAt (fun s => Real.exp (-γ * s) * Real.cos (ω * s))
          ((-γ * Real.exp (-γ * t)) * Real.cos (ω * t) +
            Real.exp (-γ * t) * (-Real.sin (ω * t) * ω)) t := by
        have ha : HasDerivAt (fun s => Real.exp (-γ * s)) (Real.exp (-γ * t) * (-γ)) t :=
          (Real.hasDerivAt_exp _).comp t (hasDerivAt_const_mul_id (-γ) t)
        have hb : HasDerivAt (fun s => Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
          (Real.hasDerivAt_cos _).comp t (hasDerivAt_const_mul_id ω t)
        convert ha.mul hb using 1; ring
      have h2 : HasDerivAt (fun s => Real.exp (-γ * s) * Real.sin (ω * s))
          ((-γ * Real.exp (-γ * t)) * Real.sin (ω * t) +
            Real.exp (-γ * t) * (Real.cos (ω * t) * ω)) t := by
        have ha : HasDerivAt (fun s => Real.exp (-γ * s)) (Real.exp (-γ * t) * (-γ)) t :=
          (Real.hasDerivAt_exp _).comp t (hasDerivAt_const_mul_id (-γ) t)
        have hb : HasDerivAt (fun s => Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
          (Real.hasDerivAt_sin _).comp t (hasDerivAt_const_mul_id ω t)
        convert ha.mul hb using 1; ring
      have h1C : HasDerivAt (fun s => ((Real.exp (-γ * s) * Real.cos (ω * s) : ℝ) : ℂ))
          (((-γ * Real.exp (-γ * t) * Real.cos (ω * t) -
              ω * Real.exp (-γ * t) * Real.sin (ω * t) : ℝ) : ℂ)) t := by
        have := h1.ofReal_comp
        convert this using 1; push_cast; ring
      have h2C : HasDerivAt (fun s => ((Real.exp (-γ * s) * Real.sin (ω * s) : ℝ) : ℂ))
          (((-γ * Real.exp (-γ * t) * Real.sin (ω * t) +
              ω * Real.exp (-γ * t) * Real.cos (ω * t) : ℝ) : ℂ)) t := by
        have := h2.ofReal_comp
        convert this using 1; push_cast; ring
      have hRHS :
          (((-γ * Real.exp (-γ * t) * Real.cos (ω * t) -
              ω * Real.exp (-γ * t) * Real.sin (ω * t) : ℝ) : ℂ)) • pauliX -
          (((-γ * Real.exp (-γ * t) * Real.sin (ω * t) +
              ω * Real.exp (-γ * t) * Real.cos (ω * t) : ℝ) : ℂ)) • pauliY =
          qubitGKLSAdj ω γ p0 p1 (qubitPauliXEvol ω γ t) := by
        unfold qubitGKLSAdj qubitPauliXEvol qubitThermal pauliX pauliY pauliZ
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_two] <;>
          ring_nf <;> simp [Complex.I_sq] <;> ring
      rw [← hRHS]
      exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => by
        fin_cases i <;> fin_cases j <;> dsimp only
        · simpa [qubitPauliXEvol, pauliX, pauliY] using hasDerivAt_const t (0 : ℂ)
        · have hsub := h1C.add (h2C.mul_const Complex.I)
          convert hsub using 1
          · ext s; simp [qubitPauliXEvol, pauliX, pauliY]
          · simp [pauliX, pauliY]
        · have hsub := h1C.sub (h2C.mul_const Complex.I)
          convert hsub using 1
          · ext s; simp [qubitPauliXEvol, pauliX, pauliY]
          · simp [pauliX, pauliY]
        · simpa [qubitPauliXEvol, pauliX, pauliY] using hasDerivAt_const t (0 : ℂ)
    have hcorr : ∀ t : ℝ, qubitSymCorr p0 p1 (qubitPauliXEvol ω γ t) =
        Real.exp (-γ * t) * Real.cos (ω * t) := by
      intro t
      unfold qubitSymCorr qubitPauliXEvol qubitThermal pauliX pauliY
      have htr : Matrix.trace
          (!![(p0 : ℂ), 0; 0, (p1 : ℂ)] *
            (!![0, 1; 1, 0] *
              (((Real.exp (-γ * t) * Real.cos (ω * t) : ℝ) : ℂ) • !![0, 1; 1, 0] -
               ((Real.exp (-γ * t) * Real.sin (ω * t) : ℝ) : ℂ) • !![0, -Complex.I; Complex.I, 0]) +
             (((Real.exp (-γ * t) * Real.cos (ω * t) : ℝ) : ℂ) • !![0, 1; 1, 0] -
              ((Real.exp (-γ * t) * Real.sin (ω * t) : ℝ) : ℂ) • !![0, -Complex.I; Complex.I, 0]) *
              !![0, 1; 1, 0])) =
          ((2 * (p0 + p1) * (Real.exp (-γ * t) * Real.cos (ω * t)) : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
          Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        push_cast; ring
      rw [htr, Complex.ofReal_re, hp]
      ring
    have hpsd := two_mul_integral_exp_cos_sq (ω := ω) hγ
    have hlb : 1 / γ ≤ 2 * ∫ t in Set.Ioi (0 : ℝ),
        (Real.exp (-γ * t) * Real.cos (ω * t)) * Real.cos (ω * t) := by
      rw [hpsd]
      have : 0 ≤ γ / (γ ^ 2 + 4 * ω ^ 2) := by positivity
      linarith
    exact ⟨hstat, hcomm, hzero, hderiv, hcorr, hpsd, hlb⟩
  refine ⟨hmain, ?_, ?_⟩
  · refine tendsto_atTop_mono' _
      (eventually_nhdsWithin_of_forall fun γ hγ => (hmain γ hγ).2.2.2.2.2.2) ?_
    change Tendsto (fun γ : ℝ => 1 / γ) (nhdsWithin 0 (Set.Ioi 0)) atTop
    have hrew : (fun γ : ℝ => 1 / γ) = fun γ => γ⁻¹ := by ext γ; exact one_div γ
    rw [hrew]
    exact tendsto_inv_nhdsGT_zero
  · have h := tendsto_clippedWitnessRHS_dampedCosine (V := 1) one_pos hω
    simpa [one_mul] using h

end ClockBounds
