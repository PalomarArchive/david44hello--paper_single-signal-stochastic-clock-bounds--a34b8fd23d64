/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ClockBounds.Defs.Core
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Exact Characterization and Enclosure of `C_0` (Theorem 1)

Proves `constant_C0_properties`:
- Attainment of `C_0 = max_{0 ≤ u ≤ π/2} 2(1 + 2u/π) cos u` at the unique
  `u_* ∈ (0, π/2)` solving `tan u_* = 2 / (π + 2 u_*)`;
- Closed-form majorant `C_0 ≤ 1 + √(1 + 8/π²) < 2.346`;
- Certified numerical enclosure `2.316921 < C_0 < 2.316922`.
-/

@[expose] public section

namespace ClockBounds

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

/-- Public statement #2 (`constant_C0_properties`, Theorem 1). -/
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

end ClockBounds
