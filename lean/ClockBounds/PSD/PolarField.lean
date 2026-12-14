/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ClockBounds.Defs.Core
public import ClockBounds.PSD.ConstantC0
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Explicit Polar Vector Field `(Φ, H, q)` and Edge-Integral Inequality (Theorem 1 Step 2)

Proves `polar_field_inequalities`:
1. Pointwise bound `|2 x + H_x(z)| - H(z) · J z ≤ C_0` (`eq:field_pointwise`);
2. Integrated logarithmic edge-integral inequality for every pair of endpoints
   `ζ_0, ζ_1 ∈ ℝ^2` and positive flows `a, b > 0` (including along and across
   the vertical seams `x = 0`), proved via the explicit continuous antiderivative `W(t)`
   and the `2 × 2` directional PSD matrix `M = I + sym ∇H - q qᵀ / (4 c²)`;
3. Symmetric-edge specialization `dot2 (H ζ_0 - H ζ_1) (ζ_1 - ζ_0) ≤ |ζ_1 - ζ_0|²`.
-/

@[expose] public section

namespace ClockBounds

open Filter

/-! ### Elementary Radial and Angular Bounds -/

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

/-! ### Part 1: Pointwise Bound (`eq:field_pointwise`) -/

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

/-! ### Part 2: Continuity on `ℝ²` and Directional Derivative PSD Off Vertical Seams -/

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

/-- Symmetric specialization (`a = b = 1`) of `polar_edge_ineq`. -/
lemma polar_edge_ineq_symm (ζ0 ζ1 : ℝ × ℝ) :
    dot2 (polarH ζ0 - polarH ζ1) (ζ1 - ζ0) ≤ normSq2 (ζ1 - ζ0) := by
  have h := polar_edge_ineq ζ0 ζ1 zero_lt_one zero_lt_one
  simpa using h

/-- Public statement #3 (`polar_field_inequalities`, Theorem 1 Step 2). -/
theorem polar_field_inequalities_proof :
    (∀ z : ℝ × ℝ, |2 * z.1 + (polarH z).1| - dot2 (polarH z) (rotJ z) ≤ C0) ∧
    (∀ (ζ0 ζ1 : ℝ × ℝ) (a b : ℝ), 0 < a → 0 < b →
      dot2 (a • polarH ζ0 - b • polarH ζ1) (ζ1 - ζ0) ≤
        (a - b) * (polarPhi ζ1 - polarPhi ζ0) +
        ((a + b) / 2) * normSq2 (ζ1 - ζ0) +
        cConst ^ 2 * (a - b) * Real.log (a / b)) ∧
    (∀ (ζ0 ζ1 : ℝ × ℝ),
      dot2 (polarH ζ0 - polarH ζ1) (ζ1 - ζ0) ≤ normSq2 (ζ1 - ζ0)) :=
  ⟨polar_pointwise_bound, fun ζ0 ζ1 _a _b ha hb => polar_edge_ineq ζ0 ζ1 ha hb, polar_edge_ineq_symm⟩

end ClockBounds
