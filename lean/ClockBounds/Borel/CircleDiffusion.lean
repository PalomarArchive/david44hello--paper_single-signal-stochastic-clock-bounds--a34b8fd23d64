/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ClockBounds.Defs.Core
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Continuum Binary Circle Diffusion Separation (`§5` & `§7.3`)

Proves `continuum_binary_circle_diffusion_separation`:
- Exact odd-harmonic PSD satisfies `S(ω) ≥ 8 / (π² γ)` (asymptotically sharp for Theorem 1);
- Short-time diffusivity diverges: `-C'(0^+) = +∞` and `liminf_{ν → ∞} ν² S(ν) = +∞`;
- Explicit §7.3 tail bound `≤ 16 Q / (3 π² 49999³)` for `|k| ≥ 50001`.
-/

@[expose] public section

namespace ClockBounds

open scoped BigOperators
open Filter

/-- Bijection `ℕ ≃ {n : ℤ // 0 ≤ n}`. -/
private def natEquivNonnegInt : ℕ ≃ {n : ℤ // 0 ≤ n} where
  toFun m := ⟨(m : ℤ), Int.natCast_nonneg m⟩
  invFun x := x.1.toNat
  left_inv m := by simp
  right_inv x := Subtype.ext (Int.toNat_of_nonneg x.2)

/-- Bijection `ℕ ≃ {n : ℤ // ¬ 0 ≤ n}`. -/
private def natEquivNegInt : ℕ ≃ {n : ℤ // ¬ (0 : ℤ) ≤ n} where
  toFun m := ⟨-((m : ℤ) + 1), by omega⟩
  invFun x := (-x.1 - 1).toNat
  left_inv m := by simp
  right_inv x := Subtype.ext (by
    dsimp only []
    have hx : x.1 < 0 := not_le.mp x.2
    have hnn : 0 ≤ -x.1 - 1 := by omega
    rw [Int.toNat_of_nonneg hnn]; omega)

private lemma summable_int_iff (f : ℤ → ℝ) :
    Summable f ↔ Summable (fun m : ℕ => f (m : ℤ)) ∧ Summable (fun m : ℕ => f (-((m : ℤ) + 1))) := by
  rw [← summable_subtype_and_compl (s := {n : ℤ | 0 ≤ n})]
  exact and_congr (natEquivNonnegInt.summable_iff.symm) (natEquivNegInt.summable_iff.symm)

private lemma tsum_int_split {f : ℤ → ℝ}
    (h1 : Summable (fun m : ℕ => f (m : ℤ)))
    (h2 : Summable (fun m : ℕ => f (-((m : ℤ) + 1)))) :
    ∑' n : ℤ, f n = (∑' m : ℕ, f (m : ℤ)) + (∑' m : ℕ, f (-((m : ℤ) + 1))) := by
  have hs1 : Summable (fun x : {n : ℤ // n ∈ {n : ℤ | 0 ≤ n}} => f x.1) :=
    natEquivNonnegInt.summable_iff.mp h1
  have hs2 : Summable (fun x : {n : ℤ // n ∈ ({n : ℤ | 0 ≤ n} : Set ℤ)ᶜ} => f x.1) :=
    natEquivNegInt.summable_iff.mp h2
  rw [← hs1.tsum_add_tsum_compl hs2]
  have e1 : (∑' x : {n : ℤ // 0 ≤ n}, f x.1) = ∑' m : ℕ, f (m : ℤ) :=
    (natEquivNonnegInt.tsum_eq (fun x : {n : ℤ // 0 ≤ n} => f x.1)).symm
  have e2 : (∑' x : {n : ℤ // ¬ (0 : ℤ) ≤ n}, f x.1) = ∑' m : ℕ, f (-((m : ℤ) + 1)) :=
    (natEquivNegInt.tsum_eq (fun x : {n : ℤ // ¬ (0 : ℤ) ≤ n} => f x.1)).symm
  exact congr_arg₂ (· + ·) e1 e2

private lemma tsum_nat_shift_zero {f : ℕ → ℝ} (N : ℕ) (hf : Summable f)
    (h0 : ∀ k < N, f k = 0) : ∑' k : ℕ, f k = ∑' m : ℕ, f (m + N) := by
  have h1 := hf.sum_add_tsum_nat_add N
  have hsum : ∑ k ∈ Finset.range N, f k = 0 :=
    Finset.sum_eq_zero fun k hk => h0 k (Finset.mem_range.mp hk)
  rw [hsum, zero_add] at h1
  exact h1.symm

private lemma summable_inv_odd_sq :
    Summable (fun n : ℤ => (1 : ℝ) / (((2 * n + 1 : ℤ) : ℝ) ^ 2)) := by
  have hnat : Summable (fun m : ℕ => (1 : ℝ) / ((m : ℝ) ^ 2)) := by
    simp [one_div]
  rw [summable_int_iff]
  constructor
  · refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
      (hnat.comp_injective Nat.succ_injective)
    apply one_div_le_one_div_of_le (by positivity)
    have h1 : ((m.succ : ℝ)) ≤ ((2 * (m : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
    nlinarith [show (0 : ℝ) ≤ m.succ by positivity]
  · refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
      (hnat.comp_injective Nat.succ_injective)
    apply one_div_le_one_div_of_le (by positivity)
    have h1 : ((m.succ : ℝ)) ≤ -((2 * (-((m : ℤ) + 1)) + 1 : ℤ) : ℝ) := by push_cast; linarith
    nlinarith [show (0 : ℝ) ≤ m.succ by positivity]

private lemma circleDiffusionPSDTerm_nonneg {ω γ : ℝ} (hγ : 0 < γ) (ν : ℝ) (n : ℤ) :
    0 ≤ circleDiffusionPSDTerm ω γ ν n := by
  unfold circleDiffusionPSDTerm
  positivity

private lemma circleDiffusionPSD_summable {ω γ : ℝ} (hγ : 0 < γ) (ν : ℝ) :
    Summable (circleDiffusionPSDTerm ω γ ν) := by
  refine Summable.of_nonneg_of_le (circleDiffusionPSDTerm_nonneg hγ ν) (fun n => ?_)
    (summable_inv_odd_sq.mul_left (8 / (Real.pi ^ 2 * γ)))
  unfold circleDiffusionPSDTerm
  set k : ℝ := ((2 * n + 1 : ℤ) : ℝ)
  have hk_ne : k ≠ 0 := by
    simp only [k]; exact_mod_cast (show (2 * n + 1 : ℤ) ≠ 0 by omega)
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk_ne
  have hden : γ ^ 2 * k ^ 4 ≤ (ν - k * ω) ^ 2 + γ ^ 2 * k ^ 4 := by nlinarith [sq_nonneg (ν - k * ω)]
  have h1 : 2 * γ * k ^ 2 / ((ν - k * ω) ^ 2 + γ ^ 2 * k ^ 4) ≤ 2 * γ * k ^ 2 / (γ ^ 2 * k ^ 4) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have h2 : 4 / (Real.pi ^ 2 * k ^ 2) * (2 * γ * k ^ 2 / (γ ^ 2 * k ^ 4)) =
      8 / (Real.pi ^ 2 * γ) * (1 / k ^ 2) * (1 / k ^ 2) := by
    field_simp [ne_of_gt Real.pi_pos, ne_of_gt hγ, hk_ne]; ring
  have hk_ge1 : (1 : ℝ) ≤ k ^ 2 := by
    have hZ : (1 : ℤ) ≤ |2 * n + 1| := by
      rcases le_or_gt 0 (2 * n + 1) with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_neg h]; omega
    have hR : (1 : ℝ) ≤ |k| := by simp only [k]; exact_mod_cast hZ
    nlinarith [sq_abs k]
  have hinv_le1 : 1 / k ^ 2 ≤ 1 := (div_le_one hk2_pos).mpr hk_ge1
  have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 / (Real.pi ^ 2 * k ^ 2))
  nlinarith [show 0 ≤ 8 / (Real.pi ^ 2 * γ) * (1 / k ^ 2) by positivity]

private lemma circleDiffusionAutocov_summable (ω γ t : ℝ) (ht : 0 ≤ t) (hγ : 0 < γ) :
    Summable (fun n : ℤ =>
      let k : ℝ := ((2 * n + 1 : ℤ) : ℝ)
      (4 / (Real.pi ^ 2 * k ^ 2)) * Real.exp (-γ * k ^ 2 * t) * Real.cos (k * ω * t)) := by
  refine Summable.of_norm_bounded (summable_inv_odd_sq.mul_left (4 / Real.pi ^ 2)) fun n => ?_
  set k : ℝ := ((2 * n + 1 : ℤ) : ℝ)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 / (Real.pi ^ 2 * k ^ 2)),
      abs_of_pos (Real.exp_pos _)]
  have hexp_arg : -γ * k ^ 2 * t ≤ 0 := by
    have : 0 ≤ γ * k ^ 2 * t := by positivity
    linarith
  have hexp : Real.exp (-γ * k ^ 2 * t) ≤ 1 := Real.exp_le_one_iff.mpr hexp_arg
  have hcos : |Real.cos (k * ω * t)| ≤ 1 := Real.abs_cos_le_one _
  have hrew : 4 / (Real.pi ^ 2 * k ^ 2) = 4 / Real.pi ^ 2 * (1 / k ^ 2) := by ring
  rw [hrew]
  have hm1 : Real.exp (-γ * k ^ 2 * t) * |Real.cos (k * ω * t)| ≤ 1 := by
    calc Real.exp (-γ * k ^ 2 * t) * |Real.cos (k * ω * t)|
        ≤ 1 * 1 := mul_le_mul hexp hcos (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  calc 4 / Real.pi ^ 2 * (1 / k ^ 2) * Real.exp (-γ * k ^ 2 * t) * |Real.cos (k * ω * t)|
      = 4 / Real.pi ^ 2 * (1 / k ^ 2) * (Real.exp (-γ * k ^ 2 * t) * |Real.cos (k * ω * t)|) := by ring
    _ ≤ 4 / Real.pi ^ 2 * (1 / k ^ 2) * 1 := mul_le_mul_of_nonneg_left hm1 (by positivity)
    _ = 4 / Real.pi ^ 2 * (1 / k ^ 2) := mul_one _

/-- Public statement #16 (`continuum_binary_circle_diffusion_separation`, `§5` & `§7.3`). -/
theorem continuum_binary_circle_diffusion_separation_proof :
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
      16 * Q / (3 * Real.pi ^ 2 * (49999 : ℝ) ^ 3)) := by
  constructor
  · intro ω γ hω hγ
    refine ⟨?_, ?_, ?_⟩
    · -- 1. S(ω) ≥ 8 / (π² γ) from the single n = 0 (k = 1) term
      have hterm0 : circleDiffusionPSDTerm ω γ ω 0 = 8 / (Real.pi ^ 2 * γ) := by
        unfold circleDiffusionPSDTerm
        simp only [mul_zero, zero_add, Int.cast_one, one_pow, mul_one, one_mul, sub_self,
          zero_pow (by norm_num : 2 ≠ 0), zero_add]
        field_simp [ne_of_gt Real.pi_pos, ne_of_gt hγ]; ring
      rw [← hterm0]
      exact (circleDiffusionPSD_summable hγ ω).le_tsum 0 (fun n _ => circleDiffusionPSDTerm_nonneg hγ ω n)
    · -- 2. -C'(0^+) = +∞ via finite partial sums of nonnegative terms
      intro M
      obtain ⟨K, hK⟩ := exists_nat_gt ((max M 0 + 1) * Real.pi ^ 2 / (4 * γ))
      have hK_bound : M + 1 < (K : ℝ) * (4 * γ / Real.pi ^ 2) := by
        have h1 := mul_lt_mul_of_pos_right hK (show 0 < 4 * γ / Real.pi ^ 2 by positivity)
        have h2 : (max M 0 + 1) * Real.pi ^ 2 / (4 * γ) * (4 * γ / Real.pi ^ 2) = max M 0 + 1 := by
          field_simp [ne_of_gt Real.pi_pos, ne_of_gt hγ]
        linarith [le_max_left M 0]
      let finSet : Finset ℤ := (Finset.range K).map ⟨fun m : ℕ => (m : ℤ), fun _ _ h => Int.ofNat.inj h⟩
      let term : ℤ → ℝ → ℝ := fun n t =>
        let k : ℝ := (2 * n + 1 : ℤ)
        (4 / (Real.pi ^ 2 * k ^ 2)) * (1 - Real.exp (-γ * k ^ 2 * t) * Real.cos (k * ω * t))
      have hterm_deriv : ∀ n : ℤ,
          Tendsto (fun t : ℝ => term n t / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * γ / Real.pi ^ 2)) := by
        intro n
        set k : ℝ := ((2 * n + 1 : ℤ) : ℝ)
        have hk_ne : k ≠ 0 := by simp only [k]; exact_mod_cast (show (2 * n + 1 : ℤ) ≠ 0 by omega)
        have hd : HasDerivAt (term n) (4 * γ / Real.pi ^ 2) 0 := by
          unfold term
          have h1 : HasDerivAt (fun t : ℝ => Real.exp (-γ * k ^ 2 * t)) (-γ * k ^ 2) 0 := by
            convert ((hasDerivAt_id' (0 : ℝ)).const_mul (-γ * k ^ 2)).exp using 1; simp
          have h2 : HasDerivAt (fun t : ℝ => Real.cos (k * ω * t)) 0 0 := by
            convert ((hasDerivAt_id' (0 : ℝ)).const_mul (k * ω)).cos using 1; simp
          have h3 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (h1.mul h2)
          convert h3.const_mul (4 / (Real.pi ^ 2 * k ^ 2)) using 1
          simp only [mul_zero, Real.exp_zero, Real.cos_zero, mul_one, add_zero]
          field_simp [ne_of_gt Real.pi_pos, hk_ne]; ring
        have ht0 : term n 0 = 0 := by simp [term]
        have hslope := hd.tendsto_slope_zero_right
        simpa [ht0, div_eq_inv_mul] using hslope
      have hsum_tendsto : Tendsto (fun t : ℝ => ∑ n ∈ finSet, term n t / t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((K : ℝ) * (4 * γ / Real.pi ^ 2))) := by
        have h1 := tendsto_finsetSum finSet fun n _ => hterm_deriv n
        simpa [finSet] using h1
      have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), M < ∑ n ∈ finSet, term n t / t :=
        hsum_tendsto.eventually (Ioi_mem_nhds (a := M) (by linarith))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hδ_prop⟩ := hev
      refine ⟨δ, hδ, fun t ht => ?_⟩
      have hlt_fin : M < ∑ n ∈ finSet, term n t / t :=
        hδ_prop (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2) ht.1
      have hC_diff : circleDiffusionAutocov ω γ 0 - circleDiffusionAutocov ω γ t = ∑' n : ℤ, term n t := by
        unfold circleDiffusionAutocov
        have hs0 := circleDiffusionAutocov_summable ω γ 0 le_rfl hγ
        have hst := circleDiffusionAutocov_summable ω γ t (le_of_lt ht.1) hγ
        rw [← hs0.tsum_sub hst]
        congr 1; ext n; simp [term]; ring
      have hterm_nn : ∀ n : ℤ, 0 ≤ term n t := fun n => by
        unfold term
        set k : ℝ := ((2 * n + 1 : ℤ) : ℝ)
        apply mul_nonneg (by positivity)
        have h1 : Real.exp (-γ * k ^ 2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by
          have : 0 ≤ γ * k ^ 2 * t := by have ht0 := ht.1; positivity
          linarith)
        have h2 : Real.cos (k * ω * t) ≤ 1 := Real.cos_le_one _
        have h3 : Real.exp (-γ * k ^ 2 * t) * Real.cos (k * ω * t) ≤ Real.exp (-γ * k ^ 2 * t) * 1 :=
          mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos _))
        linarith
      have hterm_summ : Summable (fun n : ℤ => term n t) := by
        have hs0 := circleDiffusionAutocov_summable ω γ 0 le_rfl hγ
        have hst := circleDiffusionAutocov_summable ω γ t (le_of_lt ht.1) hγ
        refine (hs0.sub hst).congr fun n => ?_
        simp [term]; ring
      have hsum_le : ∑ n ∈ finSet, term n t ≤ ∑' n : ℤ, term n t :=
        hterm_summ.sum_le_tsum finSet (fun n _ => hterm_nn n)
      have hdiv_le : ∑ n ∈ finSet, term n t / t ≤ (circleDiffusionAutocov ω γ 0 - circleDiffusionAutocov ω γ t) / t := by
        rw [← Finset.sum_div, hC_diff]
        exact div_le_div_of_nonneg_right hsum_le (le_of_lt ht.1)
      linarith
    · -- 3. liminf_{ν → ∞} ν² S(ν) = +∞ via finite partial sums
      intro M
      obtain ⟨K, hK⟩ := exists_nat_gt ((max M 0 + 1) * Real.pi ^ 2 / (8 * γ))
      have hK_bound : M + 1 < (K : ℝ) * (8 * γ / Real.pi ^ 2) := by
        have h1 := mul_lt_mul_of_pos_right hK (show 0 < 8 * γ / Real.pi ^ 2 by positivity)
        have h2 : (max M 0 + 1) * Real.pi ^ 2 / (8 * γ) * (8 * γ / Real.pi ^ 2) = max M 0 + 1 := by
          field_simp [ne_of_gt Real.pi_pos, ne_of_gt hγ]
        linarith [le_max_left M 0]
      let finSet : Finset ℤ := (Finset.range K).map ⟨fun m : ℕ => (m : ℤ), fun _ _ h => Int.ofNat.inj h⟩
      have hterm_lim : ∀ n : ℤ, Tendsto (fun ν : ℝ => ν ^ 2 * circleDiffusionPSDTerm ω γ ν n)
          atTop (nhds (8 * γ / Real.pi ^ 2)) := by
        intro n
        set k : ℝ := ((2 * n + 1 : ℤ) : ℝ)
        have hk_ne : k ≠ 0 := by simp only [k]; exact_mod_cast (show (2 * n + 1 : ℤ) ≠ 0 by omega)
        have hden_lim : Tendsto (fun ν : ℝ => (1 - k * ω / ν) ^ 2 + γ ^ 2 * k ^ 4 / ν ^ 2)
            atTop (nhds 1) := by
          have h1 : Tendsto (fun ν : ℝ => k * ω / ν) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop tendsto_id
          have h2 : Tendsto (fun ν : ℝ => γ ^ 2 * k ^ 4 / ν ^ 2) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
          simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).pow 2).add h2
        have hquot := (tendsto_const_nhds (x := 8 * γ / Real.pi ^ 2)).div hden_lim one_ne_zero
        rw [div_one] at hquot
        refine hquot.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
        simp only [Pi.div_apply, circleDiffusionPSDTerm]
        have hk_eq : ((2 * n + 1 : ℤ) : ℝ) = k := rfl
        rw [hk_eq]
        have hden_ne : (ν - k * ω) ^ 2 + γ ^ 2 * k ^ 4 ≠ 0 := by positivity
        have hden2_ne : (1 - k * ω / ν) ^ 2 + γ ^ 2 * k ^ 4 / ν ^ 2 ≠ 0 := by positivity
        field_simp [ne_of_gt hν, ne_of_gt Real.pi_pos, hk_ne, hden_ne, hden2_ne]; ring
      have hsum_lim : Tendsto (fun ν : ℝ => ∑ n ∈ finSet, ν ^ 2 * circleDiffusionPSDTerm ω γ ν n)
          atTop (nhds ((K : ℝ) * (8 * γ / Real.pi ^ 2))) := by
        simpa [finSet] using tendsto_finsetSum finSet fun n _ => hterm_lim n
      have hev := hsum_lim.eventually (Ioi_mem_nhds (a := M) (by linarith))
      rw [eventually_atTop] at hev
      obtain ⟨ν0, hν0⟩ := hev
      refine ⟨ν0, fun ν hν => ?_⟩
      have hlt_fin := hν0 ν hν
      have hle_sum : ∑ n ∈ finSet, circleDiffusionPSDTerm ω γ ν n ≤ circleDiffusionPSD ω γ ν :=
        (circleDiffusionPSD_summable hγ ν).sum_le_tsum finSet (fun n _ => circleDiffusionPSDTerm_nonneg hγ ν n)
      have hmul := mul_le_mul_of_nonneg_left hle_sum (sq_nonneg ν)
      rw [Finset.mul_sum] at hmul
      linarith
  · -- 4. Explicit §7.3 tail bound for |k| ≥ 50001 via telescoping sum
    intro Q hQ
    let f : ℤ → ℝ := fun n =>
      if (50001 : ℤ) ≤ |2 * n + 1| then
        8 * Q / (Real.pi ^ 2 * (((2 * n + 1 : ℤ) : ℝ) ^ 4 + Q ^ 2 * (((2 * n + 1 : ℤ) : ℝ) - 1) ^ 2))
      else 0
    let g : ℕ → ℝ := fun m => (1 : ℝ) / ((50001 + 2 * (m : ℝ)) ^ 4)
    have htele_step : ∀ m : ℕ, g m ≤
        (1 / 6 : ℝ) * (1 / (49999 + 2 * (m : ℝ)) ^ 3 - 1 / (50001 + 2 * (m : ℝ)) ^ 3) := by
      intro m
      set x : ℝ := 49999 + 2 * (m : ℝ)
      have hx : 0 < x := by positivity
      have hx2 : 0 < x + 2 := by positivity
      have hrew : 50001 + 2 * (m : ℝ) = x + 2 := by simp only [x]; ring
      simp only [g, hrew]
      rw [div_sub_div _ _ (ne_of_gt (pow_pos hx 3)) (ne_of_gt (pow_pos hx2 3)),
          mul_div_assoc', div_le_div_iff₀ (pow_pos hx2 4) (by positivity)]
      have hdiff : 1 * (x ^ 3 * (x + 2) ^ 3) ≤
          (1 / 6 : ℝ) * (1 * (x + 2) ^ 3 - x ^ 3 * 1) * (x + 2) ^ 4 := by
        have hpoly : (1 / 6 : ℝ) * (1 * (x + 2) ^ 3 - x ^ 3 * 1) * (x + 2) ^ 4 -
            1 * (x ^ 3 * (x + 2) ^ 3) =
            (1 / 6 : ℝ) * (x + 2) ^ 3 * (24 * x ^ 2 + 32 * x + 16) := by ring
        have hnn : 0 ≤ (1 / 6 : ℝ) * (x + 2) ^ 3 * (24 * x ^ 2 + 32 * x + 16) := by positivity
        linarith
      exact hdiff
    have htele_sum : HasSum (fun m : ℕ =>
        (1 / 6 : ℝ) * (1 / (49999 + 2 * (m : ℝ)) ^ 3 - 1 / (50001 + 2 * (m : ℝ)) ^ 3))
        (1 / (6 * (49999 : ℝ) ^ 3)) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => le_trans (by positivity : 0 ≤ g m) (htele_step m))]
      have hpart : ∀ N : ℕ, ∑ m ∈ Finset.range N,
          (1 / 6 : ℝ) * (1 / (49999 + 2 * (m : ℝ)) ^ 3 - 1 / (50001 + 2 * (m : ℝ)) ^ 3) =
          (1 / 6 : ℝ) * (1 / (49999 : ℝ) ^ 3 - 1 / (49999 + 2 * (N : ℝ)) ^ 3) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast; ring
      simp_rw [hpart]
      have hbase : Tendsto (fun N : ℕ => (49999 : ℝ) + 2 * (N : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_left atTop (49999 : ℝ) (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
      have hpow : Tendsto (fun N : ℕ => ((49999 : ℝ) + 2 * (N : ℝ)) ^ 3) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hbase
      have hlim : Tendsto (fun N : ℕ => (1 : ℝ) / (49999 + 2 * (N : ℝ)) ^ 3) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hpow
      have hsub := ((tendsto_const_nhds (x := (1 : ℝ) / (49999 : ℝ) ^ 3)).sub hlim).const_mul (1 / 6 : ℝ)
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hsub
    have hg_summ : Summable g :=
      Summable.of_nonneg_of_le (fun _ => by positivity) htele_step htele_sum.summable
    have hg_tsum : ∑' m : ℕ, g m ≤ 1 / (6 * (49999 : ℝ) ^ 3) := by
      rw [← htele_sum.tsum_eq]
      exact Summable.tsum_le_tsum htele_step hg_summ htele_sum.summable
    have hf_pos : ∀ m : ℕ, f (25000 + (m : ℤ)) ≤ (8 * Q / Real.pi ^ 2) * g m := by
      intro m
      have habs : (50001 : ℤ) ≤ |2 * (25000 + (m : ℤ)) + 1| := by
        rw [abs_of_nonneg (by omega)]; omega
      simp only [f, habs, ite_true, g]
      have hk : ((2 * (25000 + (m : ℤ)) + 1 : ℤ) : ℝ) = 50001 + 2 * (m : ℝ) := by push_cast; ring
      rw [hk]
      have hden : (50001 + 2 * (m : ℝ)) ^ 4 ≤
          (50001 + 2 * (m : ℝ)) ^ 4 + Q ^ 2 * (50001 + 2 * (m : ℝ) - 1) ^ 2 := by
        linarith [show 0 ≤ Q ^ 2 * (50001 + 2 * (m : ℝ) - 1) ^ 2 by positivity]
      have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 8 * Q)
        (by positivity : 0 < Real.pi ^ 2 * (50001 + 2 * (m : ℝ)) ^ 4)
        (mul_le_mul_of_nonneg_left hden (sq_nonneg Real.pi))
      have h2 : 8 * Q / (Real.pi ^ 2 * (50001 + 2 * (m : ℝ)) ^ 4) =
          8 * Q / Real.pi ^ 2 * (1 / (50001 + 2 * (m : ℝ)) ^ 4) := by
        rw [div_mul_div_comm, mul_one]
      linarith
    have hf_neg : ∀ m : ℕ, f (-25001 - (m : ℤ)) ≤ (8 * Q / Real.pi ^ 2) * g m := by
      intro m
      have habs : (50001 : ℤ) ≤ |2 * (-25001 - (m : ℤ)) + 1| := by
        rw [abs_of_neg (by omega)]; omega
      simp only [f, habs, ite_true, g]
      have hk : ((2 * (-25001 - (m : ℤ)) + 1 : ℤ) : ℝ) = -(50001 + 2 * (m : ℝ)) := by push_cast; ring
      rw [hk]
      have hpow4 : (-(50001 + 2 * (m : ℝ))) ^ 4 = (50001 + 2 * (m : ℝ)) ^ 4 := by ring
      rw [hpow4]
      have hden : (50001 + 2 * (m : ℝ)) ^ 4 ≤
          (50001 + 2 * (m : ℝ)) ^ 4 + Q ^ 2 * (-(50001 + 2 * (m : ℝ)) - 1) ^ 2 := by
        linarith [show 0 ≤ Q ^ 2 * (-(50001 + 2 * (m : ℝ)) - 1) ^ 2 by positivity]
      have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 8 * Q)
        (by positivity : 0 < Real.pi ^ 2 * (50001 + 2 * (m : ℝ)) ^ 4)
        (mul_le_mul_of_nonneg_left hden (sq_nonneg Real.pi))
      have h2 : 8 * Q / (Real.pi ^ 2 * (50001 + 2 * (m : ℝ)) ^ 4) =
          8 * Q / Real.pi ^ 2 * (1 / (50001 + 2 * (m : ℝ)) ^ 4) := by
        rw [div_mul_div_comm, mul_one]
      linarith
    have hf_nn : ∀ n : ℤ, 0 ≤ f n := fun n => by unfold f; split_ifs <;> positivity
    have hf_summ_pos : Summable (fun m : ℕ => f (25000 + (m : ℤ))) :=
      Summable.of_nonneg_of_le (fun m => hf_nn _) hf_pos (hg_summ.mul_left _)
    have hf_summ_neg : Summable (fun m : ℕ => f (-25001 - (m : ℤ))) :=
      Summable.of_nonneg_of_le (fun m => hf_nn _) hf_neg (hg_summ.mul_left _)
    have hf_tsum_split : ∑' n : ℤ, f n =
        (∑' m : ℕ, f (25000 + (m : ℤ))) + (∑' m : ℕ, f (-25001 - (m : ℤ))) := by
      have hf_nat_pos : Summable (fun k : ℕ => f (k : ℤ)) := by
        rw [← summable_nat_add_iff 25000]
        exact hf_summ_pos.congr fun m => by congr 1; omega
      have hf_nat_neg : Summable (fun k : ℕ => f (-((k : ℤ) + 1))) := by
        rw [← summable_nat_add_iff 25000]
        exact hf_summ_neg.congr fun m => by congr 1; omega
      have hzero1 : ∀ k : ℕ, k < 25000 → f (k : ℤ) = 0 := fun k hk => by
        unfold f
        have hlt : ¬ (50001 : ℤ) ≤ |2 * (k : ℤ) + 1| := by
          rw [abs_of_nonneg (by omega)]; omega
        simp [hlt]
      have hzero2 : ∀ k : ℕ, k < 25000 → f (-((k : ℤ) + 1)) = 0 := fun k hk => by
        unfold f
        have hlt : ¬ (50001 : ℤ) ≤ |2 * (-((k : ℤ) + 1)) + 1| := by
          rw [abs_of_neg (by omega)]; omega
        simp only [hlt, ite_false]
      rw [tsum_int_split hf_nat_pos hf_nat_neg]
      have hshift1 : ∑' k : ℕ, f (k : ℤ) = ∑' m : ℕ, f (25000 + (m : ℤ)) := by
        rw [tsum_nat_shift_zero 25000 hf_nat_pos hzero1]
        refine tsum_congr fun m => ?_
        congr 1; push_cast; ring
      have hshift2 : ∑' k : ℕ, f (-((k : ℤ) + 1)) = ∑' m : ℕ, f (-25001 - (m : ℤ)) := by
        rw [tsum_nat_shift_zero 25000 hf_nat_neg hzero2]
        refine tsum_congr fun m => ?_
        congr 1; push_cast; ring
      rw [hshift1, hshift2]
    have hsum1 : ∑' m : ℕ, f (25000 + (m : ℤ)) ≤ (8 * Q / Real.pi ^ 2) * (1 / (6 * (49999 : ℝ) ^ 3)) := by
      refine le_trans (Summable.tsum_le_tsum hf_pos hf_summ_pos (hg_summ.mul_left _)) ?_
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hg_tsum (by positivity)
    have hsum2 : ∑' m : ℕ, f (-25001 - (m : ℤ)) ≤ (8 * Q / Real.pi ^ 2) * (1 / (6 * (49999 : ℝ) ^ 3)) := by
      refine le_trans (Summable.tsum_le_tsum hf_neg hf_summ_neg (hg_summ.mul_left _)) ?_
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hg_tsum (by positivity)
    change ∑' n : ℤ, f n ≤ 16 * Q / (3 * Real.pi ^ 2 * (49999 : ℝ) ^ 3)
    rw [hf_tsum_split]
    have hfinal : 2 * ((8 * Q / Real.pi ^ 2) * (1 / (6 * (49999 : ℝ) ^ 3))) ≤
        16 * Q / (3 * Real.pi ^ 2 * (49999 : ℝ) ^ 3) := by
      have : 2 * ((8 * Q / Real.pi ^ 2) * (1 / (6 * (49999 : ℝ) ^ 3))) =
          8 * Q / (3 * Real.pi ^ 2 * (49999 : ℝ) ^ 3) := by ring
      rw [this]
      have hpos : 0 < 3 * Real.pi ^ 2 * (49999 : ℝ) ^ 3 := by positivity
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos)
    linarith

end ClockBounds
