/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ClockBounds.Foundations.MarkovBasic
public import ClockBounds.PSD.PolarField

/-!
# Theorem 1: Universal Unsubtracted Spectral Peak Bound (`§2.2`)

Proves `thm_1_universal_psd_bound` for every finite stationary all-even Markov
jump chain `M`, bounded readout `f ∈ [-1, 1]`, and `ω > 0`:
`R = ω S(ω) / 2 ≤ (4 / π²) (σ / ω) + C_0`,
equivalently `σ ≥ (π² / 8) ω² (S(ω) - 2 C_0 / ω)`.
-/

@[expose] public section

namespace ClockBounds

open scoped BigOperators

/-- Public statement #4 (`thm_1_universal_psd_bound`, Theorem 1). -/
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

end ClockBounds
