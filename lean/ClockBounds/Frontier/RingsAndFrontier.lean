/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ClockBounds.Foundations.MarkovBasic
public import ClockBounds.PSD.ConstantC0
public import ClockBounds.PSD.Theorem1

/-!
# Section 4: Sharpness Rings, Saturation, Local Perturbation, and Finite-Cost Frontier

Proves the five Section 4 results of
*One Real Signal Reveals the Sharp Thermodynamic Cost of Stochastic Clocks*
- `thm_1_sharpness_and_cor_4_1_fixed_variance_proof` (`#9`): fixed-variance sharpness of Theorem 1
  and Corollary 4.1 via biased binary sign rings (with reversible silent-state coupling for `V < 1`).
- `thm_2_saturation_intermittent_cosine_and_reversibility_proof` (`#10`): exact damped-cosine
  saturation of Theorem 2 and involutive spatial reflection time-reversibility.
- `equilibrium_bound_and_prop_4_1_local_slope_proof` (`#11`): equilibrium ceiling `R ≤ V/2 ≤ 1/2`,
  2-state symmetric telegraph attainment, extremizer rigidity, and Proposition 4.1 local slope `≤ 1/4`.
- `prop_4_2_global_lower_line_proof` (`#12`): Proposition 4.2 global lower line `F(s) ≥ 1/2 + (4/π²) s`.
- `prop_4_3_frontier_concavity_and_intercept_window_proof` (`#13`): Proposition 4.3 global concavity
  of `F(s)` and Eq. (28) analytic intercept window `1/2 ≤ C_* ≤ C_0 < 2.316922`.
-/

@[expose] public section

namespace ClockBounds

open scoped BigOperators
open Filter Topology

/-! ### Section 1: Basic `L²(π)` Helpers, ODE Uniqueness, and Reflection Conjugation -/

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

private lemma normSqPi_eq_zero_iff (M : FiniteMarkovChain ι) (u : ι → ℝ) :
    normSqPi M u = 0 ↔ ∀ i, u i = 0 := by
  constructor
  · intro h i
    have hnonneg : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ M.pi j * u j * u j := fun j _ => by
      have : M.pi j * u j * u j = M.pi j * (u j) ^ 2 := by ring
      rw [this]; exact mul_nonneg (le_of_lt (M.hpi_pos j)) (sq_nonneg _)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h i (Finset.mem_univ i)
    have hpi : M.pi i ≠ 0 := ne_of_gt (M.hpi_pos i)
    have : (u i) ^ 2 = 0 := by
      have hmul : M.pi i * (u i) ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hpi
    exact sq_eq_zero_iff.mp this
  · intro h
    unfold normSqPi innerPi
    refine Finset.sum_eq_zero fun i _ => by simp [h i]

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

private lemma gen_neg (M : FiniteMarkovChain ι) (u : ι → ℝ) :
    gen M (fun i => -u i) = fun i => -gen M u i := by
  funext i
  unfold gen
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma gen_sum {κ : Type*} (M : FiniteMarkovChain ι) (s : Finset κ) (u : κ → ι → ℝ) (i : ι) :
    gen M (fun j => ∑ a ∈ s, u a j) i = ∑ a ∈ s, gen M (u a) i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact congr_fun (gen_const M 0) i
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [congr_fun (gen_add M (u a) (fun j => ∑ b ∈ s, u b j)) i, ih]

/-- ODE uniqueness for the backward Kolmogorov equation `d/dt F(t) = L F(t)` on `[0, ∞)`. -/
private lemma semigroupApply_eq_of_hasDerivAt (M : FiniteMarkovChain ι)
    (u : ι → ℝ) (F : ℝ → ι → ℝ)
    (h0 : F 0 = u)
    (hd : ∀ t i, HasDerivAt (fun s => F s i) (gen M (F t) i) t) :
    ∀ t : ℝ, 0 ≤ t → semigroupApply M t u = F t := by
  intro t ht
  let d : ℝ → ι → ℝ := fun s i => F s i - semigroupApply M s u i
  let E : ℝ → ℝ := fun s => normSqPi M (d s)
  have hE0 : E 0 = 0 := by
    show normSqPi M (d 0) = 0
    rw [normSqPi_eq_zero_iff]
    intro i
    simp only [d, h0, semigroupApply_zero, sub_self]
  have hE_deriv : ∀ s : ℝ, HasDerivAt E (-2 * dirichlet M (d s)) s := by
    intro s
    have hterm : ∀ i : ι, HasDerivAt (fun r => M.pi i * d r i * d r i)
        (2 * M.pi i * d s i * gen M (d s) i) s := by
      intro i
      have hdi : HasDerivAt (fun r => d r i) (gen M (d s) i) s := by
        have hsub := (hd s i).sub (hasDerivAt_semigroupApply M u i s)
        convert hsub using 1
        exact congr_fun (gen_sub M (F s) (semigroupApply M s u)) i
      have hmul := (hdi.const_mul (M.pi i)).mul hdi
      convert hmul using 1
      ring
    have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) => hterm i
    show HasDerivAt (fun r => ∑ i : ι, M.pi i * d r i * d r i) (-2 * dirichlet M (d s)) s
    convert hsum using 1
    rw [dirichlet_eq_neg_inner M (d s)]
    unfold innerPi
    rw [neg_mul, mul_neg, neg_neg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hanti : Antitone E :=
    antitone_of_deriv_nonpos (fun s => (hE_deriv s).differentiableAt) fun s => by
      rw [(hE_deriv s).deriv]
      linarith [dirichlet_nonneg M (d s)]
  have hEt_le : E t ≤ 0 := by
    calc E t ≤ E 0 := hanti ht
      _ = 0 := hE0
  have hEt_zero : E t = 0 := le_antisymm hEt_le (normSqPi_nonneg M (d t))
  have hd_zero := (normSqPi_eq_zero_iff M (d t)).mp hEt_zero
  funext i
  linarith [hd_zero i]

/-- Reflection conjugation of `P_t = exp(t L)`: if an involution `ρ` fixes `π` and satisfies
`π_i k_{ij} = π_{ρ j} k_{ρ j, ρ i}`, then `π_i (P_t)_{ij} = π_{ρ j} (P_t)_{ρ j, ρ i}` for all `t`. -/
private lemma semigroup_reflection_symmetry (M : FiniteMarkovChain ι) (ρ : ι → ι)
    (hρ_inv : ∀ i, ρ (ρ i) = i)
    (hρ_pi : ∀ i, M.pi (ρ i) = M.pi i)
    (hρ_k : ∀ i j, M.pi i * M.k i j = M.pi (ρ j) * M.k (ρ j) (ρ i)) :
    ∀ t : ℝ, ∀ i j : ι, M.pi i * semigroup M t i j = M.pi (ρ j) * semigroup M t (ρ j) (ρ i) := by
  let eρ : ι ≃ ι := ⟨ρ, ρ, hρ_inv, hρ_inv⟩
  have hgen_adj : ∀ a b : ι → ℝ,
      innerPi M (gen M a) (fun k => b (ρ k)) = innerPi M a (fun k => gen M b (ρ k)) := by
    intro a b
    unfold innerPi gen
    have hL : ∑ i : ι, M.pi i * (∑ j : ι, M.k i j * (a j - a i)) * b (ρ i) =
        (∑ i : ι, ∑ j : ι, M.pi i * M.k i j * a j * b (ρ i)) -
        (∑ i : ι, ∑ j : ι, M.pi i * M.k i j * a i * b (ρ i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hR : ∑ i : ι, M.pi i * a i * (∑ j : ι, M.k (ρ i) j * (b j - b (ρ i))) =
        (∑ i : ι, ∑ j : ι, M.pi i * M.k (ρ i) j * a i * b j) -
        (∑ i : ι, ∑ j : ι, M.pi i * M.k (ρ i) j * a i * b (ρ i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hL, hR]
    have h1 : ∑ i : ι, ∑ j : ι, M.pi i * M.k i j * a j * b (ρ i) =
        ∑ i : ι, ∑ j : ι, M.pi i * M.k (ρ i) j * a i * b j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Equiv.sum_comp eρ]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hk := hρ_k (ρ i) j
      simp only [eρ, Equiv.coe_fn_mk, hρ_inv] at hk ⊢
      calc M.pi (ρ i) * M.k (ρ i) j * a j * b i
          = (M.pi (ρ j) * M.k (ρ j) i) * a j * b i := by rw [hk]
        _ = M.pi j * M.k (ρ j) i * a j * b i := by rw [hρ_pi]
    have h2 : ∑ i : ι, ∑ j : ι, M.pi i * M.k i j * a i * b (ρ i) =
        ∑ i : ι, ∑ j : ι, M.pi i * M.k (ρ i) j * a i * b (ρ i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsum_k : ∑ j : ι, M.pi i * M.k i j = ∑ j : ι, M.pi i * M.k (ρ i) j := by
        calc ∑ j : ι, M.pi i * M.k i j
            = ∑ j : ι, M.pi (ρ j) * M.k (ρ j) (ρ i) :=
              Finset.sum_congr rfl fun j _ => hρ_k i j
          _ = ∑ j : ι, M.pi j * M.k j (ρ i) :=
              Equiv.sum_comp eρ (fun x => M.pi x * M.k x (ρ i))
          _ = ∑ j : ι, M.pi (ρ i) * M.k (ρ i) j := (M.hstat (ρ i)).symm
          _ = ∑ j : ι, M.pi i * M.k (ρ i) j := by
              refine Finset.sum_congr rfl fun j _ => by rw [hρ_pi]
      calc ∑ j : ι, M.pi i * M.k i j * a i * b (ρ i)
          = (∑ j : ι, M.pi i * M.k i j) * (a i * b (ρ i)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ j : ι, M.pi i * M.k (ρ i) j) * (a i * b (ρ i)) := by rw [hsum_k]
        _ = ∑ j : ι, M.pi i * M.k (ρ i) j * a i * b (ρ i) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2]
  intro t i j
  let u : ι → ℝ := fun k => if k = j then 1 else 0
  let v : ι → ℝ := fun k => if k = ρ i then 1 else 0
  let φ : ℝ → ℝ := fun s =>
    innerPi M (semigroupApply M (t - s) u) (fun k => semigroupApply M s v (ρ k))
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ 0 s := by
    intro s
    have hterm : ∀ k : ι,
        HasDerivAt (fun r => M.pi k * semigroupApply M (t - r) u k * semigroupApply M r v (ρ k))
          (M.pi k * (-gen M (semigroupApply M (t - s) u) k) * semigroupApply M s v (ρ k) +
           M.pi k * semigroupApply M (t - s) u k * gen M (semigroupApply M s v) (ρ k)) s := by
      intro k
      have hd1 : HasDerivAt (fun r => semigroupApply M (t - r) u k)
          (-gen M (semigroupApply M (t - s) u) k) s := by
        have hcomp : HasDerivAt (fun r => semigroupApply M (t - r) u k)
            (gen M (semigroupApply M (t - s) u) k * (0 - 1)) s :=
          (hasDerivAt_semigroupApply M u k (t - s)).comp s
            ((hasDerivAt_const s t).sub (hasDerivAt_id s))
        convert hcomp using 1
        ring
      have hd2 := hasDerivAt_semigroupApply M v (ρ k) s
      exact (hd1.const_mul (M.pi k)).mul hd2
    have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ (Finset.univ : Finset ι)) => hterm k
    show HasDerivAt (fun r => ∑ k : ι, M.pi k * semigroupApply M (t - r) u k *
        semigroupApply M r v (ρ k)) 0 s
    convert hsum using 1
    rw [Finset.sum_add_distrib]
    have hneg : ∑ k : ι, M.pi k * (-gen M (semigroupApply M (t - s) u) k) *
          semigroupApply M s v (ρ k) =
        -innerPi M (gen M (semigroupApply M (t - s) u)) (fun k => semigroupApply M s v (ρ k)) := by
      unfold innerPi
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hneg, hgen_adj]
    unfold innerPi
    linarith
  have hconst : φ t = φ 0 :=
    is_const_of_deriv_eq_zero (fun s => (hφ_deriv s).differentiableAt)
      (fun s => (hφ_deriv s).deriv) t 0
  have hφ0 : φ 0 = M.pi i * semigroup M t i j := by
    simp only [φ, sub_zero, semigroupApply_zero]
    unfold innerPi
    have hsingle : ∀ k : ι, M.pi k * semigroupApply M t u k * v (ρ k) =
        if k = i then M.pi i * semigroupApply M t u i else 0 := by
      intro k
      simp only [v]
      by_cases hki : k = i
      · subst hki; simp
      · have hne : ρ k ≠ ρ i := fun h => hki (by simpa [hρ_inv] using congrArg ρ h)
        simp [hki, hne]
    simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    congr 1
    simp only [semigroupApply, Matrix.mulVec, dotProduct, u]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hφt : φ t = M.pi (ρ j) * semigroup M t (ρ j) (ρ i) := by
    simp only [φ, sub_self, semigroupApply_zero]
    unfold innerPi
    have hsingle : ∀ k : ι, M.pi k * u k * semigroupApply M t v (ρ k) =
        if k = j then M.pi j * semigroupApply M t v (ρ j) else 0 := by
      intro k
      simp only [u]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hρ_pi]
    congr 1
    simp only [semigroupApply, Matrix.mulVec, dotProduct, v]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  linarith

end BasicHelpers

/-! ### Section 2: Time Rescaling and Reversible Silent-State Coupler -/

section ChainCombinators

/-- Rescale all jump rates of `M` by `1 / ω` (`ω > 0`), mapping frequency `ω` to `1`. -/
private noncomputable def rescaleChain {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : FiniteMarkovChain ι) (ω : ℝ) (hω : 0 < ω) : FiniteMarkovChain ι where
  pi := M.pi
  hpi_pos := M.hpi_pos
  hpi_sum := M.hpi_sum
  k := fun i j => (1 / ω) * M.k i j
  hk_nonneg := fun i j => mul_nonneg (by positivity) (M.hk_nonneg i j)
  hk_diag := fun i => by rw [M.hk_diag i, mul_zero]
  hk_rev_supp := fun i j => by
    have hinv : 0 < (1 / ω : ℝ) := by positivity
    rw [mul_pos_iff_of_pos_left hinv, mul_pos_iff_of_pos_left hinv]
    exact M.hk_rev_supp i j
  hstat := fun i => by
    calc ∑ j : ι, M.pi i * ((1 / ω) * M.k i j)
        = (1 / ω) * ∑ j : ι, M.pi i * M.k i j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = (1 / ω) * ∑ j : ι, M.pi j * M.k j i := by rw [M.hstat i]
      _ = ∑ j : ι, M.pi j * ((1 / ω) * M.k j i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring

private lemma rescaleChain_irreducible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : FiniteMarkovChain ι) {ω : ℝ} (hω : 0 < ω) (hirr : IsIrreducible M) :
    IsIrreducible (rescaleChain M ω hω) := by
  intro i j
  induction (hirr i j) with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact ih.tail (mul_pos (by positivity) hstep)

private lemma rescaleChain_entropyProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : FiniteMarkovChain ι) {ω : ℝ} (hω : 0 < ω) :
    entropyProd (rescaleChain M ω hω) = entropyProd M / ω := by
  unfold entropyProd current flow rescaleChain
  dsimp only
  have hωne : ω ≠ 0 := ne_of_gt hω
  have hterm : ∀ i j : ι,
      (M.pi i * (1 / ω * M.k i j) - M.pi j * (1 / ω * M.k j i)) *
        Real.log (M.pi i * (1 / ω * M.k i j) / (M.pi j * (1 / ω * M.k j i))) =
      (1 / ω) * ((M.pi i * M.k i j - M.pi j * M.k j i) *
        Real.log (M.pi i * M.k i j / (M.pi j * M.k j i))) := by
    intro i j
    have hdiv : M.pi i * (1 / ω * M.k i j) / (M.pi j * (1 / ω * M.k j i)) =
        M.pi i * M.k i j / (M.pi j * M.k j i) := by
      have h1 : M.pi i * (1 / ω * M.k i j) = (1 / ω) * (M.pi i * M.k i j) := by ring
      have h2 : M.pi j * (1 / ω * M.k j i) = (1 / ω) * (M.pi j * M.k j i) := by ring
      rw [h1, h2, mul_div_mul_left _ _ (by positivity)]
    rw [hdiv]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

private lemma rescaleChain_resolvent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : FiniteMarkovChain ι) {ω : ℝ} (hω : 0 < ω) (g : ι → ℝ) (z : ι → ℝ × ℝ)
    (hz : IsResolvent M ω g z) :
    IsResolvent (rescaleChain M ω hω) 1 g (fun i => (ω * (z i).1, ω * (z i).2)) := by
  have hωne : ω ≠ 0 := ne_of_gt hω
  constructor
  · intro i
    have h1 : gen (rescaleChain M ω hω) (fun j => ω * (z j).1) i = gen M (fun j => (z j).1) i := by
      unfold gen rescaleChain; dsimp only
      refine Finset.sum_congr rfl fun j _ => by field_simp [hωne]
    rw [h1, hz.1 i]; ring
  · intro i
    have h2 : gen (rescaleChain M ω hω) (fun j => ω * (z j).2) i = gen M (fun j => (z j).2) i := by
      unfold gen rescaleChain; dsimp only
      refine Finset.sum_congr rfl fun j _ => by field_simp [hωne]
    rw [h2, hz.2 i]; ring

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

/-! ### Section 3: Biased `4m`-Cycle, Theorem 1 Sharpness, and Theorem 2 Saturation -/

section BiasedRing

/-- Modular successor on `Fin N` (`(j + 1) mod N`). -/
private def ringNext {N : ℕ} (hN : 0 < N) (j : Fin N) : Fin N :=
  ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩

/-- Modular predecessor on `Fin N` (`(j + N - 1) mod N`). -/
private def ringPrev {N : ℕ} (hN : 0 < N) (j : Fin N) : Fin N :=
  ⟨(j.val + N - 1) % N, Nat.mod_lt _ hN⟩

/-- Modular reflection on `Fin N` (`(N - j) mod N`). -/
private def ringRefl {N : ℕ} (hN : 0 < N) (j : Fin N) : Fin N :=
  ⟨(N - j.val) % N, Nat.mod_lt _ hN⟩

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

private lemma ringRefl_inv {N : ℕ} (hN : 0 < N) (j : Fin N) :
    ringRefl hN (ringRefl hN j) = j := by
  apply Fin.ext
  change (N - (N - j.val) % N) % N = j.val
  by_cases hj : j.val = 0
  · simp [hj]
  · have hlt : N - j.val < N := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have : N - (N - j.val) = j.val := by omega
    rw [this, Nat.mod_eq_of_lt j.isLt]

private lemma ringRefl_next {N : ℕ} (hN : 0 < N) (j : Fin N) :
    ringRefl hN (ringNext hN j) = ringPrev hN (ringRefl hN j) := by
  apply Fin.ext
  change (N - (j.val + 1) % N) % N = ((N - j.val) % N + N - 1) % N
  have hj := j.isLt
  by_cases h0 : j.val = 0
  · rw [h0]
    by_cases h1 : 1 < N
    · rw [zero_add, Nat.mod_eq_of_lt h1, Nat.sub_zero, Nat.mod_self, zero_add]
    · have : N = 1 := by omega
      subst this; simp
  · by_cases hlt : j.val + 1 < N
    · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : N - j.val < N)]
      have h1 : N - j.val + N - 1 = (N - (j.val + 1)) + N := by omega
      rw [h1, Nat.add_mod_right]
    · have hjeq : j.val + 1 = N := by omega
      rw [hjeq, Nat.mod_self, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega : N - j.val < N)]
      have h1 : N - j.val + N - 1 = N := by omega
      rw [h1, Nat.mod_self]

private lemma ringRefl_prev {N : ℕ} (hN : 0 < N) (j : Fin N) :
    ringRefl hN (ringPrev hN j) = ringNext hN (ringRefl hN j) := by
  have h := congrArg (ringNext hN) (ringRefl_next hN (ringPrev hN j))
  rw [ringNext_prev, ringNext_prev] at h
  exact h.symm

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

private lemma biasedRing_refl_k (N : ℕ) (hN : 3 ≤ N) (kp km : ℝ)
    (hkp : 0 < kp) (hkm : 0 < km) (i j : Fin N) :
    (biasedRing N hN kp km hkp hkm).pi i * (biasedRing N hN kp km hkp hkm).k i j =
    (biasedRing N hN kp km hkp hkm).pi (ringRefl (by omega) j) *
      (biasedRing N hN kp km hkp hkm).k (ringRefl (by omega) j) (ringRefl (by omega) i) := by
  have hN0 : 0 < N := by omega
  simp only [biasedRing]
  congr 1
  have h1 : (j = ringNext hN0 i) ↔ (ringRefl hN0 i = ringNext hN0 (ringRefl hN0 j)) := by
    constructor
    · intro h; subst h; rw [ringRefl_next, ringNext_prev]
    · intro h
      have h' := congrArg (ringRefl hN0) h
      rw [ringRefl_inv, ringRefl_next, ringRefl_inv] at h'
      have h'' := congrArg (ringNext hN0) h'
      rw [ringNext_prev] at h''
      exact h''.symm
  have h2 : (j = ringPrev hN0 i) ↔ (ringRefl hN0 i = ringPrev hN0 (ringRefl hN0 j)) := by
    constructor
    · intro h; subst h; rw [ringRefl_prev, ringPrev_next]
    · intro h
      have h' := congrArg (ringRefl hN0) h
      rw [ringRefl_inv, ringRefl_prev, ringRefl_inv] at h'
      have h'' := congrArg (ringPrev hN0) h'
      rw [ringPrev_next] at h''
      exact h''.symm
  split_ifs <;> first
    | rfl
    | exact absurd (h1.mp ‹_›) ‹_›
    | exact absurd (h1.mpr ‹_›) ‹_›
    | exact absurd (h2.mp ‹_›) ‹_›
    | exact absurd (h2.mpr ‹_›) ‹_›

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

set_option maxHeartbeats 800000 in
/-- Public statement #10 (`thm_2_saturation_intermittent_cosine_and_reversibility`, Section 4.1(3),(5)). -/
theorem thm_2_saturation_intermittent_cosine_and_reversibility_proof :
    ∀ (ω V ε Q0 : ℝ), 0 < ω → 0 < V → V ≤ 1 / 2 → 0 < ε → 0 < Q0 →
      ∃ (γ : ℝ) (N : ℕ) (M : FiniteMarkovChain (Fin N)) (f : Fin N → ℝ)
        (ρ : Fin N → Fin N),
        IsIrreducible M ∧
        0 < γ ∧ Q0 ≤ ω / γ ∧
        (∀ i, |f i| ≤ 1) ∧
        (∀ t : ℝ, 0 ≤ t → autocov M f t = dampedCosine V ω γ t) ∧
        0 < entropyProd M ∧
        |entropyProd M / (2 * V * ω ^ 2 / γ) - 1| ≤ ε ∧
        (∀ i, ρ (ρ i) = i) ∧
        (∀ i, M.pi (ρ i) = M.pi i) ∧
        (∀ i, f (ρ i) = f i) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ i j,
          M.pi i * semigroup M t i j = M.pi (ρ j) * semigroup M t (ρ j) (ρ i)) := by
  intro ω V ε Q0 hω hV0 hVhalf hε hQ0
  let τ_eps : ℝ := min 1 ε
  have hτ_pos : 0 < τ_eps := lt_min zero_lt_one hε
  let η : ℝ := τ_eps / 16
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 16 := by have : τ_eps ≤ 1 := min_le_left _ _; dsimp only [η]; linarith
  let γ_target : ℝ := ω / Q0
  have hγt_pos : 0 < γ_target := div_pos hω hQ0
  let γ_ring : ℝ := γ_target / (1 + η)
  have hγr_pos : 0 < γ_ring := div_pos hγt_pos (by linarith)
  obtain ⟨m, hm_ge⟩ := exists_nat_gt (max 1 (max (Real.pi / (2 * Real.sqrt η))
    (Real.pi ^ 2 * ω / (8 * γ_ring * η))))
  have hm1 : 1 ≤ m := by
    have h1 : (1 : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm_ge
    exact_mod_cast le_of_lt h1
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  let N0 : ℕ := 4 * m
  have hN0_ge : 3 ≤ N0 := by omega
  have hN0_pos : 0 < N0 := by omega
  have hN0r : (N0 : ℝ) = 4 * (m : ℝ) := by exact_mod_cast (rfl : N0 = 4 * m)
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
  have hθ_eq' : 2 * Real.pi / (4 * m : ℝ) = θ := by dsimp only [θ]; rw [hN0r]
  have hq_lt1 : (ω / γ_ring) * ((1 - Real.cos (2 * Real.pi / (4 * m : ℝ))) /
      Real.sin (2 * Real.pi / (4 * m : ℝ))) < 1 := by
    rw [hθ_eq']; linarith
  have hrates := biasedRing_rate_bounds hω hγr_pos m hm1 hq_lt1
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
  have hσ_low : (ω ^ 2 / γ_ring) * (2 / (1 + Real.cos θ)) ≤ (kp - km) * Real.log (kp / km) := by
    simpa only [hθ_eq'] using hrates.2.2.2.2.2.2.1
  have hσ_high : (kp - km) * Real.log (kp / km) ≤
      (ω ^ 2 / γ_ring) * (2 / (1 + Real.cos θ)) * (1 / (1 - q)) := by
    simpa only [hθ_eq'] using hrates.2.2.2.2.2.2.2
  have hq_le_η' : q ≤ η := by
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
    have h1mc : 0 < 1 - Real.cos θ := by
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hsin_pos]
    have hq_rw : q = (ω / γ_ring) * ((1 - Real.cos θ) / Real.sin θ) := by
      dsimp only [q, D, S]; field_simp [ne_of_gt hγr_pos, ne_of_gt h1mc, ne_of_gt hsin_pos]
    rw [hq_rw]; exact hq_le_η
  have hcos_ge : 1 - 2 * η ≤ Real.cos θ := by linarith [hsmall.1, hθ_sq_le]
  have hcos_le1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have h2div_ge1 : 1 ≤ 2 / (1 + Real.cos θ) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hfac_bound : (1 + η) * (2 / (1 + Real.cos θ)) * (1 / (1 - q)) ≤ 1 + ε := by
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
    have h5 : 16 * η ≤ ε := by
      have : 16 * η = τ_eps := by dsimp only [η]; ring
      rw [this]; exact min_le_right _ _
    linarith
  -- Construct pure 4m-ring M0 with cosine readout uc0(j) = cos(θ j), us0(j) = sin(θ j), ρ0 = ringRefl.
  let M0 := biasedRing N0 hN0_ge kp km hkp hkm
  let uc0 : Fin N0 → ℝ := fun j => Real.cos (θ * (j.val : ℝ))
  let us0 : Fin N0 → ℝ := fun j => Real.sin (θ * (j.val : ℝ))
  let ρ0 : Fin N0 → Fin N0 := ringRefl hN0_pos
  have htrig := ring4m_trig_sums m hm1 0
  have hM0_gen := biasedRing_gen_cos_sin N0 hN0_ge kp km hkp hkm 0
  have huc0_exp : expPi M0 uc0 = 0 := by
    unfold expPi; simp only [M0, biasedRing, ← Finset.mul_sum]
    have hsum : ∑ j : Fin N0, uc0 j = 0 := by
      simpa only [add_zero] using htrig.1
    rw [hsum, mul_zero]
  have hus0_exp : expPi M0 us0 = 0 := by
    unfold expPi; simp only [M0, biasedRing, ← Finset.mul_sum]
    have hsum : ∑ j : Fin N0, us0 j = 0 := by
      simpa only [add_zero] using htrig.2.1
    rw [hsum, mul_zero]
  have huc0_norm : innerPi M0 uc0 uc0 = 1 / 2 := by
    unfold innerPi; simp only [M0, biasedRing]
    have h1 : ∀ j : Fin N0, 1 / (N0 : ℝ) * uc0 j * uc0 j = (1 / (N0 : ℝ)) * (uc0 j) ^ 2 := fun _ => by ring
    simp_rw [h1, ← Finset.mul_sum]
    have hsq : ∑ j : Fin N0, (uc0 j) ^ 2 = (2 * m : ℝ) := by
      simpa only [add_zero] using htrig.2.2.1
    rw [hsq, hN0r]; field_simp [ne_of_gt hm_pos]; ring
  have hρ0_trig : ∀ j : Fin N0, uc0 (ρ0 j) = uc0 j ∧ us0 (ρ0 j) = -us0 j := by
    intro j
    by_cases hj : j.val = 0
    · have hρj : ρ0 j = j := by apply Fin.ext; simp [ρ0, ringRefl, hj]
      rw [hρj]; simp [uc0, us0, hj]
    · have hv : ((ρ0 j).val : ℝ) = (N0 : ℝ) - (j.val : ℝ) := by
        change (((N0 - j.val) % N0 : ℕ) : ℝ) = _
        rw [Nat.mod_eq_of_lt (by omega : N0 - j.val < N0), Nat.cast_sub (le_of_lt j.isLt)]
      have hθN : θ * (N0 : ℝ) = 2 * Real.pi := by
        dsimp only [θ]; field_simp [show (N0 : ℝ) ≠ 0 by exact_mod_cast (by omega : N0 ≠ 0)]
      have harg : θ * ((ρ0 j).val : ℝ) = 2 * Real.pi - θ * (j.val : ℝ) := by rw [hv]; linarith
      exact ⟨by simp [uc0, harg, Real.cos_two_pi_sub], by simp [us0, harg, Real.sin_two_pi_sub]⟩
  have horth0 : innerPi M0 uc0 us0 = 0 := by
    let eρ : Fin N0 ≃ Fin N0 := ⟨ρ0, ρ0, ringRefl_inv hN0_pos, ringRefl_inv hN0_pos⟩
    unfold innerPi
    have hpull : ∀ j : Fin N0, M0.pi j * uc0 j * us0 j = (1 / (N0 : ℝ)) * (uc0 j * us0 j) :=
      fun _ => by simp only [M0, biasedRing]; ring
    simp_rw [hpull, ← Finset.mul_sum]
    have h := Equiv.sum_comp eρ (fun j => uc0 j * us0 j)
    have hneg : ∀ j : Fin N0, uc0 (eρ j) * us0 (eρ j) = -(uc0 j * us0 j) := fun j => by
      simp only [eρ, Equiv.coe_fn_mk, (hρ0_trig j).1, (hρ0_trig j).2]; ring
    simp_rw [hneg, Finset.sum_neg_distrib] at h
    have hsum : ∑ j : Fin N0, uc0 j * us0 j = 0 := by linarith
    rw [hsum, mul_zero]
  have hM0_gen1 : ∀ j, gen M0 uc0 j = -γ_ring * uc0 j - ω * us0 j := fun j => by
    have h := hM0_gen.1 j; dsimp only at h; simp only [add_zero] at h
    change gen M0 uc0 j = _ at h; rw [hγ_eq, hω_eq] at h; exact h
  have hM0_gen2 : ∀ j, gen M0 us0 j = ω * uc0 j - γ_ring * us0 j := fun j => by
    have h := hM0_gen.2 j; dsimp only at h; simp only [add_zero] at h
    change gen M0 us0 j = _ at h; rw [hγ_eq, hω_eq] at h; exact h
  have h1pcos_pos : 0 < 1 + Real.cos θ := by linarith [hcos_ge]
  have h1mq_pos : 0 < 1 - q := by linarith [hq_lt]
  -- Split V = 1/2 (pure ring) vs 0 < V < 1/2 (ring + silent state with p_act = 2 V).
  by_cases hVeq : V = 1 / 2
  · subst hVeq
    let F : ℝ → Fin N0 → ℝ := fun t j =>
      Real.exp (-γ_ring * t) * (Real.cos (ω * t) * uc0 j - Real.sin (ω * t) * us0 j)
    have hF0 : F 0 = uc0 := by funext j; simp [F]
    have hFd : ∀ t j, HasDerivAt (fun s => F s j) (gen M0 (F t) j) t := by
      intro t j
      have hd_exp : HasDerivAt (fun s => Real.exp (-γ_ring * s)) (-γ_ring * Real.exp (-γ_ring * t)) t := by
        have h : HasDerivAt (fun s => Real.exp (-γ_ring * s)) (Real.exp (-γ_ring * t) * (-γ_ring * 1)) t :=
          (Real.hasDerivAt_exp (-γ_ring * t)).comp t ((hasDerivAt_id t).const_mul (-γ_ring))
        convert h using 1; ring
      have hd_cos : HasDerivAt (fun s => Real.cos (ω * s) * uc0 j) (-ω * Real.sin (ω * t) * uc0 j) t := by
        have h : HasDerivAt (fun s => Real.cos (ω * s) * uc0 j) (-Real.sin (ω * t) * (ω * 1) * uc0 j) t :=
          ((Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).mul_const (uc0 j)
        convert h using 1; ring
      have hd_sin : HasDerivAt (fun s => Real.sin (ω * s) * us0 j) (ω * Real.cos (ω * t) * us0 j) t := by
        have h : HasDerivAt (fun s => Real.sin (ω * s) * us0 j) (Real.cos (ω * t) * (ω * 1) * us0 j) t :=
          ((Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).mul_const (us0 j)
        convert h using 1; ring
      have hd_mul := hd_exp.mul (hd_cos.sub hd_sin)
      have hderiv_eq :
          (-γ_ring * Real.exp (-γ_ring * t)) * (Real.cos (ω * t) * uc0 j - Real.sin (ω * t) * us0 j) +
          Real.exp (-γ_ring * t) * (-ω * Real.sin (ω * t) * uc0 j - ω * Real.cos (ω * t) * us0 j) =
          gen M0 (F t) j := by
        have hgenF : gen M0 (F t) j =
            Real.exp (-γ_ring * t) * (Real.cos (ω * t) * gen M0 uc0 j - Real.sin (ω * t) * gen M0 us0 j) := by
          have hF_rw : F t = fun k =>
              (Real.exp (-γ_ring * t) * Real.cos (ω * t)) * uc0 k -
              (Real.exp (-γ_ring * t) * Real.sin (ω * t)) * us0 k := by
            funext k; dsimp only [F]; ring
          rw [hF_rw, congr_fun (gen_sub M0 _ _) j, congr_fun (gen_smul M0 _ uc0) j,
            congr_fun (gen_smul M0 _ us0) j]
          ring
        rw [hgenF, hM0_gen1 j, hM0_gen2 j]; ring
      exact hderiv_eq ▸ hd_mul
    have hautocov : ∀ t : ℝ, 0 ≤ t → autocov M0 uc0 t = dampedCosine (1 / 2) ω γ_ring t := by
      intro t ht
      have hcent : centered M0 uc0 = uc0 := by funext j; simp [centered, huc0_exp]
      unfold autocov
      rw [hcent, semigroupApply_eq_of_hasDerivAt M0 uc0 F hF0 hFd t ht]
      have hF_rw : F t = fun k =>
          (Real.exp (-γ_ring * t) * Real.cos (ω * t)) * uc0 k -
          (Real.exp (-γ_ring * t) * Real.sin (ω * t)) * us0 k := by
        funext k; dsimp only [F]; ring
      rw [hF_rw, innerPi_sub_right, innerPi_smul_right, innerPi_smul_right, huc0_norm, horth0]
      unfold dampedCosine; ring
    have hQ_ge : Q0 ≤ ω / γ_ring := by
      have h1 : γ_ring ≤ ω / Q0 := div_le_self (le_of_lt hγt_pos) (by linarith)
      rw [le_div_iff₀ hγr_pos]
      have := (le_div_iff₀ hQ0).mp h1
      linarith
    have hσ_eq : entropyProd M0 = (kp - km) * Real.log (kp / km) :=
      biasedRing_entropyProd N0 hN0_ge kp km hkp hkm
    have hσ_pos : 0 < entropyProd M0 := by
      rw [hσ_eq]
      have hpos : 0 < (ω ^ 2 / γ_ring) * (2 / (1 + Real.cos θ)) :=
        mul_pos (div_pos (sq_pos_of_pos hω) hγr_pos) (div_pos (by norm_num) h1pcos_pos)
      linarith
    have hσ_ratio : |entropyProd M0 / (2 * (1 / 2) * ω ^ 2 / γ_ring) - 1| ≤ ε := by
      have hden_eq : 2 * (1 / 2 : ℝ) * ω ^ 2 / γ_ring = ω ^ 2 / γ_ring := by ring
      rw [hden_eq, hσ_eq]
      have hge1 : 1 ≤ ((kp - km) * Real.log (kp / km)) / (ω ^ 2 / γ_ring) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : ω ^ 2 / γ_ring ≤ (ω ^ 2 / γ_ring) * (2 / (1 + Real.cos θ)) :=
          le_mul_of_one_le_right (by positivity) h2div_ge1
        linarith
      have hle : ((kp - km) * Real.log (kp / km)) / (ω ^ 2 / γ_ring) ≤ 1 + ε := by
        rw [div_le_iff₀ (by positivity)]
        have hle1 : (2 / (1 + Real.cos θ)) * (1 / (1 - q)) ≤ 1 + ε := by
          have hpos : 0 ≤ (2 / (1 + Real.cos θ)) * (1 / (1 - q)) :=
            mul_nonneg (div_nonneg (by norm_num) (le_of_lt h1pcos_pos)) (div_nonneg zero_le_one (le_of_lt h1mq_pos))
          have hmul_le : (2 / (1 + Real.cos θ)) * (1 / (1 - q)) ≤
              (1 + η) * ((2 / (1 + Real.cos θ)) * (1 / (1 - q))) :=
            le_mul_of_one_le_left hpos (le_add_of_nonneg_right (le_of_lt hη_pos))
          exact le_trans hmul_le (by rwa [mul_assoc] at hfac_bound)
        have hmul := mul_le_mul_of_nonneg_left hle1 (show (0 : ℝ) ≤ ω ^ 2 / γ_ring by positivity)
        have hrhs : (1 + ε) * (ω ^ 2 / γ_ring) = (ω ^ 2 / γ_ring) * (1 + ε) := mul_comm _ _
        rw [hrhs]
        exact le_trans hσ_high (by rwa [mul_assoc])
      rw [abs_le]; constructor <;> linarith
    refine ⟨γ_ring, N0, M0, uc0, ρ0, biasedRing_irreducible N0 hN0_ge kp km hkp hkm, hγr_pos,
      hQ_ge, fun j => Real.abs_cos_le_one _, hautocov, hσ_pos, hσ_ratio,
      ringRefl_inv hN0_pos, fun j => rfl, fun j => (hρ0_trig j).1, ?_⟩
    intro t _ i j
    exact semigroup_reflection_symmetry M0 ρ0 (ringRefl_inv hN0_pos) (fun _ => rfl)
      (biasedRing_refl_k N0 hN0_ge kp km hkp hkm) t i j
  · -- Case 0 < V < 1/2: couple M0 to a silent state with p_act = 2 V and δ = η * γ_ring.
    have hV_lt : V < 1 / 2 := lt_of_le_of_ne hVhalf hVeq
    let p_act : ℝ := 2 * V
    have hp0 : 0 < p_act := by dsimp only [p_act]; linarith
    have hp1 : p_act < 1 := by dsimp only [p_act]; linarith
    let δ : ℝ := η * γ_ring
    have hδ_pos : 0 < δ := mul_pos hη_pos hγr_pos
    let γ : ℝ := γ_ring + δ
    have hγ_eq_tot : γ = (1 + η) * γ_ring := by dsimp only [γ, δ]; ring
    have hγ_eq_target : γ = ω / Q0 := by
      rw [hγ_eq_tot]; dsimp only [γ_ring, γ_target]; field_simp [show (1 + η : ℝ) ≠ 0 by linarith]
    have hγ_pos : 0 < γ := by rw [hγ_eq_target]; exact div_pos hω hQ0
    let M1 := addSilentState M0 p_act δ hp0 hp1 hδ_pos
    let uc1 := extZero uc0
    let us1 := extZero us0
    let ρ1 : Fin (N0 + 1) → Fin (N0 + 1) :=
      Fin.lastCases (Fin.last N0) (fun a => (ρ0 a).castSucc)
    have hρ1_inv : ∀ i, ρ1 (ρ1 i) = i := by
      intro i
      refine Fin.lastCases (by simp [ρ1]) (fun a => by simp [ρ1, ρ0, ringRefl_inv]) i
    have hρ1_pi : ∀ i, M1.pi (ρ1 i) = M1.pi i := by
      intro i
      refine Fin.lastCases (by simp [ρ1, M1, addSilentState]) (fun a => by
        simp [ρ1, M1, addSilentState, M0, biasedRing]) i
    have hρ1_f : ∀ i, uc1 (ρ1 i) = uc1 i := by
      intro i
      refine Fin.lastCases (by simp [ρ1, uc1, extZero]) (fun a => by
        simp [ρ1, uc1, extZero, (hρ0_trig a).1]) i
    have hρ1_k : ∀ i j, M1.pi i * M1.k i j = M1.pi (ρ1 j) * M1.k (ρ1 j) (ρ1 i) := by
      intro i j
      have h1p : 1 - p_act ≠ 0 := by linarith
      refine Fin.lastCases ?_ (fun a => ?_) i
      · refine Fin.lastCases (by simp [ρ1, M1, addSilentState]) (fun b => ?_) j
        simp only [ρ1, M1, addSilentState, Fin.lastCases_last, Fin.lastCases_castSucc,
          Fin.snoc_last, Fin.snoc_castSucc, M0, biasedRing]
        field_simp [h1p]
      · refine Fin.lastCases ?_ (fun b => ?_) j
        · simp only [ρ1, M1, addSilentState, Fin.lastCases_last, Fin.lastCases_castSucc,
            Fin.snoc_last, Fin.snoc_castSucc, M0, biasedRing]
          field_simp [h1p]
        · simp only [ρ1, M1, addSilentState, Fin.lastCases_castSucc, Fin.snoc_castSucc]
          have hk := biasedRing_refl_k N0 hN0_ge kp km hkp hkm a b
          change (p_act * M0.pi a) * M0.k a b = (p_act * M0.pi (ρ0 b)) * M0.k (ρ0 b) (ρ0 a)
          have hmul := congrArg (p_act * ·) hk
          linarith
    have huc1_exp : expPi M1 uc1 = 0 := by
      rw [addSilentState_expPi_extZero, huc0_exp, mul_zero]
    have huc1_norm : innerPi M1 uc1 uc1 = V := by
      rw [addSilentState_innerPi_extZero, huc0_norm]; dsimp only [p_act]; ring
    have horth1 : innerPi M1 uc1 us1 = 0 := by
      rw [addSilentState_innerPi_extZero, horth0, mul_zero]
    have hM1_uc : ∀ i, gen M1 uc1 i = -γ * uc1 i - ω * us1 i := by
      intro i
      rw [addSilentState_gen_extZero M0 p_act δ hp0 hp1 hδ_pos uc0 huc0_exp]
      refine Fin.lastCases (by simp [uc1, us1, extZero]) (fun a => by
        simp only [uc1, us1, extZero, Fin.snoc_castSucc]
        rw [hM0_gen1 a]; dsimp only [γ]; ring) i
    have hM1_us : ∀ i, gen M1 us1 i = ω * uc1 i - γ * us1 i := by
      intro i
      rw [addSilentState_gen_extZero M0 p_act δ hp0 hp1 hδ_pos us0 hus0_exp]
      refine Fin.lastCases (by simp [uc1, us1, extZero]) (fun a => by
        simp only [uc1, us1, extZero, Fin.snoc_castSucc]
        rw [hM0_gen2 a]; dsimp only [γ]; ring) i
    let F : ℝ → Fin (N0 + 1) → ℝ := fun t j =>
      Real.exp (-γ * t) * (Real.cos (ω * t) * uc1 j - Real.sin (ω * t) * us1 j)
    have hF0 : F 0 = uc1 := by funext j; simp [F]
    have hFd : ∀ t j, HasDerivAt (fun s => F s j) (gen M1 (F t) j) t := by
      intro t j
      have hd_exp : HasDerivAt (fun s => Real.exp (-γ * s)) (-γ * Real.exp (-γ * t)) t := by
        have h : HasDerivAt (fun s => Real.exp (-γ * s)) (Real.exp (-γ * t) * (-γ * 1)) t :=
          (Real.hasDerivAt_exp (-γ * t)).comp t ((hasDerivAt_id t).const_mul (-γ))
        convert h using 1; ring
      have hd_cos : HasDerivAt (fun s => Real.cos (ω * s) * uc1 j) (-ω * Real.sin (ω * t) * uc1 j) t := by
        have h : HasDerivAt (fun s => Real.cos (ω * s) * uc1 j) (-Real.sin (ω * t) * (ω * 1) * uc1 j) t :=
          ((Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).mul_const (uc1 j)
        convert h using 1; ring
      have hd_sin : HasDerivAt (fun s => Real.sin (ω * s) * us1 j) (ω * Real.cos (ω * t) * us1 j) t := by
        have h : HasDerivAt (fun s => Real.sin (ω * s) * us1 j) (Real.cos (ω * t) * (ω * 1) * us1 j) t :=
          ((Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).mul_const (us1 j)
        convert h using 1; ring
      have hd_mul := hd_exp.mul (hd_cos.sub hd_sin)
      have hderiv_eq :
          (-γ * Real.exp (-γ * t)) * (Real.cos (ω * t) * uc1 j - Real.sin (ω * t) * us1 j) +
          Real.exp (-γ * t) * (-ω * Real.sin (ω * t) * uc1 j - ω * Real.cos (ω * t) * us1 j) =
          gen M1 (F t) j := by
        have hF_rw : F t = fun k =>
            (Real.exp (-γ * t) * Real.cos (ω * t)) * uc1 k -
            (Real.exp (-γ * t) * Real.sin (ω * t)) * us1 k := by
          funext k; dsimp only [F]; ring
        rw [hF_rw, congr_fun (gen_sub M1 _ _) j, congr_fun (gen_smul M1 _ uc1) j,
          congr_fun (gen_smul M1 _ us1) j, hM1_uc j, hM1_us j]
        ring
      exact hderiv_eq ▸ hd_mul
    have hautocov : ∀ t : ℝ, 0 ≤ t → autocov M1 uc1 t = dampedCosine V ω γ t := by
      intro t ht
      have hcent : centered M1 uc1 = uc1 := by funext j; simp [centered, huc1_exp]
      unfold autocov
      rw [hcent, semigroupApply_eq_of_hasDerivAt M1 uc1 F hF0 hFd t ht]
      have hF_rw : F t = fun k =>
          (Real.exp (-γ * t) * Real.cos (ω * t)) * uc1 k -
          (Real.exp (-γ * t) * Real.sin (ω * t)) * us1 k := by
        funext k; dsimp only [F]; ring
      rw [hF_rw, innerPi_sub_right, innerPi_smul_right, innerPi_smul_right, huc1_norm, horth1]
      unfold dampedCosine; ring
    have hQ_ge : Q0 ≤ ω / γ := by
      rw [hγ_eq_target, div_div_cancel₀ (ne_of_gt hω)]
    have hσ_eq : entropyProd M1 = p_act * ((kp - km) * Real.log (kp / km)) := by
      rw [addSilentState_entropyProd, biasedRing_entropyProd]
    have hσ_pos : 0 < entropyProd M1 := by
      rw [hσ_eq]
      have hpos : 0 < (ω ^ 2 / γ_ring) * (2 / (1 + Real.cos θ)) :=
        mul_pos (div_pos (sq_pos_of_pos hω) hγr_pos) (div_pos (by norm_num) h1pcos_pos)
      exact mul_pos hp0 (lt_of_lt_of_le hpos hσ_low)
    have hσ_ratio : |entropyProd M1 / (2 * V * ω ^ 2 / γ) - 1| ≤ ε := by
      have hden_pos : 0 < 2 * V * ω ^ 2 / γ := by positivity
      have hlow1 : 1 ≤ entropyProd M1 / (2 * V * ω ^ 2 / γ) := by
        rw [le_div_iff₀ hden_pos, hσ_eq]
        have h1 : (ω ^ 2 / γ_ring) * 1 ≤ (kp - km) * Real.log (kp / km) := by
          have := mul_le_mul_of_nonneg_left h2div_ge1 (show (0 : ℝ) ≤ ω ^ 2 / γ_ring by positivity)
          linarith
        have h2 : ω ^ 2 / γ ≤ ω ^ 2 / γ_ring := by
          rw [hγ_eq_tot]
          exact div_le_div_of_nonneg_left (sq_nonneg ω) hγr_pos (by nlinarith)
        have h3 : 2 * V * ω ^ 2 / γ = p_act * (ω ^ 2 / γ) := by dsimp only [p_act]; ring
        rw [h3]
        nlinarith [mul_le_mul_of_nonneg_left h2 (le_of_lt hp0), mul_le_mul_of_nonneg_left h1 (le_of_lt hp0)]
      have hhigh1 : entropyProd M1 / (2 * V * ω ^ 2 / γ) ≤ 1 + ε := by
        rw [div_le_iff₀ hden_pos, hσ_eq]
        have h1 : p_act * ((kp - km) * Real.log (kp / km)) ≤
            p_act * ((ω ^ 2 / γ_ring) * (2 / (1 + Real.cos θ)) * (1 / (1 - q))) :=
          mul_le_mul_of_nonneg_left hσ_high (le_of_lt hp0)
        have h2 : p_act * ((ω ^ 2 / γ_ring) * (2 / (1 + Real.cos θ)) * (1 / (1 - q))) =
            (2 * V * ω ^ 2 / γ) * ((1 + η) * (2 / (1 + Real.cos θ)) * (1 / (1 - q))) := by
          rw [hγ_eq_tot]; dsimp only [p_act]
          field_simp [ne_of_gt hγr_pos, show (1 + η : ℝ) ≠ 0 by linarith]
        have h3 := mul_le_mul_of_nonneg_left hfac_bound (le_of_lt hden_pos)
        have hrhs : (1 + ε) * (2 * V * ω ^ 2 / γ) = (2 * V * ω ^ 2 / γ) * (1 + ε) := mul_comm _ _
        rw [hrhs]
        exact le_trans h1 (by rw [h2]; exact h3)
      rw [abs_le]; constructor <;> linarith
    refine ⟨γ, N0 + 1, M1, uc1, ρ1, addSilentState_irreducible M0 p_act δ hp0 hp1 hδ_pos,
      hγ_pos, hQ_ge, ?_, hautocov, hσ_pos, hσ_ratio, hρ1_inv, hρ1_pi, hρ1_f, ?_⟩
    · intro i
      refine Fin.lastCases (by simp [uc1, extZero]) (fun a => by
        simp only [uc1, extZero, Fin.snoc_castSucc]; exact Real.abs_cos_le_one _) i
    · intro t _ i j
      exact semigroup_reflection_symmetry M1 ρ1 hρ1_inv hρ1_pi hρ1_k t i j

end BiasedRing

/-! ### Section 4: Equilibrium Ceiling, 2-State Telegraph, Rigidity, and Local Slope (`≤ 1/4`) -/

section EquilibriumAndLocalSlope

/-- Reversible generator is self-adjoint in `L²(π)`. -/
private lemma innerPi_gen_symm_of_reversible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : FiniteMarkovChain ι) (hrev : IsReversible M) (u v : ι → ℝ) :
    innerPi M (gen M u) v = innerPi M u (gen M v) := by
  have hgen_sym : ∀ w, gen M w = genSym M w := by
    intro w; funext i
    rw [gen_eq_sym_add_skew M w i]
    have hskew : genSkew M w i = 0 := by
      unfold genSkew
      have h0 : ∑ j : ι, current M i j * (w j - w i) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hc : current M i j = 0 := by unfold current; linarith [hrev i j]
        rw [hc, zero_mul]
      rw [h0, mul_zero]
    rw [hskew, add_zero]
  rw [hgen_sym u, hgen_sym v, innerPi_symm M (genSym M u) v, innerPi_genSym_symm M v u, innerPi_symm]

/-- Exact sum-of-squares identity for reversible chains:
`Var(f) - 2 R = ‖B x - ω x‖_π² + ‖B y - ω y‖_π²` where `B = -L` and `z = (x, y)`. -/
private lemma reversible_sos_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : FiniteMarkovChain ι) (hrev : IsReversible M) (f : ι → ℝ) (ω : ℝ) (z : ι → ℝ × ℝ)
    (hz : IsResolvent M ω (centered M f) z) :
    variance M f - 2 * spectralPeakOf M ω (centered M f) z =
      normSqPi M (fun i => -gen M (fun j => (z j).1) i - ω * (z i).1) +
      normSqPi M (fun i => -gen M (fun j => (z j).2) i - ω * (z i).2) := by
  let g := centered M f
  let x : ι → ℝ := fun i => (z i).1
  let y : ι → ℝ := fun i => (z i).2
  let Bx : ι → ℝ := fun i => -gen M x i
  let By : ι → ℝ := fun i => -gen M y i
  have hBx : ∀ i, Bx i = ω * y i + g i := fun i => by dsimp only [Bx, x, y, g]; linarith [hz.1 i]
  have hBy : ∀ i, By i = -ω * x i := fun i => by dsimp only [By, x, y]; linarith [hz.2 i]
  have hsym : innerPi M Bx y = innerPi M x By := by
    have h := innerPi_gen_symm_of_reversible M hrev x y
    unfold Bx By
    unfold innerPi at h ⊢
    simp only [mul_neg, neg_mul]
    rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib]
    exact congrArg Neg.neg h
  have hyg : innerPi M y g = -(ω * normSqPi M x + ω * normSqPi M y) := by
    have h1 : innerPi M Bx y = ω * normSqPi M y + innerPi M g y := by
      have hBx_fun : Bx = fun i => ω * y i + g i := funext hBx
      rw [hBx_fun, innerPi_add_left, innerPi_smul_left]; rfl
    have h2 : innerPi M x By = -ω * normSqPi M x := by
      have hBy_fun : By = fun i => (-ω) * x i := funext hBy
      rw [hBy_fun, innerPi_smul_right]; rfl
    rw [innerPi_symm M y g]; linarith
  have hR_eq : spectralPeakOf M ω g z = ω * innerPi M x g := by
    unfold spectralPeakOf innerPi; rfl
  have hvar_eq : variance M f = normSqPi M g := rfl
  have hexp1 : normSqPi M (fun i => Bx i - ω * x i) =
      ω ^ 2 * normSqPi M y + 2 * ω * innerPi M y g + normSqPi M g -
      2 * ω ^ 2 * innerPi M y x - 2 * ω * innerPi M g x + ω ^ 2 * normSqPi M x := by
    have hfun : (fun i => Bx i - ω * x i) = fun i => (ω * y i + g i) - ω * x i :=
      funext fun i => by rw [hBx i]
    rw [hfun]
    unfold normSqPi innerPi
    have hpt : ∀ i : ι, M.pi i * (ω * y i + g i - ω * x i) * (ω * y i + g i - ω * x i) =
        ω ^ 2 * (M.pi i * y i * y i) + 2 * ω * (M.pi i * y i * g i) + M.pi i * g i * g i -
        2 * ω ^ 2 * (M.pi i * y i * x i) - 2 * ω * (M.pi i * g i * x i) +
        ω ^ 2 * (M.pi i * x i * x i) := fun _ => by ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hexp2 : normSqPi M (fun i => By i - ω * y i) =
      ω ^ 2 * normSqPi M x + 2 * ω ^ 2 * innerPi M x y + ω ^ 2 * normSqPi M y := by
    have hfun : (fun i => By i - ω * y i) = fun i => -ω * x i - ω * y i :=
      funext fun i => by rw [hBy i]
    rw [hfun]
    unfold normSqPi innerPi
    have hpt : ∀ i : ι, M.pi i * (-ω * x i - ω * y i) * (-ω * x i - ω * y i) =
        ω ^ 2 * (M.pi i * x i * x i) + 2 * ω ^ 2 * (M.pi i * x i * y i) +
        ω ^ 2 * (M.pi i * y i * y i) := fun _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hvar_eq, hR_eq]
  change normSqPi M g - 2 * (ω * innerPi M x g) =
    normSqPi M (fun i => Bx i - ω * x i) + normSqPi M (fun i => By i - ω * y i)
  rw [hexp1, hexp2, hyg, innerPi_symm M y x, innerPi_symm M g x]
  ring

/-- 2-state symmetric telegraph chain on `Fin 2` (`π = (1/2, 1/2)`, `k₀₁ = k₁₀ = 1/2`). -/
private noncomputable def telegraphChain : FiniteMarkovChain (Fin 2) where
  pi := fun _ => (1 / 2 : ℝ)
  hpi_pos := fun _ => by norm_num
  hpi_sum := by norm_num [Fin.sum_univ_two]
  k := fun i j => if i = j then 0 else (1 / 2 : ℝ)
  hk_nonneg := fun i j => by split_ifs <;> norm_num
  hk_diag := fun i => by simp
  hk_rev_supp := fun i j => by
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp [h, h']
  hstat := fun i => by
    fin_cases i <;> simp [Fin.sum_univ_two]

private lemma telegraphChain_props :
    let M := telegraphChain
    let f : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1
    let z : Fin 2 → ℝ × ℝ := fun i => if i = 0 then (1 / 2, -1 / 2) else (-1 / 2, 1 / 2)
    IsIrreducible M ∧ IsReversible M ∧ (∀ i, |f i| ≤ 1) ∧
    entropyProd M = 0 ∧
    IsResolvent M 1 (centered M f) z ∧
    spectralPeakOf M 1 (centered M f) z = 1 / 2 := by
  intro M f z
  have hirr : IsIrreducible M := by
    intro i j
    by_cases h : i = j
    · subst h; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by simp [M, telegraphChain, h])
  have hrev : IsReversible M := by
    intro i j
    by_cases h : i = j
    · subst h; rfl
    · have h' : j ≠ i := Ne.symm h
      simp [flow, M, telegraphChain, h, h']
  have hf_bd : ∀ i, |f i| ≤ 1 := fun i => by fin_cases i <;> norm_num [f]
  have hσ0 : entropyProd M = 0 := by
    unfold entropyProd
    have h0 : ∀ i j : Fin 2, current M i j = 0 := fun i j => by
      unfold current; linarith [hrev i j]
    simp [h0]
  have hexp0 : expPi M f = 0 := by
    unfold expPi; simp [Fin.sum_univ_two, M, telegraphChain, f]
  have hcent : centered M f = f := by funext i; simp [centered, hexp0]
  have hres : IsResolvent M 1 (centered M f) z := by
    rw [hcent]
    constructor <;> intro i <;> fin_cases i <;>
      simp [gen, Fin.sum_univ_two, M, telegraphChain, f, z] <;> norm_num
  have hpeak : spectralPeakOf M 1 (centered M f) z = 1 / 2 := by
    rw [hcent]; unfold spectralPeakOf
    simp [Fin.sum_univ_two, M, telegraphChain, f, z]; norm_num
  exact ⟨hirr, hrev, hf_bd, hσ0, hres, hpeak⟩

private lemma variance_eq_normSq_sub_exp_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : FiniteMarkovChain ι) (f : ι → ℝ) :
    variance M f = normSqPi M f - (expPi M f) ^ 2 := by
  unfold variance normSqPi innerPi centered expPi
  set μ := ∑ i : ι, M.pi i * f i
  have hexp : ∀ i : ι, M.pi i * (f i - μ) * (f i - μ) =
      M.pi i * f i * f i - 2 * μ * (M.pi i * f i) + μ ^ 2 * M.pi i := fun _ => by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, M.hpi_sum]
  ring

private lemma normSqPi_le_one_of_abs_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : FiniteMarkovChain ι) (f : ι → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    normSqPi M f ≤ 1 := by
  unfold normSqPi innerPi
  have hle : ∑ i : ι, M.pi i * f i * f i ≤ ∑ i : ι, M.pi i := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hsq : f i * f i ≤ 1 := by
      have h1 := sq_le_sq.mpr (show |f i| ≤ |(1 : ℝ)| by simpa using hf i)
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsq (le_of_lt (M.hpi_pos i))
    linarith
  rwa [M.hpi_sum] at hle

set_option maxHeartbeats 800000 in
/-- Public statement #11 (`equilibrium_bound_and_prop_4_1_local_slope`, Section 4.2 & Prop 4.1). -/
theorem equilibrium_bound_and_prop_4_1_local_slope_proof :
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (M : FiniteMarkovChain ι)
        (f : ι → ℝ) (ω : ℝ) (z : ι → ℝ × ℝ),
        IsReversible M → (∀ i, |f i| ≤ 1) → 0 < ω →
        IsResolvent M ω (centered M f) z →
        spectralPeakOf M ω (centered M f) z ≤ variance M f / 2 ∧
        variance M f / 2 ≤ 1 / 2) ∧
    (∃ (M : FiniteMarkovChain (Fin 2)) (f : Fin 2 → ℝ) (z : Fin 2 → ℝ × ℝ),
        IsIrreducible M ∧ IsReversible M ∧ (∀ i, |f i| ≤ 1) ∧
        IsResolvent M 1 (centered M f) z ∧
        spectralPeakOf M 1 (centered M f) z = 1 / 2) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (M0 : FiniteMarkovChain ι)
        (f : ι → ℝ) (z0 : ι → ℝ × ℝ),
        IsReversible M0 → (∀ i, |f i| ≤ 1) →
        IsResolvent M0 1 (centered M0 f) z0 →
        spectralPeakOf M0 1 (centered M0 f) z0 = 1 / 2 →
        ((∀ i, f i = 1 ∨ f i = -1) ∧ expPi M0 f = 0 ∧ (∀ i, -gen M0 f i = f i)) ∧
        (∀ (aSkew : ι → ι → ℝ),
          (∀ i, aSkew i i = 0) →
          (∀ i j, M0.pi i * aSkew i j = -(M0.pi j * aSkew j i)) →
          (∀ i, ∑ j, aSkew i j = 0) →
          (∀ i j, aSkew i j ≠ 0 → 0 < M0.k i j) →
          ∃ (c2 σ2 : ℝ), 0 ≤ σ2 ∧ c2 ≤ (1 / 4 : ℝ) * σ2 ∧
            ∀ (ε0 : ℝ), 0 < ε0 →
              ∀ (Mε : ℝ → FiniteMarkovChain ι) (zε : ℝ → ι → ℝ × ℝ),
                (∀ ε, |ε| < ε0 → (Mε ε).pi = M0.pi ∧
                  (∀ i j, (Mε ε).k i j = M0.k i j + ε * aSkew i j) ∧
                  IsResolvent (Mε ε) 1 (centered (Mε ε) f) (zε ε)) →
                Tendsto (fun ε : ℝ =>
                    (spectralPeakOf (Mε ε) 1 (centered (Mε ε) f) (zε ε) - 1 / 2) / ε ^ 2)
                  (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds c2) ∧
                Tendsto (fun ε : ℝ => entropyProd (Mε ε) / ε ^ 2)
                  (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds σ2))) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Reversible bound R ≤ V/2 ≤ 1/2.
    intro ι _ _ M f ω z hrev hf _ hz
    have hsos := reversible_sos_identity M hrev f ω z hz
    have hnn1 := normSqPi_nonneg M (fun i => -gen M (fun j => (z j).1) i - ω * (z i).1)
    have hnn2 := normSqPi_nonneg M (fun i => -gen M (fun j => (z j).2) i - ω * (z i).2)
    have hvar_le : variance M f ≤ 1 := by
      rw [variance_eq_normSq_sub_exp_sq M f]
      linarith [normSqPi_le_one_of_abs_le_one M f hf, sq_nonneg (expPi M f)]
    exact ⟨by linarith, by linarith⟩
  · -- Part 2: 2-state symmetric telegraph witness.
    have hp := telegraphChain_props
    exact ⟨telegraphChain, fun i => if i = 0 then 1 else -1,
      fun i => if i = 0 then (1 / 2, -1 / 2) else (-1 / 2, 1 / 2),
      hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  · -- Part 3: Extremizer rigidity and Proposition 4.1 local slope ≤ 1/4.
    intro ι _ _ M0 f z0 hrev hf hz0 hR0
    have hsos := reversible_sos_identity M0 hrev f 1 z0 hz0
    have hnn1 := normSqPi_nonneg M0 (fun i => -gen M0 (fun j => (z0 j).1) i - 1 * (z0 i).1)
    have hnn2 := normSqPi_nonneg M0 (fun i => -gen M0 (fun j => (z0 j).2) i - 1 * (z0 i).2)
    have hvar_eq1 : variance M0 f = 1 := by
      have h1 : variance M0 f ≤ 1 := by
        rw [variance_eq_normSq_sub_exp_sq M0 f]
        linarith [normSqPi_le_one_of_abs_le_one M0 f hf, sq_nonneg (expPi M0 f)]
      linarith
    have hexp0 : expPi M0 f = 0 := by
      have hsq : (expPi M0 f) ^ 2 ≤ 0 := by
        linarith [variance_eq_normSq_sub_exp_sq M0 f, normSqPi_le_one_of_abs_le_one M0 f hf, hvar_eq1]
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    have hnorm1 : normSqPi M0 f = 1 := by
      have hsq0 : (expPi M0 f) ^ 2 = 0 := by rw [hexp0]; ring
      linarith [variance_eq_normSq_sub_exp_sq M0 f, hvar_eq1, hsq0]
    have hpm1 : ∀ i, f i = 1 ∨ f i = -1 := by
      have hsum0 : ∑ i : ι, M0.pi i * (1 - (f i) ^ 2) = 0 := by
        have h1 : ∑ i : ι, M0.pi i * (1 - (f i) ^ 2) = (∑ i : ι, M0.pi i) - normSqPi M0 f := by
          unfold normSqPi innerPi
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1, M0.hpi_sum, hnorm1, sub_self]
      have hnonneg : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ M0.pi i * (1 - (f i) ^ 2) := fun i _ => by
        have hsq : (f i) ^ 2 ≤ 1 := by
          have := sq_le_sq.mpr (show |f i| ≤ |(1 : ℝ)| by simpa using hf i)
          nlinarith
        exact mul_nonneg (le_of_lt (M0.hpi_pos i)) (by linarith)
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 i (Finset.mem_univ i)
      have h1mf : 1 - (f i) ^ 2 = 0 := (mul_eq_zero.mp hi).resolve_left (ne_of_gt (M0.hpi_pos i))
      have hfac : (f i - 1) * (f i + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h | h
      · left; linarith
      · right; linarith
    have hcent0 : centered M0 f = f := by funext i; simp [centered, hexp0]
    have hz0' : IsResolvent M0 1 f z0 := hcent0 ▸ hz0
    have hBx_eq : ∀ i, -gen M0 (fun j => (z0 j).1) i = (z0 i).1 := by
      have h0 : normSqPi M0 (fun i => -gen M0 (fun j => (z0 j).1) i - 1 * (z0 i).1) = 0 := by
        linarith
      intro i
      have hi := (normSqPi_eq_zero_iff M0 _).mp h0 i
      linarith
    have hBy_eq : ∀ i, -gen M0 (fun j => (z0 j).2) i = (z0 i).2 := by
      have h0 : normSqPi M0 (fun i => -gen M0 (fun j => (z0 j).2) i - 1 * (z0 i).2) = 0 := by
        linarith
      intro i
      have hi := (normSqPi_eq_zero_iff M0 _).mp h0 i
      linarith
    have hx0_eq : ∀ i, (z0 i).1 = (1 / 2 : ℝ) * f i := by
      intro i
      have h1 : (z0 i).1 = (z0 i).2 + f i := by linarith [hBx_eq i, hz0'.1 i]
      have h2 : (z0 i).2 = -(z0 i).1 := by linarith [hBy_eq i, hz0'.2 i]
      linarith
    have hy0_eq : ∀ i, (z0 i).2 = -(1 / 2 : ℝ) * f i := by
      intro i; linarith [hBy_eq i, hz0'.2 i, hx0_eq i]
    have hBf : ∀ i, -gen M0 f i = f i := by
      intro i
      have hf2 : f = fun j => 2 * (z0 j).1 := funext fun j => by linarith [hx0_eq j]
      rw [hf2, congr_fun (gen_smul M0 2 (fun j => (z0 j).1)) i]
      linarith [hBx_eq i]
    refine ⟨⟨hpm1, hexp0, hBf⟩, ?_⟩
    -- Now prove the local regular-perturbation bound c2 ≤ (1/4) * σ2.
    intro aSkew ha_diag ha_skew ha_row ha_supp
    let B : (ι → ℝ) → (ι → ℝ) := fun u i => -gen M0 u i
    let A : (ι → ℝ) → (ι → ℝ) := fun u i => ∑ j : ι, aSkew i j * u j
    have hB_symm : ∀ u v, innerPi M0 (B u) v = innerPi M0 u (B v) := by
      intro u v
      have h := innerPi_gen_symm_of_reversible M0 hrev u v
      unfold B innerPi at h ⊢
      simp only [mul_neg, neg_mul]
      rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib]
      exact congrArg Neg.neg h
    have hB_add : ∀ u v, B (fun i => u i + v i) = fun i => B u i + B v i := fun u v => by
      funext i; dsimp only [B]; rw [congr_fun (gen_add M0 u v) i]; ring
    have hB_sub : ∀ u v, B (fun i => u i - v i) = fun i => B u i - B v i := fun u v => by
      funext i; dsimp only [B]; rw [congr_fun (gen_sub M0 u v) i]; ring
    have hB_smul : ∀ c u, B (fun i => c * u i) = fun i => c * B u i := fun c u => by
      funext i; dsimp only [B]; rw [congr_fun (gen_smul M0 c u) i]; ring
    have hA_diff : ∀ u i, A u i = ∑ j : ι, aSkew i j * (u j - u i) := fun u i => by
      dsimp only [A]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ha_row i, zero_mul, sub_zero]
    have hA_add : ∀ u v, A (fun i => u i + v i) = fun i => A u i + A v i := fun u v => by
      funext i; dsimp only [A]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hA_smul : ∀ c u, A (fun i => c * u i) = fun i => c * A u i := fun c u => by
      funext i; dsimp only [A]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hA_skew_inner : ∀ u v, innerPi M0 u (A v) = -innerPi M0 (A u) v := by
      intro u v
      unfold innerPi A
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hs := ha_skew j i
      calc M0.pi j * u j * (aSkew j i * v i) = (M0.pi j * aSkew j i) * u j * v i := by ring
        _ = (-(M0.pi i * aSkew i j)) * u j * v i := by rw [hs]
        _ = -(M0.pi i * (aSkew i j * u j) * v i) := by ring
    -- Solve (I + B²) φ = A f via injectivity on finite-dimensional ι → ℝ.
    let opIB2 : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
      { toFun := fun u i => u i + B (B u) i
        map_add' := fun u v => by
          funext i
          simp only [Pi.add_apply]
          change u i + v i + B (B (fun j => u j + v j)) i = (u i + B (B u) i) + (v i + B (B v) i)
          rw [hB_add u v, hB_add (B u) (B v)]; ring
        map_smul' := fun c u => by
          funext i
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          change c * u i + B (B (fun j => c * u j)) i = c * (u i + B (B u) i)
          rw [hB_smul c u, hB_smul c (B u)]; ring }
    have hop_inj : Function.Injective opIB2 := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      have h0 : innerPi M0 u (opIB2 u) = 0 := by rw [hu]; unfold innerPi; simp
      have hpos : innerPi M0 u (opIB2 u) = normSqPi M0 u + normSqPi M0 (B u) := by
        dsimp only [opIB2, LinearMap.coe_mk, AddHom.coe_mk]
        rw [innerPi_add_right, ← hB_symm u (B u)]; rfl
      have hnu : normSqPi M0 u = 0 := by linarith [h0, hpos, normSqPi_nonneg M0 u, normSqPi_nonneg M0 (B u)]
      funext i; exact (normSqPi_eq_zero_iff M0 u).mp hnu i
    have hop_surj : Function.Surjective opIB2 :=
      LinearMap.injective_iff_surjective.mp hop_inj
    obtain ⟨φ, hφ⟩ := hop_surj (A f)
    have hφ_eq : ∀ i, φ i + B (B φ) i = A f i := fun i => congr_fun hφ i
    -- Define σ2 and c2.
    let σ2 : ℝ := 2 * ∑ i : ι, ∑ j : ι,
      if 0 < flow M0 i j then (M0.pi i * aSkew i j) ^ 2 / flow M0 i j else 0
    let c2 : ℝ := (1 / 2 : ℝ) * innerPi M0 (A f) φ
    have hσ2_nonneg : 0 ≤ σ2 := by
      dsimp only [σ2]
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
      split_ifs with h
      · exact div_nonneg (sq_nonneg _) (le_of_lt h)
      · exact le_refl 0
    -- Prove c2 ≤ (1/4) * σ2.
    have hc2_le : c2 ≤ (1 / 4 : ℝ) * σ2 := by
      have hX_eq : innerPi M0 φ (A f) = normSqPi M0 φ + normSqPi M0 (B φ) := by
        have hfun : A f = fun i => φ i + B (B φ) i := funext fun i => (hφ_eq i).symm
        rw [hfun, innerPi_add_right, ← hB_symm φ (B φ)]; rfl
      have hX_nonneg : 0 ≤ innerPi M0 φ (A f) := by
        rw [hX_eq]; linarith [normSqPi_nonneg M0 φ, normSqPi_nonneg M0 (B φ)]
      have h2D_le : 2 * dirichlet M0 φ ≤ innerPi M0 φ (A f) := by
        have hD : dirichlet M0 φ = innerPi M0 φ (B φ) := by
          rw [dirichlet_eq_neg_inner]
          unfold B innerPi
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        have hsq : 0 ≤ normSqPi M0 (fun i => φ i - B φ i) := normSqPi_nonneg M0 _
        have hexp : normSqPi M0 (fun i => φ i - B φ i) =
            normSqPi M0 φ - 2 * innerPi M0 φ (B φ) + normSqPi M0 (B φ) := by
          unfold normSqPi innerPi
          have hpt : ∀ i : ι, M0.pi i * (φ i - B φ i) * (φ i - B φ i) =
              M0.pi i * φ i * φ i - 2 * (M0.pi i * φ i * B φ i) + M0.pi i * B φ i * B φ i :=
            fun _ => by ring
          simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        linarith
      -- Rewrite innerPi M0 φ (A f) = -(1/2) ∑_{i, j} (π_i aSkew_{ij}) (f_i + f_j) (φ_j - φ_i).
      have hpair : innerPi M0 φ (A f) =
          -(1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
            (M0.pi i * aSkew i j) * (f i + f j) * (φ j - φ i) := by
        have h1 : innerPi M0 φ (A f) = -∑ i : ι, ∑ j : ι, (M0.pi i * aSkew i j) * f i * (φ j - φ i) := by
          rw [hA_skew_inner φ f, innerPi_symm M0 (A φ) f]
          congr 1
          unfold innerPi
          simp_rw [hA_diff φ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        have h2 : ∑ i : ι, ∑ j : ι, (M0.pi i * aSkew i j) * f i * (φ j - φ i) =
            ∑ i : ι, ∑ j : ι, (M0.pi i * aSkew i j) * f j * (φ j - φ i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hs := ha_skew j i
          calc (M0.pi j * aSkew j i) * f j * (φ i - φ j)
              = (-(M0.pi i * aSkew i j)) * f j * (φ i - φ j) := by rw [hs]
            _ = (M0.pi i * aSkew i j) * f j * (φ j - φ i) := by ring
        have h3 : ∑ i : ι, ∑ j : ι, (M0.pi i * aSkew i j) * (f i + f j) * (φ j - φ i) =
            (∑ i : ι, ∑ j : ι, (M0.pi i * aSkew i j) * f i * (φ j - φ i)) +
            (∑ i : ι, ∑ j : ι, (M0.pi i * aSkew i j) * f j * (φ j - φ i)) := by
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        linarith
      have habs_le : innerPi M0 φ (A f) ≤
          ∑ i : ι, ∑ j : ι, |M0.pi i * aSkew i j| * |φ j - φ i| := by
        calc innerPi M0 φ (A f) ≤ |innerPi M0 φ (A f)| := le_abs_self _
          _ = (1 / 2 : ℝ) * |∑ i : ι, ∑ j : ι, (M0.pi i * aSkew i j) * (f i + f j) * (φ j - φ i)| := by
              rw [hpair, abs_mul]; norm_num
          _ ≤ (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, |(M0.pi i * aSkew i j) * (f i + f j) * (φ j - φ i)| := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              exact le_trans (Finset.abs_sum_le_sum_abs _ _)
                (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ i : ι, ∑ j : ι, |M0.pi i * aSkew i j| * |φ j - φ i| := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul, abs_mul]
              have hfij : |f i + f j| ≤ 2 :=
                le_trans (abs_add_le _ _) (by linarith [hf i, hf j])
              have hnn : 0 ≤ |M0.pi i * aSkew i j| * |φ j - φ i| :=
                mul_nonneg (abs_nonneg _) (abs_nonneg _)
              nlinarith
      -- Cauchy-Schwarz on Finset.univ × Finset.univ.
      have hcs_sq : (innerPi M0 φ (A f)) ^ 2 ≤ σ2 * dirichlet M0 φ := by
        let u : ι × ι → ℝ := fun p =>
          if 0 < flow M0 p.1 p.2 then |M0.pi p.1 * aSkew p.1 p.2| / Real.sqrt (flow M0 p.1 p.2) else 0
        let v : ι × ι → ℝ := fun p =>
          Real.sqrt (flow M0 p.1 p.2) * |φ p.2 - φ p.1|
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι)) u v
        have hL : ∑ p : ι × ι, u p * v p = ∑ i : ι, ∑ j : ι, |M0.pi i * aSkew i j| * |φ j - φ i| := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          dsimp only [u, v]
          split_ifs with h
          · have hsq : Real.sqrt (flow M0 i j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h)
            field_simp [hsq]
          · have hk0 : M0.k i j = 0 := by
              have hnn := M0.hk_nonneg i j
              have hnp : ¬ 0 < M0.k i j := fun hk => h (mul_pos (M0.hpi_pos i) hk)
              linarith
            have ha0 : aSkew i j = 0 := by
              by_contra hne; exact (ne_of_gt (ha_supp i j hne)) hk0
            simp [ha0]
        have hR1 : ∑ p : ι × ι, (u p) ^ 2 = σ2 / 2 := by
          rw [Fintype.sum_prod_type]
          dsimp only [σ2]
          have h1 : (2 * ∑ i : ι, ∑ j : ι,
              if 0 < flow M0 i j then (M0.pi i * aSkew i j) ^ 2 / flow M0 i j else 0) / 2 =
              ∑ i : ι, ∑ j : ι,
              if 0 < flow M0 i j then (M0.pi i * aSkew i j) ^ 2 / flow M0 i j else 0 := by ring
          rw [h1]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          dsimp only [u]
          split_ifs with h
          · rw [div_pow, sq_abs, Real.sq_sqrt (le_of_lt h)]
          · ring
        have hR2 : ∑ p : ι × ι, (v p) ^ 2 = 2 * dirichlet M0 φ := by
          rw [Fintype.sum_prod_type]
          unfold dirichlet
          have htraf : ∀ i j : ι, traffic M0 i j = 2 * flow M0 i j := fun i j => by
            unfold traffic; linarith [hrev i j]
          simp_rw [htraf]
          have h1 : 2 * ((1 / 4 : ℝ) * ∑ i : ι, ∑ j : ι, 2 * flow M0 i j * (φ j - φ i) ^ 2) =
              ∑ i : ι, ∑ j : ι, flow M0 i j * (φ j - φ i) ^ 2 := by
            rw [← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [h1]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          dsimp only [v]
          rw [mul_pow, Real.sq_sqrt (flow_nonneg M0 i j), sq_abs]
        rw [hL, hR1, hR2] at hcs
        have hsq_le : (innerPi M0 φ (A f)) ^ 2 ≤
            (∑ i : ι, ∑ j : ι, |M0.pi i * aSkew i j| * |φ j - φ i|) ^ 2 := by
          nlinarith [habs_le, hX_nonneg]
        linarith
      have hc2_eq : c2 = (1 / 2 : ℝ) * innerPi M0 φ (A f) := by
        dsimp only [c2]; rw [innerPi_symm]
      rw [hc2_eq]
      nlinarith [hcs_sq, h2D_le, hX_nonneg, hσ2_nonneg]
    -- Choose ε0 > 0 small enough for both flow positivity and uniform remainder bound.
    -- Explicit bound ‖A u‖_π² ≤ M_A² ‖u‖_π².
    let M_A_sq : ℝ := ∑ i : ι, ∑ j : ι, (M0.pi i / M0.pi j) * (aSkew i j) ^ 2
    have hMA_nonneg : 0 ≤ M_A_sq :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (div_nonneg (le_of_lt (M0.hpi_pos i)) (le_of_lt (M0.hpi_pos j))) (sq_nonneg _)
    have hA_bound : ∀ u : ι → ℝ, normSqPi M0 (A u) ≤ M_A_sq * normSqPi M0 u := by
      intro u
      unfold normSqPi innerPi
      have hrow : ∀ i : ι, M0.pi i * (A u i) * (A u i) ≤
          (∑ j : ι, (M0.pi i / M0.pi j) * (aSkew i j) ^ 2) * (∑ j : ι, M0.pi j * u j * u j) := by
        intro i
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
          (fun j => (aSkew i j / Real.sqrt (M0.pi j))) (fun j => Real.sqrt (M0.pi j) * u j)
        have hL : ∑ j : ι, (aSkew i j / Real.sqrt (M0.pi j)) * (Real.sqrt (M0.pi j) * u j) = A u i := by
          dsimp only [A]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hsq : Real.sqrt (M0.pi j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (M0.hpi_pos j))
          field_simp [hsq]
        have hR1 : ∑ j : ι, (aSkew i j / Real.sqrt (M0.pi j)) ^ 2 =
            ∑ j : ι, (aSkew i j) ^ 2 / M0.pi j := by
          refine Finset.sum_congr rfl fun j _ => by rw [div_pow, Real.sq_sqrt (le_of_lt (M0.hpi_pos j))]
        have hR2 : ∑ j : ι, (Real.sqrt (M0.pi j) * u j) ^ 2 = ∑ j : ι, M0.pi j * u j * u j := by
          refine Finset.sum_congr rfl fun j _ => by
            rw [mul_pow, Real.sq_sqrt (le_of_lt (M0.hpi_pos j))]; ring
        rw [hL, hR1, hR2] at hcs
        have hmul := mul_le_mul_of_nonneg_left hcs (le_of_lt (M0.hpi_pos i))
        have hL' : M0.pi i * (A u i) ^ 2 = M0.pi i * A u i * A u i := by ring
        have hR' : M0.pi i * ((∑ j : ι, (aSkew i j) ^ 2 / M0.pi j) * ∑ j : ι, M0.pi j * u j * u j) =
            (∑ j : ι, (M0.pi i / M0.pi j) * (aSkew i j) ^ 2) * ∑ j : ι, M0.pi j * u j * u j := by
          rw [← mul_assoc]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      calc ∑ i : ι, M0.pi i * A u i * A u i
          ≤ ∑ i : ι, (∑ j : ι, (M0.pi i / M0.pi j) * (aSkew i j) ^ 2) * (∑ j : ι, M0.pi j * u j * u j) :=
            Finset.sum_le_sum fun i _ => hrow i
        _ = M_A_sq * ∑ j : ι, M0.pi j * u j * u j := by rw [← Finset.sum_mul]
    let ε_op : ℝ := 1 / (2 * (Real.sqrt M_A_sq + 1))
    have hε_op_pos : 0 < ε_op := by positivity
    -- Also bound |ε * c_{ij}| ≤ a0_{ij} / 2 for every positive-flow edge.
    let edgeBound : ι × ι → ℝ := fun p =>
      if 0 < flow M0 p.1 p.2 then flow M0 p.1 p.2 / (2 * (|M0.pi p.1 * aSkew p.1 p.2| + 1)) else 1
    let ε_int : ℝ := min ε_op (Finset.univ.inf' (by
      have hne : Nonempty ι := by
        by_contra h
        let _ : IsEmpty ι := not_nonempty_iff.mp h
        have := M0.hpi_sum; simp at this
      exact Finset.univ_nonempty) edgeBound)
    have hε_int_pos : 0 < ε_int := by
      refine lt_min hε_op_pos ?_
      rw [Finset.lt_inf'_iff]
      intro p _
      dsimp only [edgeBound]
      split_ifs with h
      · positivity
      · norm_num
    refine ⟨c2, σ2, hσ2_nonneg, hc2_le, ?_⟩
    intro ε0_ext hε0_ext Mε zε hMε_ext
    let ε0 : ℝ := min ε_int ε0_ext
    have hε0_pos : 0 < ε0 := lt_min hε_int_pos hε0_ext
    have hMε : ∀ ε, |ε| < ε0 → (Mε ε).pi = M0.pi ∧
        (∀ i j, (Mε ε).k i j = M0.k i j + ε * aSkew i j) ∧
        IsResolvent (Mε ε) 1 (centered (Mε ε) f) (zε ε) :=
      fun ε hε => hMε_ext ε (lt_of_lt_of_le hε (min_le_right _ _))
    -- First-order correctors x1, y1.
    let x1 : ι → ℝ := fun i => (1 / 2 : ℝ) * (B φ i - φ i)
    let y1 : ι → ℝ := fun i => -(1 / 2 : ℝ) * (B φ i + φ i)
    have hx1_eq : ∀ i, B x1 i - y1 i = (1 / 2 : ℝ) * A f i := fun i => by
      have hfun : x1 = fun j => (1 / 2 : ℝ) * B φ j - (1 / 2 : ℝ) * φ j := funext fun _ => by dsimp only [x1]; ring
      rw [hfun, congr_fun (hB_sub _ _) i, congr_fun (hB_smul _ _) i, congr_fun (hB_smul _ _) i]
      dsimp only [y1]; linarith [hφ_eq i]
    have hy1_eq : ∀ i, B y1 i + x1 i = -(1 / 2 : ℝ) * A f i := fun i => by
      have hfun : y1 = fun j => (-(1 / 2 : ℝ)) * B φ j + (-(1 / 2 : ℝ)) * φ j :=
        funext fun _ => by dsimp only [y1]; ring
      rw [hfun, congr_fun (hB_add _ _) i, congr_fun (hB_smul _ _) i, congr_fun (hB_smul _ _) i]
      dsimp only [x1]; linarith [hφ_eq i]
    have hfx1 : innerPi M0 f x1 = 0 := by
      have hfun : x1 = fun j => (1 / 2 : ℝ) * B φ j - (1 / 2 : ℝ) * φ j := funext fun _ => by dsimp only [x1]; ring
      rw [hfun, innerPi_sub_right, innerPi_smul_right, innerPi_smul_right, ← hB_symm f φ]
      have hBf_fun : B f = f := funext hBf
      rw [hBf_fun]; ring
    constructor
    · -- Limit (R_ε - 1/2) / ε² → c2.
      let C_rem : ℝ := 2 * Real.sqrt (normSqPi M0 (A x1) + normSqPi M0 (A y1))
      have hbound_ε : ∀ ε : ℝ, |ε| < ε0 → ε ≠ 0 →
          |(spectralPeakOf (Mε ε) 1 (centered (Mε ε) f) (zε ε) - 1 / 2) / ε ^ 2 - c2| ≤
          |ε| * (Real.sqrt (normSqPi M0 (A f)) * C_rem) := by
        intro ε hε_lt hε_ne
        obtain ⟨hpi_eq, hk_eq, hzε⟩ := hMε ε hε_lt
        have hcent_ε : centered (Mε ε) f = f := by
          funext i; unfold centered expPi; rw [hpi_eq]; exact by simp [show ∑ j, M0.pi j * f j = 0 from hexp0]
        have hzε' : IsResolvent (Mε ε) 1 f (zε ε) := hcent_ε ▸ hzε
        have hgen_ε : ∀ u i, gen (Mε ε) u i = -B u i + ε * A u i := by
          intro u i
          have hBneg : -B u i = ∑ j : ι, M0.k i j * (u j - u i) := by dsimp only [B, gen]; ring
          unfold gen
          rw [hBneg, hA_diff u i, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by rw [hk_eq i j]; ring
        let rx : ι → ℝ := fun i => ((zε ε i).1 - (1 / 2 : ℝ) * f i - ε * x1 i) / ε ^ 2
        let ry : ι → ℝ := fun i => ((zε ε i).2 + (1 / 2 : ℝ) * f i - ε * y1 i) / ε ^ 2
        have hzx_split : (fun i => (zε ε i).1) = fun i => (1 / 2 : ℝ) * f i + ε * x1 i + ε ^ 2 * rx i := by
          funext i; dsimp only [rx]; field_simp [hε_ne]; ring
        have hzy_split : (fun i => (zε ε i).2) = fun i => -(1 / 2 : ℝ) * f i + ε * y1 i + ε ^ 2 * ry i := by
          funext i; dsimp only [ry]; field_simp [hε_ne]; ring
        have hreq1 : ∀ i, B rx i - ry i - ε * A rx i = A x1 i := by
          intro i
          have h1 := hzε'.1 i
          rw [hgen_ε, hzx_split] at h1
          have hB1 : B (fun j => (1 / 2 : ℝ) * f j + ε * x1 j + ε ^ 2 * rx j) i =
              (1 / 2 : ℝ) * f i + ε * B x1 i + ε ^ 2 * B rx i := by
            rw [congr_fun (hB_add (fun j => (1 / 2 : ℝ) * f j + ε * x1 j) (fun j => ε ^ 2 * rx j)) i,
              congr_fun (hB_add (fun j => (1 / 2 : ℝ) * f j) (fun j => ε * x1 j)) i,
              congr_fun (hB_smul (1 / 2 : ℝ) f) i, congr_fun (hB_smul ε x1) i,
              congr_fun (hB_smul (ε ^ 2) rx) i]
            have hBf_i : B f i = f i := hBf i
            rw [hBf_i]
          have hA1 : A (fun j => (1 / 2 : ℝ) * f j + ε * x1 j + ε ^ 2 * rx j) i =
              (1 / 2 : ℝ) * A f i + ε * A x1 i + ε ^ 2 * A rx i := by
            rw [congr_fun (hA_add (fun j => (1 / 2 : ℝ) * f j + ε * x1 j) (fun j => ε ^ 2 * rx j)) i,
              congr_fun (hA_add (fun j => (1 / 2 : ℝ) * f j) (fun j => ε * x1 j)) i,
              congr_fun (hA_smul (1 / 2 : ℝ) f) i, congr_fun (hA_smul ε x1) i,
              congr_fun (hA_smul (ε ^ 2) rx) i]
          have hzy_i : (zε ε i).2 = -(1 / 2 : ℝ) * f i + ε * y1 i + ε ^ 2 * ry i :=
            congr_fun hzy_split i
          rw [hB1, hA1, hzy_i] at h1
          have hmul : ε ^ 2 * (B rx i - ry i - ε * A rx i - A x1 i) = 0 := by
            have hmul_x := congrArg (ε * ·) (hx1_eq i)
            have hexp : ε ^ 2 * (B rx i - ry i - ε * A rx i - A x1 i) =
                -(-(1 / 2 * f i + ε * B x1 i + ε ^ 2 * B rx i) +
                  ε * (1 / 2 * A f i + ε * A x1 i + ε ^ 2 * A rx i) -
                  (-1 * (-(1 / 2) * f i + ε * y1 i + ε ^ 2 * ry i) - f i)) -
                (ε * (B x1 i - y1 i) - ε * (1 / 2 * A f i)) := by ring
            linarith [h1, hmul_x, hexp]
          have hzero := (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hε_ne)
          linarith
        have hreq2 : ∀ i, B ry i + rx i - ε * A ry i = A y1 i := by
          intro i
          have h2 := hzε'.2 i
          rw [hgen_ε, hzy_split] at h2
          have hB2 : B (fun j => -(1 / 2 : ℝ) * f j + ε * y1 j + ε ^ 2 * ry j) i =
              -(1 / 2 : ℝ) * f i + ε * B y1 i + ε ^ 2 * B ry i := by
            rw [congr_fun (hB_add (fun j => -(1 / 2 : ℝ) * f j + ε * y1 j) (fun j => ε ^ 2 * ry j)) i,
              congr_fun (hB_add (fun j => -(1 / 2 : ℝ) * f j) (fun j => ε * y1 j)) i,
              congr_fun (hB_smul (-(1 / 2 : ℝ)) f) i, congr_fun (hB_smul ε y1) i,
              congr_fun (hB_smul (ε ^ 2) ry) i]
            have hBf_i : B f i = f i := hBf i
            rw [hBf_i]
          have hA2 : A (fun j => -(1 / 2 : ℝ) * f j + ε * y1 j + ε ^ 2 * ry j) i =
              -(1 / 2 : ℝ) * A f i + ε * A y1 i + ε ^ 2 * A ry i := by
            rw [congr_fun (hA_add (fun j => -(1 / 2 : ℝ) * f j + ε * y1 j) (fun j => ε ^ 2 * ry j)) i,
              congr_fun (hA_add (fun j => -(1 / 2 : ℝ) * f j) (fun j => ε * y1 j)) i,
              congr_fun (hA_smul (-(1 / 2 : ℝ)) f) i, congr_fun (hA_smul ε y1) i,
              congr_fun (hA_smul (ε ^ 2) ry) i]
          have hzx_i : (zε ε i).1 = (1 / 2 : ℝ) * f i + ε * x1 i + ε ^ 2 * rx i :=
            congr_fun hzx_split i
          rw [hB2, hA2, hzx_i] at h2
          have hmul : ε ^ 2 * (B ry i + rx i - ε * A ry i - A y1 i) = 0 := by
            have hmul_y := congrArg (ε * ·) (hy1_eq i)
            have hexp : ε ^ 2 * (B ry i + rx i - ε * A ry i - A y1 i) =
                (-(1 / 2) * f i + ε * B y1 i + ε ^ 2 * B ry i) -
                ε * (-(1 / 2) * A f i + ε * A y1 i + ε ^ 2 * A ry i) +
                ((1 / 2) * f i + ε * x1 i + ε ^ 2 * rx i) -
                (ε * (B y1 i + x1 i) - ε * (-(1 / 2) * A f i)) := by ring
            linarith [h2, hmul_y, hexp]
          have hzero := (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hε_ne)
          linarith
        -- Exact formula: (R_ε - 1/2) / ε² = c2 - (ε/2) ⟨A f, rx + ry⟩.
        have hR_diff : (spectralPeakOf (Mε ε) 1 (centered (Mε ε) f) (zε ε) - 1 / 2) / ε ^ 2 =
            innerPi M0 f rx := by
          rw [hcent_ε]
          have hR_val : spectralPeakOf (Mε ε) 1 f (zε ε) = innerPi M0 f (fun i => (zε ε i).1) := by
            unfold spectralPeakOf innerPi; rw [hpi_eq, one_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [hR_val, hzx_split,
            innerPi_add_right M0 f (fun i => (1 / 2 : ℝ) * f i + ε * x1 i) (fun i => ε ^ 2 * rx i),
            innerPi_add_right M0 f (fun i => (1 / 2 : ℝ) * f i) (fun i => ε * x1 i),
            innerPi_smul_right M0 (1 / 2 : ℝ) f f,
            innerPi_smul_right M0 ε f x1,
            innerPi_smul_right M0 (ε ^ 2) f rx]
          have hff : innerPi M0 f f = 1 := hnorm1
          rw [hff, hfx1]
          field_simp [hε_ne]; ring
        have hfrx_eq : innerPi M0 f rx = c2 - (ε / 2) * innerPi M0 (A f) (fun i => rx i + ry i) := by
          have h1 : innerPi M0 f (fun i => B rx i - ry i - ε * A rx i) = innerPi M0 f (A x1) :=
            congrArg (innerPi M0 f) (funext hreq1)
          have h2 : innerPi M0 f (fun i => B ry i + rx i - ε * A ry i) = innerPi M0 f (A y1) :=
            congrArg (innerPi M0 f) (funext hreq2)
          have hBf_fun : B f = f := funext hBf
          have h1' : innerPi M0 f rx - innerPi M0 f ry + ε * innerPi M0 (A f) rx = -innerPi M0 (A f) x1 := by
            rw [innerPi_sub_right, innerPi_sub_right, innerPi_smul_right, ← hB_symm f rx, hBf_fun,
              hA_skew_inner f rx, hA_skew_inner f x1] at h1
            linarith
          have h2' : innerPi M0 f ry + innerPi M0 f rx + ε * innerPi M0 (A f) ry = -innerPi M0 (A f) y1 := by
            rw [innerPi_sub_right, innerPi_add_right, innerPi_smul_right, ← hB_symm f ry, hBf_fun,
              hA_skew_inner f ry, hA_skew_inner f y1] at h2
            linarith
          have hx1y1 : (fun i => x1 i + y1 i) = fun i => -φ i := by
            funext i; dsimp only [x1, y1]; ring
          have hsum_xy : innerPi M0 (A f) x1 + innerPi M0 (A f) y1 = -innerPi M0 (A f) φ := by
            rw [← innerPi_add_right, hx1y1]
            unfold innerPi; rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [innerPi_add_right]
          dsimp only [c2]; linarith
        -- Uniform bound on ‖rx‖² + ‖ry‖² using ‖T0(rx, ry)‖² ≥ ‖rx‖² + ‖ry‖².
        have hT0_ge : normSqPi M0 rx + normSqPi M0 ry ≤
            normSqPi M0 (fun i => B rx i - ry i) + normSqPi M0 (fun i => B ry i + rx i) := by
          have hexp1 : normSqPi M0 (fun i => B rx i - ry i) =
              normSqPi M0 (B rx) - 2 * innerPi M0 (B rx) ry + normSqPi M0 ry := by
            unfold normSqPi innerPi
            have hpt : ∀ i, M0.pi i * (B rx i - ry i) * (B rx i - ry i) =
                M0.pi i * B rx i * B rx i - 2 * (M0.pi i * B rx i * ry i) + M0.pi i * ry i * ry i :=
              fun _ => by ring
            simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have hexp2 : normSqPi M0 (fun i => B ry i + rx i) =
              normSqPi M0 (B ry) + 2 * innerPi M0 (B ry) rx + normSqPi M0 rx := by
            unfold normSqPi innerPi
            have hpt : ∀ i, M0.pi i * (B ry i + rx i) * (B ry i + rx i) =
                M0.pi i * B ry i * B ry i + 2 * (M0.pi i * B ry i * rx i) + M0.pi i * rx i * rx i :=
              fun _ => by ring
            simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hexp1, hexp2, hB_symm rx ry, innerPi_symm M0 (B ry) rx]
          linarith [normSqPi_nonneg M0 (B rx), normSqPi_nonneg M0 (B ry)]
        have hT0_le : normSqPi M0 (fun i => B rx i - ry i) + normSqPi M0 (fun i => B ry i + rx i) ≤
            2 * (normSqPi M0 (A x1) + normSqPi M0 (A y1)) +
            2 * ε ^ 2 * M_A_sq * (normSqPi M0 rx + normSqPi M0 ry) := by
          have hsub1 : (fun i => B rx i - ry i) = fun i => A x1 i + ε * A rx i :=
            funext fun i => by linarith [hreq1 i]
          have hsub2 : (fun i => B ry i + rx i) = fun i => A y1 i + ε * A ry i :=
            funext fun i => by linarith [hreq2 i]
          have hadd_sq : ∀ u v : ι → ℝ, normSqPi M0 (fun i => u i + v i) ≤
              2 * normSqPi M0 u + 2 * normSqPi M0 v := by
            intro u v
            have h0 := normSqPi_nonneg M0 (fun i => u i - v i)
            unfold normSqPi innerPi at h0 ⊢
            have hpt : ∀ i, M0.pi i * (u i + v i) * (u i + v i) + M0.pi i * (u i - v i) * (u i - v i) =
                2 * (M0.pi i * u i * u i) + 2 * (M0.pi i * v i * v i) := fun _ => by ring
            have hsum : (∑ i, M0.pi i * (u i + v i) * (u i + v i)) +
                (∑ i, M0.pi i * (u i - v i) * (u i - v i)) =
                2 * (∑ i, M0.pi i * u i * u i) + 2 * (∑ i, M0.pi i * v i * v i) := by
              rw [← Finset.sum_add_distrib]
              simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
            linarith
          have hsmul_sq : ∀ u : ι → ℝ, normSqPi M0 (fun i => ε * A u i) = ε ^ 2 * normSqPi M0 (A u) := by
            intro u; unfold normSqPi innerPi
            have hpt : ∀ i, M0.pi i * (ε * A u i) * (ε * A u i) = ε ^ 2 * (M0.pi i * A u i * A u i) :=
              fun _ => by ring
            simp_rw [hpt, ← Finset.mul_sum]
          rw [hsub1, hsub2]
          have h1 := hadd_sq (A x1) (fun i => ε * A rx i)
          have h2 := hadd_sq (A y1) (fun i => ε * A ry i)
          rw [hsmul_sq rx] at h1
          rw [hsmul_sq ry] at h2
          have hb1 := mul_le_mul_of_nonneg_left (hA_bound rx) (show (0 : ℝ) ≤ 2 * ε ^ 2 by positivity)
          have hb2 := mul_le_mul_of_nonneg_left (hA_bound ry) (show (0 : ℝ) ≤ 2 * ε ^ 2 by positivity)
          linarith
        have hε_small : 2 * ε ^ 2 * M_A_sq ≤ 1 / 2 := by
          have h1 : |ε| < ε_op := lt_of_lt_of_le hε_lt (le_trans (min_le_left _ _) (min_le_left _ _))
          have h2 : |ε| * (Real.sqrt M_A_sq + 1) < 1 / 2 := by
            have := (lt_div_iff₀ (show (0 : ℝ) < 2 * (Real.sqrt M_A_sq + 1) by positivity)).mp h1
            linarith
          have h3 : |ε| * Real.sqrt M_A_sq ≤ 1 / 2 := by
            nlinarith [abs_nonneg ε, Real.sqrt_nonneg M_A_sq]
          have hsq : (|ε| * Real.sqrt M_A_sq) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (abs_nonneg ε) (Real.sqrt_nonneg M_A_sq)) h3 2
          rw [mul_pow, sq_abs, Real.sq_sqrt hMA_nonneg] at hsq
          linarith
        have hr_norm_le : normSqPi M0 rx + normSqPi M0 ry ≤
            4 * (normSqPi M0 (A x1) + normSqPi M0 (A y1)) := by
          have hmul := mul_le_mul_of_nonneg_right hε_small
            (add_nonneg (normSqPi_nonneg M0 rx) (normSqPi_nonneg M0 ry))
          linarith [hT0_ge, hT0_le, hmul]
        have hr_sum_le : normSqPi M0 (fun i => rx i + ry i) ≤ 2 * (normSqPi M0 rx + normSqPi M0 ry) := by
          have h0 := normSqPi_nonneg M0 (fun i => rx i - ry i)
          unfold normSqPi innerPi at h0 ⊢
          have hpt : ∀ i, M0.pi i * (rx i + ry i) * (rx i + ry i) + M0.pi i * (rx i - ry i) * (rx i - ry i) =
              2 * (M0.pi i * rx i * rx i) + 2 * (M0.pi i * ry i * ry i) := fun _ => by ring
          have hsum : (∑ i, M0.pi i * (rx i + ry i) * (rx i + ry i)) +
              (∑ i, M0.pi i * (rx i - ry i) * (rx i - ry i)) =
              2 * (∑ i, M0.pi i * rx i * rx i) + 2 * (∑ i, M0.pi i * ry i * ry i) := by
            rw [← Finset.sum_add_distrib]
            simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
          linarith
        have hcs_rem : |innerPi M0 (A f) (fun i => rx i + ry i)| ≤
            Real.sqrt (normSqPi M0 (A f)) * (2 * C_rem) := by
          have h1 := innerPi_sq_le M0 (A f) (fun i => rx i + ry i)
          have h2 : normSqPi M0 (fun i => rx i + ry i) ≤ (2 * C_rem) ^ 2 := by
            have hC2 : (2 * C_rem) ^ 2 = 16 * (normSqPi M0 (A x1) + normSqPi M0 (A y1)) := by
              dsimp only [C_rem]
              rw [show 2 * (2 * Real.sqrt (normSqPi M0 (A x1) + normSqPi M0 (A y1))) =
                4 * Real.sqrt (normSqPi M0 (A x1) + normSqPi M0 (A y1)) by ring, mul_pow,
                Real.sq_sqrt (by linarith [normSqPi_nonneg M0 (A x1), normSqPi_nonneg M0 (A y1)])]
              ring
            linarith [hr_sum_le, hr_norm_le, normSqPi_nonneg M0 (A x1), normSqPi_nonneg M0 (A y1)]
          have h3 : (innerPi M0 (A f) (fun i => rx i + ry i)) ^ 2 ≤
              (Real.sqrt (normSqPi M0 (A f)) * (2 * C_rem)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (normSqPi_nonneg M0 (A f))]
            exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (normSqPi_nonneg M0 (A f)))
          have hnn : 0 ≤ Real.sqrt (normSqPi M0 (A f)) * (2 * C_rem) := by
            dsimp only [C_rem]; positivity
          exact abs_le_of_sq_le_sq h3 hnn
        rw [hR_diff, hfrx_eq]
        have hsub_eq : c2 - ε / 2 * innerPi M0 (A f) (fun i => rx i + ry i) - c2 =
            -(ε / 2) * innerPi M0 (A f) (fun i => rx i + ry i) := by ring
        rw [hsub_eq, abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hmul := mul_le_mul_of_nonneg_left hcs_rem (div_nonneg (abs_nonneg ε) (by norm_num : (0 : ℝ) ≤ 2))
        have hmul_eq : |ε| / 2 * (Real.sqrt (normSqPi M0 (A f)) * (2 * C_rem)) =
            |ε| * (Real.sqrt (normSqPi M0 (A f)) * C_rem) := by ring
        linarith
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro δ_tol hδ_tol
      let K : ℝ := Real.sqrt (normSqPi M0 (A f)) * C_rem + 1
      have hK_pos : 0 < K := by dsimp only [K, C_rem]; positivity
      refine ⟨min ε0 (δ_tol / K), lt_min hε0_pos (div_pos hδ_tol hK_pos), ?_⟩
      intro ε hε_mem hε_dist
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hε_mem
      rw [Real.dist_eq, sub_zero] at hε_dist
      rw [Real.dist_eq]
      have hε_lt0 : |ε| < ε0 := lt_of_lt_of_le hε_dist (min_le_left _ _)
      have hε_ltδ : |ε| < δ_tol / K := lt_of_lt_of_le hε_dist (min_le_right _ _)
      have hb := hbound_ε ε hε_lt0 hε_mem
      have h1 : |ε| * (Real.sqrt (normSqPi M0 (A f)) * C_rem) ≤ |ε| * K :=
        mul_le_mul_of_nonneg_left (by dsimp only [K]; linarith) (abs_nonneg ε)
      have h2 : |ε| * K < δ_tol := (lt_div_iff₀ hK_pos).mp hε_ltδ
      linarith
    · -- Limit entropyProd (Mε ε) / ε² → σ2.
      have hedge_lim : ∀ i j : ι,
          Tendsto (fun ε : ℝ =>
              (current (Mε ε) i j * Real.log (flow (Mε ε) i j / flow (Mε ε) j i)) / ε ^ 2)
            (nhdsWithin 0 {(0 : ℝ)}ᶜ)
            (nhds (if 0 < flow M0 i j then 4 * (M0.pi i * aSkew i j) ^ 2 / flow M0 i j else 0)) := by
        intro i j
        by_cases hpos : 0 < flow M0 i j
        · simp only [hpos, ↓reduceIte]
          let a0 := flow M0 i j
          let c := M0.pi i * aSkew i j
          have ha0_ne : a0 ≠ 0 := ne_of_gt hpos
          have hd_log : HasDerivAt (fun ε : ℝ => Real.log ((a0 + ε * c) / (a0 - ε * c)))
              (2 * c / a0) 0 := by
            have hnum : HasDerivAt (fun ε : ℝ => a0 + ε * c) c 0 :=
              ((hasDerivAt_const 0 a0).add ((hasDerivAt_id 0).mul_const c)).congr_deriv (by ring)
            have hden : HasDerivAt (fun ε : ℝ => a0 - ε * c) (-c) 0 :=
              ((hasDerivAt_const 0 a0).sub ((hasDerivAt_id 0).mul_const c)).congr_deriv (by ring)
            have hdiv := hnum.div hden (by simp [ha0_ne])
            have hlog := hdiv.log (by simp [ha0_ne])
            exact hlog.congr_deriv (by simp only [Pi.div_apply]; field_simp [ha0_ne]; ring)
          have hslope : Tendsto (fun ε : ℝ => Real.log ((a0 + ε * c) / (a0 - ε * c)) / ε)
              (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (2 * c / a0)) := by
            have h := hasDerivAt_iff_tendsto_slope_zero.mp hd_log
            refine h.congr fun ε => ?_
            simp [smul_eq_mul, ha0_ne, div_eq_inv_mul]
          have hlim_model : Tendsto (fun ε : ℝ => 2 * c * (Real.log ((a0 + ε * c) / (a0 - ε * c)) / ε))
              (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (4 * c ^ 2 / a0)) := by
            have hval : 2 * c * (2 * c / a0) = 4 * c ^ 2 / a0 := by ring
            rw [← hval]
            exact hslope.const_mul (2 * c)
          refine hlim_model.congr' ?_
          filter_upwards [inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hε0_pos))
            self_mem_nhdsWithin] with ε ⟨hball, hne⟩
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
          rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hne
          obtain ⟨hpi_eq, hk_eq, _⟩ := hMε ε hball
          have hf1 : flow (Mε ε) i j = a0 + ε * c := by
            unfold flow; rw [hpi_eq, hk_eq i j]; dsimp only [a0, c, flow]; ring
          have hf2 : flow (Mε ε) j i = a0 - ε * c := by
            unfold flow; rw [hpi_eq, hk_eq j i]
            have hrev_ij := hrev i j
            have hsk := ha_skew j i
            dsimp only [a0, c, flow] at hrev_ij ⊢
            have hmul_sk : ε * (M0.pi j * aSkew j i) = -(ε * (M0.pi i * aSkew i j)) := by
              rw [hsk]; ring
            linarith [hrev_ij, hmul_sk, show M0.pi j * (M0.k j i + ε * aSkew j i) =
              M0.pi j * M0.k j i + ε * (M0.pi j * aSkew j i) by ring]
          have hcur : current (Mε ε) i j = 2 * ε * c := by
            unfold current; rw [hf1, hf2]; ring
          rw [hcur, hf1, hf2]
          field_simp [hne]
        · simp only [hpos, ↓reduceIte]
          have ha_zero : aSkew i j = 0 := by
            by_contra hne
            exact hpos (mul_pos (M0.hpi_pos i) (ha_supp i j hne))
          have ha_zero' : aSkew j i = 0 := by
            have h := ha_skew i j
            rw [ha_zero, mul_zero] at h
            have h2 : M0.pi j * aSkew j i = 0 := by linarith
            exact (mul_eq_zero.mp h2).resolve_left (ne_of_gt (M0.hpi_pos j))
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hε0_pos)] with ε hball
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
          obtain ⟨hpi_eq, hk_eq, _⟩ := hMε ε hball
          have hcur0 : current (Mε ε) i j = 0 := by
            unfold current flow; rw [hpi_eq, hk_eq i j, hk_eq j i, ha_zero, ha_zero']
            have hrev_ij := hrev i j; unfold flow at hrev_ij; linarith
          simp [hcur0]
      have hsum_lim := tendsto_finsetSum (Finset.univ : Finset ι) fun i _ =>
        tendsto_finsetSum (Finset.univ : Finset ι) fun j _ => hedge_lim i j
      have hscaled := hsum_lim.const_mul (1 / 2 : ℝ)
      have hrhs : (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
          (if 0 < flow M0 i j then 4 * (M0.pi i * aSkew i j) ^ 2 / flow M0 i j else 0) = σ2 := by
        dsimp only [σ2]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [hrhs] at hscaled
      refine hscaled.congr fun ε => ?_
      unfold entropyProd
      rw [mul_div_assoc, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun i _ => (Finset.sum_div _ _ _).symm

end EquilibriumAndLocalSlope

/-! ### Section 5: Reversible Mixtures, Frontier Concavity, Intercept Window, and Global Lower Line -/

section FrontierAndMixtures

/-- Reversible mixture of two chains `M1` on `Fin N1` (weight `θ`) and `M2` on `Fin N2`
(weight `1 - θ`) with inter-block reversible coupling strength `ε > 0`. -/
private noncomputable def mixChains {N1 N2 : ℕ}
    (M1 : FiniteMarkovChain (Fin N1)) (M2 : FiniteMarkovChain (Fin N2))
    (θ ε : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε) :
    FiniteMarkovChain (Fin (N1 + N2)) where
  pi := Fin.addCases (fun a => θ * M1.pi a) (fun b => (1 - θ) * M2.pi b)
  hpi_pos := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro a; simp only [Fin.addCases_left]; exact mul_pos hθ0 (M1.hpi_pos a)
    · intro b; simp only [Fin.addCases_right]; exact mul_pos (by linarith) (M2.hpi_pos b)
  hpi_sum := by
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum, M1.hpi_sum, M2.hpi_sum]
    ring
  k := fun i j =>
    Fin.addCases
      (fun a => Fin.addCases (fun a' => M1.k a a') (fun b' => ε * (1 - θ) * M2.pi b') j)
      (fun b => Fin.addCases (fun a' => ε * θ * M1.pi a') (fun b' => M2.k b b') j)
      i
  hk_nonneg := by
    intro i j
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · refine Fin.addCases (fun a' => ?_) (fun b' => ?_) j
      · simp only [Fin.addCases_left]; exact M1.hk_nonneg a a'
      · simp only [Fin.addCases_left, Fin.addCases_right]
        exact mul_nonneg (mul_nonneg (le_of_lt hε) (by linarith)) (le_of_lt (M2.hpi_pos b'))
    · refine Fin.addCases (fun a' => ?_) (fun b' => ?_) j
      · simp only [Fin.addCases_left, Fin.addCases_right]
        exact mul_nonneg (mul_nonneg (le_of_lt hε) (le_of_lt hθ0)) (le_of_lt (M1.hpi_pos a'))
      · simp only [Fin.addCases_right]; exact M2.hk_nonneg b b'
  hk_diag := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro a; simp [M1.hk_diag a]
    · intro b; simp [M2.hk_diag b]
  hk_rev_supp := by
    intro i j
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · refine Fin.addCases (fun a' => ?_) (fun b' => ?_) j
      · simp only [Fin.addCases_left]; exact M1.hk_rev_supp a a'
      · simp only [Fin.addCases_left, Fin.addCases_right]
        have h1 : 0 < ε * (1 - θ) * M2.pi b' := mul_pos (mul_pos hε (by linarith)) (M2.hpi_pos b')
        have h2 : 0 < ε * θ * M1.pi a := mul_pos (mul_pos hε hθ0) (M1.hpi_pos a)
        exact ⟨fun _ => h2, fun _ => h1⟩
    · refine Fin.addCases (fun a' => ?_) (fun b' => ?_) j
      · simp only [Fin.addCases_left, Fin.addCases_right]
        have h1 : 0 < ε * θ * M1.pi a' := mul_pos (mul_pos hε hθ0) (M1.hpi_pos a')
        have h2 : 0 < ε * (1 - θ) * M2.pi b := mul_pos (mul_pos hε (by linarith)) (M2.hpi_pos b)
        exact ⟨fun _ => h2, fun _ => h1⟩
      · simp only [Fin.addCases_right]; exact M2.hk_rev_supp b b'
  hstat := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro a
      rw [Fin.sum_univ_add, Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      have h1 : ∑ a' : Fin N1, θ * M1.pi a * M1.k a a' = ∑ a' : Fin N1, θ * M1.pi a' * M1.k a' a := by
        calc ∑ a' : Fin N1, θ * M1.pi a * M1.k a a'
            = θ * ∑ a' : Fin N1, M1.pi a * M1.k a a' := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
          _ = θ * ∑ a' : Fin N1, M1.pi a' * M1.k a' a := by rw [M1.hstat a]
          _ = ∑ a' : Fin N1, θ * M1.pi a' * M1.k a' a := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
      have h2 : ∑ b' : Fin N2, θ * M1.pi a * (ε * (1 - θ) * M2.pi b') =
          ∑ b' : Fin N2, (1 - θ) * M2.pi b' * (ε * θ * M1.pi a) :=
        Finset.sum_congr rfl fun b' _ => by ring
      linarith
    · intro b
      rw [Fin.sum_univ_add, Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      have h1 : ∑ a' : Fin N1, (1 - θ) * M2.pi b * (ε * θ * M1.pi a') =
          ∑ a' : Fin N1, θ * M1.pi a' * (ε * (1 - θ) * M2.pi b) :=
        Finset.sum_congr rfl fun a' _ => by ring
      have h2 : ∑ b' : Fin N2, (1 - θ) * M2.pi b * M2.k b b' =
          ∑ b' : Fin N2, (1 - θ) * M2.pi b' * M2.k b' b := by
        calc ∑ b' : Fin N2, (1 - θ) * M2.pi b * M2.k b b'
            = (1 - θ) * ∑ b' : Fin N2, M2.pi b * M2.k b b' := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b' _ => by ring
          _ = (1 - θ) * ∑ b' : Fin N2, M2.pi b' * M2.k b' b := by rw [M2.hstat b]
          _ = ∑ b' : Fin N2, (1 - θ) * M2.pi b' * M2.k b' b := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b' _ => by ring
      linarith

private lemma finiteMarkovChain_pos_card {N : ℕ} (M : FiniteMarkovChain (Fin N)) : 0 < N := by
  by_contra h
  have hN0 : N = 0 := by omega
  subst hN0
  have := M.hpi_sum
  simp at this

private lemma mixChains_irreducible {N1 N2 : ℕ}
    (M1 : FiniteMarkovChain (Fin N1)) (M2 : FiniteMarkovChain (Fin N2))
    (θ ε : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε) :
    IsIrreducible (mixChains M1 M2 θ ε hθ0 hθ1 hε) := by
  let M := mixChains M1 M2 θ ε hθ0 hθ1 hε
  have hN1 : 0 < N1 := finiteMarkovChain_pos_card M1
  have hN2 : 0 < N2 := finiteMarkovChain_pos_card M2
  let a0 : Fin N1 := ⟨0, hN1⟩
  let b0 : Fin N2 := ⟨0, hN2⟩
  have hL_to_R : ∀ a : Fin N1, ∀ b : Fin N2, 0 < M.k (Fin.castAdd N2 a) (Fin.natAdd N1 b) := fun a b => by
    simp only [M, mixChains, Fin.addCases_left, Fin.addCases_right]
    exact mul_pos (mul_pos hε (by linarith)) (M2.hpi_pos b)
  have hR_to_L : ∀ b : Fin N2, ∀ a : Fin N1, 0 < M.k (Fin.natAdd N1 b) (Fin.castAdd N2 a) := fun b a => by
    simp only [M, mixChains, Fin.addCases_left, Fin.addCases_right]
    exact mul_pos (mul_pos hε hθ0) (M1.hpi_pos a)
  intro i j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · refine Fin.addCases (fun a' => ?_) (fun b' => ?_) j
    · exact Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single (r := fun x y => 0 < M.k x y) (hL_to_R a b0))
        (Relation.ReflTransGen.single (r := fun x y => 0 < M.k x y) (hR_to_L b0 a'))
    · exact Relation.ReflTransGen.single (r := fun x y => 0 < M.k x y) (hL_to_R a b')
  · refine Fin.addCases (fun a' => ?_) (fun b' => ?_) j
    · exact Relation.ReflTransGen.single (r := fun x y => 0 < M.k x y) (hR_to_L b a')
    · exact Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single (r := fun x y => 0 < M.k x y) (hR_to_L b a0))
        (Relation.ReflTransGen.single (r := fun x y => 0 < M.k x y) (hL_to_R a0 b'))

private lemma mixChains_entropyProd {N1 N2 : ℕ}
    (M1 : FiniteMarkovChain (Fin N1)) (M2 : FiniteMarkovChain (Fin N2))
    (θ ε : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε) :
    entropyProd (mixChains M1 M2 θ ε hθ0 hθ1 hε) =
      θ * entropyProd M1 + (1 - θ) * entropyProd M2 := by
  let M := mixChains M1 M2 θ ε hθ0 hθ1 hε
  have hθne : θ ≠ 0 := ne_of_gt hθ0
  have h1θne : 1 - θ ≠ 0 := by linarith
  have hcur_LR : ∀ a : Fin N1, ∀ b : Fin N2, current M (Fin.castAdd N2 a) (Fin.natAdd N1 b) = 0 := by
    intro a b
    simp only [current, flow, M, mixChains, Fin.addCases_left, Fin.addCases_right]
    ring
  have hcur_RL : ∀ b : Fin N2, ∀ a : Fin N1, current M (Fin.natAdd N1 b) (Fin.castAdd N2 a) = 0 := by
    intro b a
    rw [current_antisymm, hcur_LR, neg_zero]
  unfold entropyProd
  rw [Fin.sum_univ_add]
  have hL : ∑ a : Fin N1, ∑ j : Fin (N1 + N2),
      current M (Fin.castAdd N2 a) j * Real.log (flow M (Fin.castAdd N2 a) j / flow M j (Fin.castAdd N2 a)) =
      θ * ∑ a : Fin N1, ∑ a' : Fin N1, current M1 a a' * Real.log (flow M1 a a' / flow M1 a' a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_add]
    have h0 : ∑ b : Fin N2, current M (Fin.castAdd N2 a) (Fin.natAdd N1 b) *
        Real.log (flow M (Fin.castAdd N2 a) (Fin.natAdd N1 b) /
          flow M (Fin.natAdd N1 b) (Fin.castAdd N2 a)) = 0 :=
      Finset.sum_eq_zero fun b _ => by rw [hcur_LR, zero_mul]
    rw [h0, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    have hf1 : flow M (Fin.castAdd N2 a) (Fin.castAdd N2 a') = θ * flow M1 a a' := by
      simp [flow, M, mixChains]; ring
    have hf2 : flow M (Fin.castAdd N2 a') (Fin.castAdd N2 a) = θ * flow M1 a' a := by
      simp [flow, M, mixChains]; ring
    simp only [current, hf1, hf2]
    rw [mul_div_mul_left _ _ hθne]; ring
  have hR : ∑ b : Fin N2, ∑ j : Fin (N1 + N2),
      current M (Fin.natAdd N1 b) j * Real.log (flow M (Fin.natAdd N1 b) j / flow M j (Fin.natAdd N1 b)) =
      (1 - θ) * ∑ b : Fin N2, ∑ b' : Fin N2, current M2 b b' * Real.log (flow M2 b b' / flow M2 b' b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fin.sum_univ_add]
    have h0 : ∑ a : Fin N1, current M (Fin.natAdd N1 b) (Fin.castAdd N2 a) *
        Real.log (flow M (Fin.natAdd N1 b) (Fin.castAdd N2 a) /
          flow M (Fin.castAdd N2 a) (Fin.natAdd N1 b)) = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [hcur_RL, zero_mul]
    rw [h0, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    have hf1 : flow M (Fin.natAdd N1 b) (Fin.natAdd N1 b') = (1 - θ) * flow M2 b b' := by
      simp [flow, M, mixChains]; ring
    have hf2 : flow M (Fin.natAdd N1 b') (Fin.natAdd N1 b) = (1 - θ) * flow M2 b' b := by
      simp [flow, M, mixChains]; ring
    simp only [current, hf1, hf2]
    rw [mul_div_mul_left _ _ h1θne]; ring
  rw [hL, hR]; ring

/-- Damped resolvent `(i + δ - L) z_δ = g` exists uniquely for every `δ > 0` and converges to the
undamped resolvent `z` as `δ → 0+`. -/
private lemma damped_resolvent_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : FiniteMarkovChain ι) (g : ι → ℝ) (z : ι → ℝ × ℝ)
    (hz : IsResolvent M 1 g z) :
    (∀ δ : ℝ, 0 < δ → ∃ zδ : ι → ℝ × ℝ,
      (∀ i, gen M (fun j => (zδ j).1) i - δ * (zδ i).1 = -(zδ i).2 - g i) ∧
      (∀ i, gen M (fun j => (zδ j).2) i - δ * (zδ i).2 = (zδ i).1)) ∧
    ∀ η > 0, ∃ δ0 > 0, ∀ δ : ℝ, 0 < δ → δ < δ0 →
      ∀ zδ : ι → ℝ × ℝ,
        (∀ i, gen M (fun j => (zδ j).1) i - δ * (zδ i).1 = -(zδ i).2 - g i) →
        (∀ i, gen M (fun j => (zδ j).2) i - δ * (zδ i).2 = (zδ i).1) →
        |innerPi M g (fun i => (zδ i).1) - innerPi M g (fun i => (z i).1)| ≤ η := by
  -- Existence for every δ > 0 via injectivity of T_δ = resolventOp M 1 + δ • id.
  have hexist : ∀ δ : ℝ, 0 < δ → ∃ zδ : ι → ℝ × ℝ,
      (∀ i, gen M (fun j => (zδ j).1) i - δ * (zδ i).1 = -(zδ i).2 - g i) ∧
      (∀ i, gen M (fun j => (zδ j).2) i - δ * (zδ i).2 = (zδ i).1) := by
    intro δ hδ
    let Tδ : (ι → ℝ × ℝ) →ₗ[ℝ] (ι → ℝ × ℝ) :=
      resolventOp M 1 + δ • LinearMap.id
    have hTδ_inj : Function.Injective Tδ := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      have h1 : ∀ i, -gen M (fun j => (u j).1) i - (u i).2 + δ * (u i).1 = 0 := fun i => by
        have hi := congrArg Prod.fst (congr_fun hu i)
        simpa [Tδ, resolventOp] using hi
      have h2 : ∀ i, -gen M (fun j => (u j).2) i + (u i).1 + δ * (u i).2 = 0 := fun i => by
        have hi := congrArg Prod.snd (congr_fun hu i)
        simpa [Tδ, resolventOp] using hi
      have hD : dirichletPair M u + δ * (normSqPi M (fun i => (u i).1) + normSqPi M (fun i => (u i).2)) = 0 := by
        unfold dirichletPair
        rw [dirichlet_eq_neg_inner, dirichlet_eq_neg_inner]
        unfold normSqPi innerPi
        have hsum : -(∑ i : ι, M.pi i * (u i).1 * gen M (fun j => (u j).1) i) +
            -(∑ i : ι, M.pi i * (u i).2 * gen M (fun j => (u j).2) i) +
            δ * ((∑ i : ι, M.pi i * (u i).1 * (u i).1) + (∑ i : ι, M.pi i * (u i).2 * (u i).2)) =
            ∑ i : ι, (M.pi i * (u i).1 * (-gen M (fun j => (u j).1) i - (u i).2 + δ * (u i).1) +
              M.pi i * (u i).2 * (-gen M (fun j => (u j).2) i + (u i).1 + δ * (u i).2)) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsum]
        refine Finset.sum_eq_zero fun i _ => by rw [h1 i, h2 i]; ring
      have hn1 : normSqPi M (fun i => (u i).1) = 0 := by
        nlinarith [dirichletPair_nonneg M u, normSqPi_nonneg M (fun i => (u i).1),
          normSqPi_nonneg M (fun i => (u i).2), hδ]
      have hn2 : normSqPi M (fun i => (u i).2) = 0 := by
        nlinarith [dirichletPair_nonneg M u, normSqPi_nonneg M (fun i => (u i).1),
          normSqPi_nonneg M (fun i => (u i).2), hδ]
      funext i
      ext
      · exact (normSqPi_eq_zero_iff M _).mp hn1 i
      · exact (normSqPi_eq_zero_iff M _).mp hn2 i
    have hsurj := LinearMap.injective_iff_surjective.mp hTδ_inj
    obtain ⟨zδ, hzδ⟩ := hsurj (fun i => (g i, 0))
    refine ⟨zδ, fun i => ?_, fun i => ?_⟩
    · have hi := congrArg Prod.fst (congr_fun hzδ i)
      simp only [Tδ, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, resolventOp,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst,
        smul_eq_mul] at hi
      linarith
    · have hi := congrArg Prod.snd (congr_fun hzδ i)
      simp only [Tδ, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, resolventOp,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, Prod.snd_add, Prod.smul_snd,
        smul_eq_mul] at hi
      linarith
  -- Quantitative continuity at δ = 0 via the linear inverse of resolventOp M 1.
  let T0 : (ι → ℝ × ℝ) →ₗ[ℝ] (ι → ℝ × ℝ) := resolventOp M 1
  have hT0_bij : Function.Bijective T0 :=
    ⟨resolventOp_injective M zero_lt_one,
      LinearMap.injective_iff_surjective.mp (resolventOp_injective M zero_lt_one)⟩
  let Rinv : (ι → ℝ × ℝ) →ₗ[ℝ] (ι → ℝ × ℝ) := (LinearEquiv.ofBijective T0 hT0_bij).symm.toLinearMap
  have hRinv_left : ∀ u, Rinv (T0 u) = u := fun u =>
    (LinearEquiv.ofBijective T0 hT0_bij).left_inv u
  -- Explicit L²(π)-norm bound on Rinv using the coordinate basis.
  let npair : (ι → ℝ × ℝ) → ℝ := fun u =>
    normSqPi M (fun i => (u i).1) + normSqPi M (fun i => (u i).2)
  let e1 : ι → (ι → ℝ × ℝ) := fun k i => if i = k then (1, 0) else (0, 0)
  let e2 : ι → (ι → ℝ × ℝ) := fun k i => if i = k then (0, 1) else (0, 0)
  have hexpand : ∀ v : ι → ℝ × ℝ, v = ∑ k : ι, ((v k).1 • e1 k + (v k).2 • e2 k) := by
    intro v; funext i
    rw [Finset.sum_apply]
    have hpt : ∀ k : ι, ((v k).1 • e1 k + (v k).2 • e2 k) i = if k = i then v i else 0 := by
      intro k
      by_cases h : k = i
      · subst h; simp [e1, e2]
      · have h' : i ≠ k := Ne.symm h
        simp [e1, e2, h, h']
    simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let C_inv : ℝ := ∑ k : ι, (1 / M.pi k) * (npair (Rinv (e1 k)) + npair (Rinv (e2 k)))
  have hCinv_nonneg : 0 ≤ C_inv := by
    refine Finset.sum_nonneg fun k _ => mul_nonneg (div_nonneg zero_le_one (le_of_lt (M.hpi_pos k))) ?_
    exact add_nonneg (add_nonneg (normSqPi_nonneg M _) (normSqPi_nonneg M _))
      (add_nonneg (normSqPi_nonneg M _) (normSqPi_nonneg M _))
  have hRinv_bound : ∀ v : ι → ℝ × ℝ, npair (Rinv v) ≤ 2 * C_inv * npair v := by
    intro v
    have hlin : Rinv v = ∑ k : ι, ((v k).1 • Rinv (e1 k) + (v k).2 • Rinv (e2 k)) := by
      conv_lhs => rw [hexpand v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [map_add, map_smul, map_smul]
    have hcomp : ∀ (sel : ℝ × ℝ → ℝ) (hsel_add : ∀ a b, sel (a + b) = sel a + sel b)
        (hsel_smul : ∀ c a, sel (c • a) = c * sel a) (hsel_zero : sel 0 = 0),
        normSqPi M (fun i => sel (Rinv v i)) ≤
        (∑ k : ι, (1 / M.pi k) *
          (normSqPi M (fun i => sel (Rinv (e1 k) i)) + normSqPi M (fun i => sel (Rinv (e2 k) i)))) *
        (2 * npair v) := by
      intro sel hsel_add hsel_smul hsel_zero
      have hsel_sum : ∀ (s : Finset ι) (F : ι → ℝ × ℝ), sel (∑ k ∈ s, F k) = ∑ k ∈ s, sel (F k) := by
        intro s F
        classical
        induction s using Finset.induction_on with
        | empty => simp [hsel_zero]
        | insert a s ha ih => rw [Finset.sum_insert ha, hsel_add, ih, Finset.sum_insert ha]
      have hpt : ∀ i : ι, (sel (Rinv v i)) ^ 2 ≤
          (2 * npair v) * ∑ k : ι, (1 / M.pi k) *
            ((sel (Rinv (e1 k) i)) ^ 2 + (sel (Rinv (e2 k) i)) ^ 2) := by
        intro i
        have hval : sel (Rinv v i) =
            ∑ k : ι, ((v k).1 * sel (Rinv (e1 k) i) + (v k).2 * sel (Rinv (e2 k) i)) := by
          rw [hlin, Finset.sum_apply, hsel_sum]
          refine Finset.sum_congr rfl fun k _ => by
            simp only [Pi.add_apply, Pi.smul_apply, hsel_add, hsel_smul]
        rw [hval, Finset.sum_add_distrib]
        have hsq_add : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by
          nlinarith [sq_nonneg (a - b)]
        have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
          (fun k => Real.sqrt (M.pi k) * (v k).1)
          (fun k => sel (Rinv (e1 k) i) / Real.sqrt (M.pi k))
        have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
          (fun k => Real.sqrt (M.pi k) * (v k).2)
          (fun k => sel (Rinv (e2 k) i) / Real.sqrt (M.pi k))
        have hL1 : ∑ k : ι, (Real.sqrt (M.pi k) * (v k).1) * (sel (Rinv (e1 k) i) / Real.sqrt (M.pi k)) =
            ∑ k : ι, (v k).1 * sel (Rinv (e1 k) i) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hsq : Real.sqrt (M.pi k) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (M.hpi_pos k))
          field_simp [hsq]
        have hL2 : ∑ k : ι, (Real.sqrt (M.pi k) * (v k).2) * (sel (Rinv (e2 k) i) / Real.sqrt (M.pi k)) =
            ∑ k : ι, (v k).2 * sel (Rinv (e2 k) i) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hsq : Real.sqrt (M.pi k) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (M.hpi_pos k))
          field_simp [hsq]
        have hA1 : ∑ k : ι, (Real.sqrt (M.pi k) * (v k).1) ^ 2 = normSqPi M (fun k => (v k).1) := by
          unfold normSqPi innerPi
          refine Finset.sum_congr rfl fun k _ => by
            rw [mul_pow, Real.sq_sqrt (le_of_lt (M.hpi_pos k))]; ring
        have hA2 : ∑ k : ι, (Real.sqrt (M.pi k) * (v k).2) ^ 2 = normSqPi M (fun k => (v k).2) := by
          unfold normSqPi innerPi
          refine Finset.sum_congr rfl fun k _ => by
            rw [mul_pow, Real.sq_sqrt (le_of_lt (M.hpi_pos k))]; ring
        have hB1 : ∑ k : ι, (sel (Rinv (e1 k) i) / Real.sqrt (M.pi k)) ^ 2 =
            ∑ k : ι, (1 / M.pi k) * (sel (Rinv (e1 k) i)) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => by
            rw [div_pow, Real.sq_sqrt (le_of_lt (M.hpi_pos k))]; ring
        have hB2 : ∑ k : ι, (sel (Rinv (e2 k) i) / Real.sqrt (M.pi k)) ^ 2 =
            ∑ k : ι, (1 / M.pi k) * (sel (Rinv (e2 k) i)) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => by
            rw [div_pow, Real.sq_sqrt (le_of_lt (M.hpi_pos k))]; ring
        rw [hL1, hA1, hB1] at hcs1
        rw [hL2, hA2, hB2] at hcs2
        have h1le : normSqPi M (fun k => (v k).1) ≤ npair v := by
          dsimp only [npair]; linarith [normSqPi_nonneg M (fun k => (v k).2)]
        have h2le : normSqPi M (fun k => (v k).2) ≤ npair v := by
          dsimp only [npair]; linarith [normSqPi_nonneg M (fun k => (v k).1)]
        have hnn1 : 0 ≤ ∑ k : ι, (1 / M.pi k) * (sel (Rinv (e1 k) i)) ^ 2 :=
          Finset.sum_nonneg fun k _ => mul_nonneg (div_nonneg zero_le_one (le_of_lt (M.hpi_pos k))) (sq_nonneg _)
        have hnn2 : 0 ≤ ∑ k : ι, (1 / M.pi k) * (sel (Rinv (e2 k) i)) ^ 2 :=
          Finset.sum_nonneg fun k _ => mul_nonneg (div_nonneg zero_le_one (le_of_lt (M.hpi_pos k))) (sq_nonneg _)
        have hcomb : (∑ k : ι, (v k).1 * sel (Rinv (e1 k) i) + ∑ k : ι, (v k).2 * sel (Rinv (e2 k) i)) ^ 2 ≤
            2 * npair v * (∑ k : ι, (1 / M.pi k) * (sel (Rinv (e1 k) i)) ^ 2 +
              ∑ k : ι, (1 / M.pi k) * (sel (Rinv (e2 k) i)) ^ 2) := by
          nlinarith [hsq_add (∑ k : ι, (v k).1 * sel (Rinv (e1 k) i))
            (∑ k : ι, (v k).2 * sel (Rinv (e2 k) i)), hcs1, hcs2, h1le, h2le, hnn1, hnn2]
        refine le_trans hcomb ?_
        rw [← Finset.sum_add_distrib]
        exact le_of_eq (congrArg _ (Finset.sum_congr rfl fun k _ => by ring))
      calc normSqPi M (fun i => sel (Rinv v i))
          = ∑ i : ι, M.pi i * (sel (Rinv v i)) ^ 2 := by
            unfold normSqPi innerPi; refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ i : ι, M.pi i * ((2 * npair v) * ∑ k : ι, (1 / M.pi k) *
              ((sel (Rinv (e1 k) i)) ^ 2 + (sel (Rinv (e2 k) i)) ^ 2)) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) (le_of_lt (M.hpi_pos i))
        _ = (∑ k : ι, (1 / M.pi k) *
              (normSqPi M (fun i => sel (Rinv (e1 k) i)) + normSqPi M (fun i => sel (Rinv (e2 k) i)))) *
            (2 * npair v) := by
            have h1 : ∀ i : ι, M.pi i * ((2 * npair v) * ∑ k : ι, (1 / M.pi k) *
                ((sel (Rinv (e1 k) i)) ^ 2 + (sel (Rinv (e2 k) i)) ^ 2)) =
                ∑ k : ι, (1 / M.pi k) * (M.pi i * (sel (Rinv (e1 k) i)) ^ 2 +
                  M.pi i * (sel (Rinv (e2 k) i)) ^ 2) * (2 * npair v) := by
              intro i; rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
            simp_rw [h1]
            rw [Finset.sum_comm, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
            congr 2; congr 1
            · unfold normSqPi innerPi; refine Finset.sum_congr rfl fun i _ => by ring
            · unfold normSqPi innerPi; refine Finset.sum_congr rfl fun i _ => by ring
    have hc1 := hcomp Prod.fst (fun _ _ => rfl) (fun _ _ => rfl) rfl
    have hc2 := hcomp Prod.snd (fun _ _ => rfl) (fun _ _ => rfl) rfl
    have hsum_c : (∑ k : ι, (1 / M.pi k) *
        (normSqPi M (fun i => (Rinv (e1 k) i).1) + normSqPi M (fun i => (Rinv (e2 k) i).1))) +
        (∑ k : ι, (1 / M.pi k) *
        (normSqPi M (fun i => (Rinv (e1 k) i).2) + normSqPi M (fun i => (Rinv (e2 k) i).2))) = C_inv := by
      rw [← Finset.sum_add_distrib]
      dsimp only [C_inv, npair]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hadd := add_le_add hc1 hc2
    rw [← add_mul, hsum_c] at hadd
    change npair (Rinv v) ≤ _ at hadd
    linarith
  refine ⟨hexist, ?_⟩
  intro η hη
  let K : ℝ := 2 * C_inv
  have hK_nn : 0 ≤ K := by dsimp only [K]; linarith
  let M_scale : ℝ := Real.sqrt (normSqPi M g) * Real.sqrt (4 * K * npair z) + 1
  have hMs_pos : 0 < M_scale := by positivity
  let δ0 : ℝ := min (1 / (4 * (Real.sqrt K + 1))) (η / M_scale)
  have hδ0_pos : 0 < δ0 := lt_min (by positivity) (div_pos hη hMs_pos)
  refine ⟨δ0, hδ0_pos, ?_⟩
  intro δ hδ_pos hδ_lt zδ hzδ1 hzδ2
  let e : ι → ℝ × ℝ := fun i => ((zδ i).1 - (z i).1, (zδ i).2 - (z i).2)
  have hT0_e : T0 e = (-δ) • zδ := by
    funext i
    have h1 : -gen M (fun j => (e j).1) i - (e i).2 = -δ * (zδ i).1 := by
      have hg1 := congr_fun (gen_sub M (fun j => (zδ j).1) (fun j => (z j).1)) i
      change -gen M (fun j => (zδ j).1 - (z j).1) i - ((zδ i).2 - (z i).2) = _
      rw [hg1]; linarith [hzδ1 i, hz.1 i]
    have h2 : -gen M (fun j => (e j).2) i + (e i).1 = -δ * (zδ i).2 := by
      have hg2 := congr_fun (gen_sub M (fun j => (zδ j).2) (fun j => (z j).2)) i
      change -gen M (fun j => (zδ j).2 - (z j).2) i + ((zδ i).1 - (z i).1) = _
      rw [hg2]; linarith [hzδ2 i, hz.2 i]
    ext
    · simpa [T0, resolventOp] using h1
    · simpa [T0, resolventOp] using h2
  have he_eq : e = (-δ) • Rinv zδ := by
    have h := congrArg Rinv hT0_e
    rw [hRinv_left, map_smul] at h
    exact h
  have he_norm : npair e ≤ δ ^ 2 * K * npair zδ := by
    have h1 : npair ((-δ) • Rinv zδ) = δ ^ 2 * npair (Rinv zδ) := by
      dsimp only [npair]; unfold normSqPi innerPi
      have hp1 : ∀ i, M.pi i * (-δ * (Rinv zδ i).1) * (-δ * (Rinv zδ i).1) =
          δ ^ 2 * (M.pi i * (Rinv zδ i).1 * (Rinv zδ i).1) := fun _ => by ring
      have hp2 : ∀ i, M.pi i * (-δ * (Rinv zδ i).2) * (-δ * (Rinv zδ i).2) =
          δ ^ 2 * (M.pi i * (Rinv zδ i).2 * (Rinv zδ i).2) := fun _ => by ring
      simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      simp_rw [hp1, hp2, ← Finset.mul_sum]; ring
    rw [he_eq, h1]
    have hb := mul_le_mul_of_nonneg_left (hRinv_bound zδ) (sq_nonneg δ)
    dsimp only [K]; linarith
  have hzδ_le : npair zδ ≤ 2 * npair e + 2 * npair z := by
    have hadd_sq : ∀ u v : ι → ℝ, normSqPi M (fun i => u i + v i) ≤
        2 * normSqPi M u + 2 * normSqPi M v := by
      intro u v
      have h0 := normSqPi_nonneg M (fun i => u i - v i)
      unfold normSqPi innerPi at h0 ⊢
      have hpt : ∀ i, M.pi i * (u i + v i) * (u i + v i) + M.pi i * (u i - v i) * (u i - v i) =
          2 * (M.pi i * u i * u i) + 2 * (M.pi i * v i * v i) := fun _ => by ring
      have hsum : (∑ i, M.pi i * (u i + v i) * (u i + v i)) +
          (∑ i, M.pi i * (u i - v i) * (u i - v i)) =
          2 * (∑ i, M.pi i * u i * u i) + 2 * (∑ i, M.pi i * v i * v i) := by
        rw [← Finset.sum_add_distrib]
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    have h1 : (fun i => (zδ i).1) = fun i => (e i).1 + (z i).1 := funext fun i => by dsimp only [e]; ring
    have h2 : (fun i => (zδ i).2) = fun i => (e i).2 + (z i).2 := funext fun i => by dsimp only [e]; ring
    dsimp only [npair]
    rw [h1, h2]
    linarith [hadd_sq (fun i => (e i).1) (fun i => (z i).1), hadd_sq (fun i => (e i).2) (fun i => (z i).2)]
  have hδ2K : 2 * δ ^ 2 * K ≤ 1 / 2 := by
    have h1 : δ < 1 / (4 * (Real.sqrt K + 1)) := lt_of_lt_of_le hδ_lt (min_le_left _ _)
    have h2 : δ * Real.sqrt K ≤ 1 / 4 := by
      have := (lt_div_iff₀ (show (0 : ℝ) < 4 * (Real.sqrt K + 1) by positivity)).mp h1
      nlinarith [hδ_pos, Real.sqrt_nonneg K]
    have hsq : (δ * Real.sqrt K) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (le_of_lt hδ_pos) (Real.sqrt_nonneg K)]
    rw [mul_pow, Real.sq_sqrt hK_nn] at hsq
    linarith
  have he_bound : npair e ≤ δ ^ 2 * (4 * K * npair z) := by
    have he_nn : 0 ≤ npair e := add_nonneg (normSqPi_nonneg M _) (normSqPi_nonneg M _)
    have h1 : npair e ≤ 2 * δ ^ 2 * K * npair e + 2 * δ ^ 2 * K * npair z := by
      have hmul := mul_le_mul_of_nonneg_left hzδ_le (mul_nonneg (sq_nonneg δ) hK_nn)
      linarith
    nlinarith
  have hdiff_eq : innerPi M g (fun i => (zδ i).1) - innerPi M g (fun i => (z i).1) =
      innerPi M g (fun i => (e i).1) := by
    rw [← innerPi_sub_right]
  rw [hdiff_eq]
  have hcs := innerPi_sq_le M g (fun i => (e i).1)
  have he1_le : normSqPi M (fun i => (e i).1) ≤ npair e := by
    dsimp only [npair]; linarith [normSqPi_nonneg M (fun i => (e i).2)]
  have hnp_nn : 0 ≤ 4 * K * npair z :=
    mul_nonneg (by linarith) (add_nonneg (normSqPi_nonneg M _) (normSqPi_nonneg M _))
  have hsq_le : (innerPi M g (fun i => (e i).1)) ^ 2 ≤
      (δ * (Real.sqrt (normSqPi M g) * Real.sqrt (4 * K * npair z))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (normSqPi_nonneg M g), Real.sq_sqrt hnp_nn]
    have h1 := le_trans hcs (mul_le_mul_of_nonneg_left (le_trans he1_le he_bound) (normSqPi_nonneg M g))
    linarith
  have hrhs_nn : 0 ≤ δ * (Real.sqrt (normSqPi M g) * Real.sqrt (4 * K * npair z)) := by positivity
  have habs_e : |innerPi M g (fun i => (e i).1)| ≤
      δ * (Real.sqrt (normSqPi M g) * Real.sqrt (4 * K * npair z)) := by
    nlinarith [sq_abs (innerPi M g (fun i => (e i).1)), hsq_le, hrhs_nn]
  have hδ_lt_η : δ < η / M_scale := lt_of_lt_of_le hδ_lt (min_le_right _ _)
  have h2 : δ * M_scale < η := (lt_div_iff₀ hMs_pos).mp hδ_lt_η
  have h3 : δ * (Real.sqrt (normSqPi M g) * Real.sqrt (4 * K * npair z)) ≤ δ * M_scale :=
    mul_le_mul_of_nonneg_left (by dsimp only [M_scale]; linarith) (le_of_lt hδ_pos)
  linarith

/-- Nonemptiness of `frontierSet s` for every `s ≥ 0`. -/
private lemma frontierSet_nonempty {s : ℝ} (hs : 0 ≤ s) : (frontierSet s).Nonempty := by
  by_cases hs0 : s = 0
  · subst hs0
    have hp := telegraphChain_props
    refine ⟨1 / 2, 2, telegraphChain, fun i => if i = 0 then 1 else -1, 1,
      fun i => if i = 0 then (1 / 2, -1 / 2) else (-1 / 2, 1 / 2),
      hp.1, zero_lt_one, hp.2.2.1, ?_, hp.2.2.2.2.1, hp.2.2.2.2.2.symm⟩
    rw [hp.2.2.2.1, zero_div]
  · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    let M := biasedRing 4 (by omega) 2 1 (by norm_num) (by norm_num)
    have hσ_eq : entropyProd M = Real.log 2 := by
      have h := biasedRing_entropyProd 4 (by omega) 2 1 (by norm_num) (by norm_num)
      change entropyProd M = (2 - 1) * Real.log (2 / 1) at h
      linarith [show (2 - 1 : ℝ) * Real.log (2 / 1) = Real.log 2 by norm_num]
    have hσ_pos : 0 < entropyProd M := by rw [hσ_eq]; exact Real.log_pos (by norm_num)
    let ω : ℝ := entropyProd M / s
    have hω_pos : 0 < ω := div_pos hσ_pos hs_pos
    let f : Fin 4 → ℝ := fun _ => 0
    obtain ⟨z, hz, _⟩ := resolvent_exists_unique M hω_pos (centered M f)
    refine ⟨spectralPeakOf M ω (centered M f) z, 4, M, f, ω, z,
      biasedRing_irreducible 4 (by omega) 2 1 (by norm_num) (by norm_num),
      hω_pos, fun _ => by simp [f], ?_, hz, rfl⟩
    dsimp only [ω]; field_simp [ne_of_gt hs_pos, ne_of_gt hσ_pos]

/-- Upper boundedness of `frontierSet s` via Theorem 1 (`R ≤ (4/π²) s + C0`). -/
private lemma frontierSet_bddAbove (s : ℝ) : BddAbove (frontierSet s) := by
  refine ⟨(4 / Real.pi ^ 2) * s + C0, ?_⟩
  rintro R ⟨N, M, f, ω, z, _, hω, hf, hs, hz, rfl⟩
  have h1 := (thm_1_universal_psd_bound_proof M f hf ω hω z hz).1
  rwa [hs] at h1

/-- Public statement #13 (`prop_4_3_frontier_concavity_and_intercept_window`, Prop 4.3 & Eq. (28)). -/
theorem prop_4_3_frontier_concavity_and_intercept_window_proof :
    (∀ s1 s2 θ : ℝ, 0 ≤ s1 → 0 ≤ s2 → 0 < θ → θ < 1 →
      θ * frontier s1 + (1 - θ) * frontier s2 ≤ frontier (θ * s1 + (1 - θ) * s2)) ∧
    (1 / 2 ≤ optimalIntercept ∧ optimalIntercept ≤ C0 ∧ C0 < 2.316922) := by
  constructor
  · -- Part 1: Global concavity of F(s) via vanishing reversible mixtures.
    intro s1 s2 θ hs1 hs2 hθ0 hθ1
    -- For any R1 ∈ frontierSet s1 and R2 ∈ frontierSet s2, show θ R1 + (1 - θ) R2 ≤ F(θ s1 + (1 - θ) s2).
    have hpair_le : ∀ R1 ∈ frontierSet s1, ∀ R2 ∈ frontierSet s2,
        θ * R1 + (1 - θ) * R2 ≤ frontier (θ * s1 + (1 - θ) * s2) := by
      rintro R1 ⟨N1, M1_raw, f1, ω1, z1_raw, hirr1, hω1, hf1, hs1_eq, hz1_raw, rfl⟩
      rintro R2 ⟨N2, M2_raw, f2, ω2, z2_raw, hirr2, hω2, hf2, hs2_eq, hz2_raw, rfl⟩
      -- Rescale both chains to ω = 1.
      let M1 := rescaleChain M1_raw ω1 hω1
      let z1 : Fin N1 → ℝ × ℝ := fun i => (ω1 * (z1_raw i).1, ω1 * (z1_raw i).2)
      let M2 := rescaleChain M2_raw ω2 hω2
      let z2 : Fin N2 → ℝ × ℝ := fun i => (ω2 * (z2_raw i).1, ω2 * (z2_raw i).2)
      have hz1 : IsResolvent M1 1 (centered M1 f1) z1 :=
        rescaleChain_resolvent M1_raw hω1 (centered M1_raw f1) z1_raw hz1_raw
      have hz2 : IsResolvent M2 1 (centered M2 f2) z2 :=
        rescaleChain_resolvent M2_raw hω2 (centered M2_raw f2) z2_raw hz2_raw
      have hR1_eq : spectralPeakOf M1_raw ω1 (centered M1_raw f1) z1_raw =
          innerPi M1 (centered M1 f1) (fun i => (z1 i).1) := by
        change spectralPeakOf M1_raw ω1 (centered M1_raw f1) z1_raw =
          innerPi M1_raw (centered M1_raw f1) (fun i => ω1 * (z1_raw i).1)
        unfold spectralPeakOf innerPi
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      have hR2_eq : spectralPeakOf M2_raw ω2 (centered M2_raw f2) z2_raw =
          innerPi M2 (centered M2 f2) (fun i => (z2 i).1) := by
        change spectralPeakOf M2_raw ω2 (centered M2_raw f2) z2_raw =
          innerPi M2_raw (centered M2_raw f2) (fun i => ω2 * (z2_raw i).1)
        unfold spectralPeakOf innerPi
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      have hσ1 : entropyProd M1 = s1 := by rw [rescaleChain_entropyProd, hs1_eq]
      have hσ2 : entropyProd M2 = s2 := by rw [rescaleChain_entropyProd, hs2_eq]
      have hd1 := damped_resolvent_tendsto M1 (centered M1 f1) z1 hz1
      have hd2 := damped_resolvent_tendsto M2 (centered M2 f2) z2 hz2
      -- Show θ R1 + (1 - θ) R2 ≤ F(θ s1 + (1 - θ) s2) + η for every η > 0.
      refine le_of_forall_pos_le_add fun η hη => ?_
      obtain ⟨δ1, hδ1_pos, hlim1⟩ := hd1.2 η hη
      obtain ⟨δ2, hδ2_pos, hlim2⟩ := hd2.2 η hη
      let ε : ℝ := min (δ1 / 2) (δ2 / 2)
      have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
      have hε1_lt : ε * (1 - θ) < δ1 := by
        have h1 : ε ≤ δ1 / 2 := min_le_left _ _
        nlinarith
      have hε2_lt : ε * θ < δ2 := by
        have h2 : ε ≤ δ2 / 2 := min_le_right _ _
        nlinarith
      obtain ⟨z1ε, hz1ε_1, hz1ε_2⟩ := hd1.1 (ε * (1 - θ)) (mul_pos hε_pos (by linarith))
      obtain ⟨z2ε, hz2ε_1, hz2ε_2⟩ := hd2.1 (ε * θ) (mul_pos hε_pos hθ0)
      -- Verify expPi M1 z1ε = 0 and expPi M2 z2ε = 0.
      have hexp_zero_damped : ∀ {N : ℕ} (M : FiniteMarkovChain (Fin N)) (g : Fin N → ℝ) (δ : ℝ)
          (zδ : Fin N → ℝ × ℝ), expPi M g = 0 → 0 < δ →
          (∀ i, gen M (fun j => (zδ j).1) i - δ * (zδ i).1 = -(zδ i).2 - g i) →
          (∀ i, gen M (fun j => (zδ j).2) i - δ * (zδ i).2 = (zδ i).1) →
          expPi M (fun i => (zδ i).1) = 0 ∧ expPi M (fun i => (zδ i).2) = 0 := by
        intro N M g δ zδ hg0 hδ h1 h2
        have he1 : -δ * expPi M (fun i => (zδ i).1) = -expPi M (fun i => (zδ i).2) := by
          have hsum : ∑ i : Fin N, M.pi i * (gen M (fun j => (zδ j).1) i - δ * (zδ i).1) =
              ∑ i : Fin N, M.pi i * (-(zδ i).2 - g i) :=
            Finset.sum_congr rfl fun i _ => congrArg (M.pi i * ·) (h1 i)
          have hL : ∑ i : Fin N, M.pi i * (gen M (fun j => (zδ j).1) i - δ * (zδ i).1) =
              -δ * expPi M (fun i => (zδ i).1) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, sum_pi_gen_eq_zero, zero_sub]
            have h1 : ∑ x : Fin N, M.pi x * (δ * (zδ x).1) = δ * expPi M (fun j => (zδ j).1) := by
              unfold expPi; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
            rw [h1]; ring
          have hR : ∑ i : Fin N, M.pi i * (-(zδ i).2 - g i) = -expPi M (fun i => (zδ i).2) - expPi M g := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]; rfl
          linarith [hsum, hL, hR, hg0]
        have he2 : -δ * expPi M (fun i => (zδ i).2) = expPi M (fun i => (zδ i).1) := by
          have hsum : ∑ i : Fin N, M.pi i * (gen M (fun j => (zδ j).2) i - δ * (zδ i).2) =
              ∑ i : Fin N, M.pi i * (zδ i).1 :=
            Finset.sum_congr rfl fun i _ => congrArg (M.pi i * ·) (h2 i)
          have hL : ∑ i : Fin N, M.pi i * (gen M (fun j => (zδ j).2) i - δ * (zδ i).2) =
              -δ * expPi M (fun i => (zδ i).2) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, sum_pi_gen_eq_zero, zero_sub]
            have h1 : ∑ x : Fin N, M.pi x * (δ * (zδ x).2) = δ * expPi M (fun j => (zδ j).2) := by
              unfold expPi; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
            rw [h1]; ring
          have hR : ∑ i : Fin N, M.pi i * (zδ i).1 = expPi M (fun i => (zδ i).1) := rfl
          linarith [hsum, hL, hR]
        have hsq : (δ ^ 2 + 1) * expPi M (fun i => (zδ i).2) = 0 := by nlinarith
        have h20 : expPi M (fun i => (zδ i).2) = 0 :=
          (mul_eq_zero.mp hsq).resolve_left (by positivity)
        have h10 : expPi M (fun i => (zδ i).1) = 0 := by rw [← he2, h20, mul_zero]
        exact ⟨h10, h20⟩
      have hexp_cent : ∀ {N : ℕ} (M : FiniteMarkovChain (Fin N)) (f : Fin N → ℝ),
          expPi M (centered M f) = 0 := by
        intro N M f
        have h1 : expPi M (centered M f) = expPi M f - (∑ i : Fin N, M.pi i) * expPi M f := by
          simp only [expPi, centered, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [h1, M.hpi_sum, one_mul, sub_self]
      obtain ⟨hz1ε_e1, hz1ε_e2⟩ := hexp_zero_damped M1 (centered M1 f1) (ε * (1 - θ)) z1ε
        (hexp_cent M1 f1) (mul_pos hε_pos (by linarith)) hz1ε_1 hz1ε_2
      obtain ⟨hz2ε_e1, hz2ε_e2⟩ := hexp_zero_damped M2 (centered M2 f2) (ε * θ) z2ε
        (hexp_cent M2 f2) (mul_pos hε_pos hθ0) hz2ε_1 hz2ε_2
      -- Construct the mixture M_mix and exact resolvent z_mix = z_blocks + z_blk_const.
      let M_mix := mixChains M1 M2 θ ε hθ0 hθ1 hε_pos
      let f_mix : Fin (N1 + N2) → ℝ := Fin.addCases f1 f2
      let μ1 := expPi M1 f1
      let μ2 := expPi M2 f2
      let Δμ : ℝ := μ1 - μ2
      let c_blk : Fin (N1 + N2) → ℝ := Fin.addCases (fun _ => (1 - θ) * Δμ) (fun _ => -θ * Δμ)
      let z_mix : Fin (N1 + N2) → ℝ × ℝ :=
        Fin.addCases
          (fun a => ((z1ε a).1 + (ε / (ε ^ 2 + 1)) * ((1 - θ) * Δμ),
                     (z1ε a).2 - (1 / (ε ^ 2 + 1)) * ((1 - θ) * Δμ)))
          (fun b => ((z2ε b).1 + (ε / (ε ^ 2 + 1)) * (-θ * Δμ),
                     (z2ε b).2 - (1 / (ε ^ 2 + 1)) * (-θ * Δμ)))
      have hexp_mix : expPi M_mix f_mix = θ * μ1 + (1 - θ) * μ2 := by
        unfold expPi M_mix mixChains f_mix
        dsimp only
        rw [Fin.sum_univ_add]
        simp only [Fin.addCases_left, Fin.addCases_right]
        have h1 : ∑ a : Fin N1, θ * M1.pi a * f1 a = θ * μ1 := by
          unfold μ1 expPi; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        have h2 : ∑ b : Fin N2, (1 - θ) * M2.pi b * f2 b = (1 - θ) * μ2 := by
          unfold μ2 expPi; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        rw [h1, h2]
      have hcent_mix : centered M_mix f_mix =
          Fin.addCases (fun a => centered M1 f1 a + (1 - θ) * Δμ)
            (fun b => centered M2 f2 b - θ * Δμ) := by
        funext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp only [centered, f_mix, Fin.addCases_left, hexp_mix, Δμ, μ1, μ2]; ring
        · simp only [centered, f_mix, Fin.addCases_right, hexp_mix, Δμ, μ1, μ2]; ring
      -- Helper: gen M_mix on zero-mean block pairs and on c_blk.
      have hgen_blocks : ∀ (u1 : Fin N1 → ℝ) (u2 : Fin N2 → ℝ),
          expPi M1 u1 = 0 → expPi M2 u2 = 0 →
          gen M_mix (Fin.addCases u1 u2) =
            Fin.addCases (fun a => gen M1 u1 a - ε * (1 - θ) * u1 a)
              (fun b => gen M2 u2 b - ε * θ * u2 b) := by
        intro u1 u2 hu1 hu2
        funext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · unfold gen M_mix mixChains
          dsimp only
          rw [Fin.sum_univ_add]
          simp only [Fin.addCases_left, Fin.addCases_right]
          have hcross : ∑ b : Fin N2, ε * (1 - θ) * M2.pi b * (u2 b - u1 a) = -(ε * (1 - θ) * u1 a) := by
            have hpt : ∀ b : Fin N2, ε * (1 - θ) * M2.pi b * (u2 b - u1 a) =
                ε * (1 - θ) * (M2.pi b * u2 b) - (ε * (1 - θ) * u1 a) * M2.pi b := fun _ => by ring
            simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, M2.hpi_sum]
            change ε * (1 - θ) * expPi M2 u2 - _ = _
            rw [hu2]; ring
          rw [hcross]; rfl
        · unfold gen M_mix mixChains
          dsimp only
          rw [Fin.sum_univ_add]
          simp only [Fin.addCases_left, Fin.addCases_right]
          have hcross : ∑ a : Fin N1, ε * θ * M1.pi a * (u1 a - u2 b) = -(ε * θ * u2 b) := by
            have hpt : ∀ a : Fin N1, ε * θ * M1.pi a * (u1 a - u2 b) =
                ε * θ * (M1.pi a * u1 a) - (ε * θ * u2 b) * M1.pi a := fun _ => by ring
            simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, M1.hpi_sum]
            change ε * θ * expPi M1 u1 - _ = _
            rw [hu1]; ring
          rw [hcross]; ring
      have hgen_cblk : gen M_mix c_blk = fun i => -ε * c_blk i := by
        funext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · unfold gen M_mix mixChains c_blk
          dsimp only
          rw [Fin.sum_univ_add]
          simp only [Fin.addCases_left, Fin.addCases_right, sub_self, mul_zero, Finset.sum_const_zero, zero_add]
          have hpt : ∀ b : Fin N2, ε * (1 - θ) * M2.pi b * (-θ * Δμ - (1 - θ) * Δμ) =
              (-ε * ((1 - θ) * Δμ)) * M2.pi b := fun _ => by ring
          simp_rw [hpt, ← Finset.mul_sum, M2.hpi_sum, mul_one]
        · unfold gen M_mix mixChains c_blk
          dsimp only
          rw [Fin.sum_univ_add]
          simp only [Fin.addCases_left, Fin.addCases_right, sub_self, mul_zero, Finset.sum_const_zero, add_zero]
          have hpt : ∀ a : Fin N1, ε * θ * M1.pi a * ((1 - θ) * Δμ - -θ * Δμ) =
              (-ε * (-θ * Δμ)) * M1.pi a := fun _ => by ring
          simp_rw [hpt, ← Finset.mul_sum, M1.hpi_sum, mul_one]
      have hz_mix_res : IsResolvent M_mix 1 (centered M_mix f_mix) z_mix := by
        have hz1_split : (fun i => (z_mix i).1) =
            fun i => Fin.addCases (fun a => (z1ε a).1) (fun b => (z2ε b).1) i + (ε / (ε ^ 2 + 1)) * c_blk i := by
          funext i
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · simp [z_mix, c_blk]
          · simp [z_mix, c_blk]
        have hz2_split : (fun i => (z_mix i).2) =
            fun i => Fin.addCases (fun a => (z1ε a).2) (fun b => (z2ε b).2) i + (-(1 / (ε ^ 2 + 1))) * c_blk i := by
          funext i
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · simp [z_mix, c_blk]; ring
          · simp [z_mix, c_blk]
        have hden_ne : ε ^ 2 + 1 ≠ 0 := by positivity
        constructor
        · intro i
          rw [hz1_split, congr_fun (gen_add M_mix _ _) i,
            congr_fun (hgen_blocks _ _ hz1ε_e1 hz2ε_e1) i,
            congr_fun (gen_smul M_mix _ c_blk) i, congr_fun hgen_cblk i, hcent_mix]
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · simp only [Fin.addCases_left, z_mix, c_blk]
            have h := hz1ε_1 a
            have h1 : ε / (ε ^ 2 + 1) * (-ε * ((1 - θ) * Δμ)) =
                1 / (ε ^ 2 + 1) * ((1 - θ) * Δμ) - (1 - θ) * Δμ := by field_simp [hden_ne]; ring
            linarith
          · simp only [Fin.addCases_right, z_mix, c_blk]
            have h := hz2ε_1 b
            have h1 : ε / (ε ^ 2 + 1) * (-ε * (-θ * Δμ)) =
                1 / (ε ^ 2 + 1) * (-θ * Δμ) - (-θ * Δμ) := by field_simp [hden_ne]; ring
            linarith
        · intro i
          rw [hz2_split, congr_fun (gen_add M_mix _ _) i,
            congr_fun (hgen_blocks _ _ hz1ε_e2 hz2ε_e2) i,
            congr_fun (gen_smul M_mix _ c_blk) i, congr_fun hgen_cblk i]
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · simp only [Fin.addCases_left, z_mix, c_blk]
            have h := hz1ε_2 a
            linarith [show -(1 / (ε ^ 2 + 1)) * (-ε * ((1 - θ) * Δμ)) =
              ε / (ε ^ 2 + 1) * ((1 - θ) * Δμ) by ring]
          · simp only [Fin.addCases_right, z_mix, c_blk]
            have h := hz2ε_2 b
            linarith [show -(1 / (ε ^ 2 + 1)) * (-ε * (-θ * Δμ)) =
              ε / (ε ^ 2 + 1) * (-θ * Δμ) by ring]
      -- Compute spectralPeakOf M_mix 1 (centered M_mix f_mix) z_mix.
      have hpeak_mix : θ * innerPi M1 (centered M1 f1) (fun a => (z1ε a).1) +
          (1 - θ) * innerPi M2 (centered M2 f2) (fun b => (z2ε b).1) ≤
          spectralPeakOf M_mix 1 (centered M_mix f_mix) z_mix := by
        unfold spectralPeakOf
        rw [one_mul, hcent_mix, Fin.sum_univ_add]
        simp only [M_mix, mixChains, z_mix, Fin.addCases_left, Fin.addCases_right]
        have hL_part : ∑ a : Fin N1, θ * M1.pi a *
            ((z1ε a).1 + ε / (ε ^ 2 + 1) * ((1 - θ) * Δμ)) * (centered M1 f1 a + (1 - θ) * Δμ) =
            θ * innerPi M1 (centered M1 f1) (fun a => (z1ε a).1) +
            θ * (ε / (ε ^ 2 + 1)) * ((1 - θ) * Δμ) ^ 2 := by
          have hpt : ∀ a : Fin N1, θ * M1.pi a *
              ((z1ε a).1 + ε / (ε ^ 2 + 1) * ((1 - θ) * Δμ)) * (centered M1 f1 a + (1 - θ) * Δμ) =
              θ * (M1.pi a * centered M1 f1 a * (z1ε a).1) +
              (θ * ((1 - θ) * Δμ)) * (M1.pi a * (z1ε a).1) +
              (θ * (ε / (ε ^ 2 + 1)) * ((1 - θ) * Δμ)) * (M1.pi a * centered M1 f1 a) +
              (θ * (ε / (ε ^ 2 + 1)) * ((1 - θ) * Δμ) ^ 2) * M1.pi a := fun _ => by ring
          simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, M1.hpi_sum]
          change θ * innerPi M1 (centered M1 f1) (fun a => (z1ε a).1) +
            _ * expPi M1 (fun a => (z1ε a).1) +
            _ * expPi M1 (centered M1 f1) + _ = _
          rw [hz1ε_e1, hexp_cent M1 f1]; ring
        have hR_part : ∑ b : Fin N2, (1 - θ) * M2.pi b *
            ((z2ε b).1 + ε / (ε ^ 2 + 1) * (-θ * Δμ)) * (centered M2 f2 b - θ * Δμ) =
            (1 - θ) * innerPi M2 (centered M2 f2) (fun b => (z2ε b).1) +
            (1 - θ) * (ε / (ε ^ 2 + 1)) * (-θ * Δμ) ^ 2 := by
          have hpt : ∀ b : Fin N2, (1 - θ) * M2.pi b *
              ((z2ε b).1 + ε / (ε ^ 2 + 1) * (-θ * Δμ)) * (centered M2 f2 b - θ * Δμ) =
              (1 - θ) * (M2.pi b * centered M2 f2 b * (z2ε b).1) +
              ((1 - θ) * (-θ * Δμ)) * (M2.pi b * (z2ε b).1) +
              ((1 - θ) * (ε / (ε ^ 2 + 1)) * (-θ * Δμ)) * (M2.pi b * centered M2 f2 b) +
              ((1 - θ) * (ε / (ε ^ 2 + 1)) * (-θ * Δμ) ^ 2) * M2.pi b := fun _ => by ring
          simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, M2.hpi_sum]
          change (1 - θ) * innerPi M2 (centered M2 f2) (fun b => (z2ε b).1) +
            _ * expPi M2 (fun b => (z2ε b).1) +
            _ * expPi M2 (centered M2 f2) + _ = _
          rw [hz2ε_e1, hexp_cent M2 f2]; ring
        rw [hL_part, hR_part]
        have hnn1 : 0 ≤ θ * (ε / (ε ^ 2 + 1)) * ((1 - θ) * Δμ) ^ 2 := by positivity
        have hnn2 : 0 ≤ (1 - θ) * (ε / (ε ^ 2 + 1)) * (-θ * Δμ) ^ 2 := by
          have h1mθ : 0 < 1 - θ := by linarith
          positivity
        linarith
      have hmem : spectralPeakOf M_mix 1 (centered M_mix f_mix) z_mix ∈
          frontierSet (θ * s1 + (1 - θ) * s2) := by
        refine ⟨N1 + N2, M_mix, f_mix, 1, z_mix,
          mixChains_irreducible M1 M2 θ ε hθ0 hθ1 hε_pos, zero_lt_one, ?_, ?_, hz_mix_res, rfl⟩
        · intro i
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · simp only [f_mix, Fin.addCases_left]; exact hf1 a
          · simp only [f_mix, Fin.addCases_right]; exact hf2 b
        · rw [div_one, mixChains_entropyProd, hσ1, hσ2]
      have hle_F : spectralPeakOf M_mix 1 (centered M_mix f_mix) z_mix ≤
          frontier (θ * s1 + (1 - θ) * s2) :=
        le_csSup (frontierSet_bddAbove _) hmem
      have hb1 := abs_le.mp (hlim1 (ε * (1 - θ)) (mul_pos hε_pos (by linarith)) hε1_lt z1ε hz1ε_1 hz1ε_2)
      have hb2 := abs_le.mp (hlim2 (ε * θ) (mul_pos hε_pos hθ0) hε2_lt z2ε hz2ε_1 hz2ε_2)
      rw [hR1_eq, hR2_eq]
      nlinarith [hb1.1, hb2.1, hpeak_mix, hle_F]
    -- Lift from elements R1 ∈ frontierSet s1, R2 ∈ frontierSet s2 to sSup via csSup_le.
    have hstep1 : ∀ R2 ∈ frontierSet s2,
        θ * frontier s1 + (1 - θ) * R2 ≤ frontier (θ * s1 + (1 - θ) * s2) := by
      intro R2 hR2
      have hle : frontier s1 ≤ (frontier (θ * s1 + (1 - θ) * s2) - (1 - θ) * R2) / θ := by
        refine csSup_le (frontierSet_nonempty hs1) fun R1 hR1 => ?_
        rw [le_div_iff₀ hθ0]
        linarith [hpair_le R1 hR1 R2 hR2]
      have := (le_div_iff₀ hθ0).mp hle
      linarith
    have hstep2 : frontier s2 ≤ (frontier (θ * s1 + (1 - θ) * s2) - θ * frontier s1) / (1 - θ) := by
      refine csSup_le (frontierSet_nonempty hs2) fun R2 hR2 => ?_
      rw [le_div_iff₀ (by linarith)]
      linarith [hstep1 R2 hR2]
    have := (le_div_iff₀ (by linarith)).mp hstep2
    linarith
  · -- Part 2: Analytic intercept window 1/2 ≤ optimalIntercept ≤ C0 < 2.316922.
    have htele := telegraphChain_props
    have hmem_half : (1 / 2 : ℝ) ∈ interceptSet := by
      refine ⟨2, telegraphChain, fun i => if i = 0 then 1 else -1, 1,
        fun i => if i = 0 then (1 / 2, -1 / 2) else (-1 / 2, 1 / 2),
        htele.1, zero_lt_one, htele.2.2.1, htele.2.2.2.2.1, ?_⟩
      rw [htele.2.2.2.2.2, htele.2.2.2.1]; ring
    have hbdd_C0 : BddAbove interceptSet := by
      refine ⟨C0, ?_⟩
      rintro c ⟨N, M, f, ω, z, _, hω, hf, hz, rfl⟩
      linarith [(thm_1_universal_psd_bound_proof M f hf ω hω z hz).1]
    have hlow : (1 / 2 : ℝ) ≤ optimalIntercept := le_csSup hbdd_C0 hmem_half
    have hhigh : optimalIntercept ≤ C0 := csSup_le ⟨1 / 2, hmem_half⟩ fun c hc => by
      rcases hc with ⟨N, M, f, ω, z, _, hω, hf, hz, rfl⟩
      linarith [(thm_1_universal_psd_bound_proof M f hf ω hω z hz).1]
    have hC0_lt : C0 < 2.316922 := constant_C0_properties_proof.2.2.2.2
    exact ⟨hlow, hhigh, hC0_lt⟩

/-- Public statement #12 (`prop_4_2_global_lower_line`, Proposition 4.2). -/
theorem prop_4_2_global_lower_line_proof :
    ∀ s : ℝ, 0 < s → 1 / 2 + (4 / Real.pi ^ 2) * s ≤ frontier s := by
  intro s hs
  have hconc := prop_4_3_frontier_concavity_and_intercept_window_proof.1
  -- Lower bound F(0) ≥ 1/2 from the 2-state symmetric telegraph.
  have hF0 : (1 / 2 : ℝ) ≤ frontier 0 := by
    have htele := telegraphChain_props
    have hmem : (1 / 2 : ℝ) ∈ frontierSet 0 := by
      refine ⟨2, telegraphChain, fun i => if i = 0 then 1 else -1, 1,
        fun i => if i = 0 then (1 / 2, -1 / 2) else (-1 / 2, 1 / 2),
        htele.1, zero_lt_one, htele.2.2.1, ?_, htele.2.2.2.2.1, htele.2.2.2.2.2.symm⟩
      rw [htele.2.2.2.1, zero_div]
    exact le_csSup (frontierSet_bddAbove 0) hmem
  -- For every η > 0, combine F(0) ≥ 1/2 with a high-coherence sign ring at large σ_ring via concavity.
  refine le_of_forall_pos_le_add fun η hη => ?_
  let ε_ring : ℝ := η * Real.pi ^ 4 / (64 * s)
  have hε_pos : 0 < ε_ring := by positivity
  have hC0_pos : 0 < C0 := by linarith [constant_C0_properties_proof.2.2.2.1]
  let M_peak : ℝ := max (4 * s) (2 * s / η + 1) + 4 * C0
  obtain ⟨N, M, f, z, hirr, hf, _, hz, hMpeak, hratio⟩ :=
    thm_1_sharpness_and_cor_4_1_fixed_variance_proof 1 1 ε_ring M_peak
      zero_lt_one zero_lt_one (le_refl 1) hε_pos
  have hpsd_pos : 0 < psdOf M (centered M f) z := by
    have : 0 < M_peak := by
      dsimp only [M_peak]
      have : 0 < 4 * s := by positivity
      linarith [le_max_left (4 * s) (2 * s / η + 1)]
    linarith
  have hR_eq : spectralPeakOf M 1 (centered M f) z = psdOf M (centered M f) z / 2 := by
    unfold spectralPeakOf psdOf; ring
  have hσ_gt_s : s < entropyProd M := by
    have h1 := (thm_1_universal_psd_bound_proof M f hf 1 zero_lt_one z hz).2
    have h2 : (Real.pi ^ 2 / 8) * (1 : ℝ) ^ 2 * (psdOf M (centered M f) z - 2 * C0 / 1) ≤ entropyProd M := h1
    have hpi2 : 1 < Real.pi ^ 2 / 8 := by
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith
    have hsub : 2 * s < psdOf M (centered M f) z - 2 * C0 / 1 := by
      have : 4 * s + 4 * C0 ≤ M_peak := by
        dsimp only [M_peak]; linarith [le_max_left (4 * s) (2 * s / η + 1)]
      linarith
    nlinarith
  have hσ_ge_big : s / η < entropyProd M := by
    have h1 := (thm_1_universal_psd_bound_proof M f hf 1 zero_lt_one z hz).2
    have hpi2 : 1 < Real.pi ^ 2 / 8 := by
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith
    have hsub : s / η < psdOf M (centered M f) z - 2 * C0 / 1 := by
      have hle : 2 * s / η + 1 + 4 * C0 ≤ M_peak := by
        dsimp only [M_peak]; linarith [le_max_right (4 * s) (2 * s / η + 1)]
      have h2sn : 2 * s / η = 2 * (s / η) := by ring
      have hsn : 0 < s / η := div_pos hs hη
      linarith
    nlinarith
  have hσ_pos : 0 < entropyProd M := lt_trans hs hσ_gt_s
  set σr := entropyProd M
  set Rr := spectralPeakOf M 1 (centered M f) z
  have hRr_mem : Rr ∈ frontierSet σr := by
    refine ⟨N, M, f, 1, z, hirr, zero_lt_one, hf, by rw [div_one], hz, rfl⟩
  have hRr_le_F : Rr ≤ frontier σr := le_csSup (frontierSet_bddAbove σr) hRr_mem
  let θ : ℝ := s / σr
  have hθ0 : 0 < θ := div_pos hs hσ_pos
  have hθ1 : θ < 1 := (div_lt_one hσ_pos).mpr hσ_gt_s
  have hconv_s : θ * σr + (1 - θ) * 0 = s := by
    dsimp only [θ]; field_simp [ne_of_gt hσ_pos]; ring
  have hconc_app := hconc σr 0 θ (le_of_lt hσ_pos) (le_refl 0) hθ0 hθ1
  rw [hconv_s] at hconc_app
  -- Lower bound θ * Rr from σr / psd ≤ π²/8 + ε_ring.
  have hσ_le : σr ≤ (Real.pi ^ 2 / 8 + ε_ring) * (2 * Rr) := by
    have h1 := (div_le_iff₀ (show 0 < (1 : ℝ) ^ 2 * psdOf M (centered M f) z by positivity)).mp hratio
    have h2 : (1 : ℝ) ^ 2 * psdOf M (centered M f) z = 2 * Rr := by linarith [hR_eq]
    rw [h2] at h1
    exact h1
  have hθRr_ge : (4 / Real.pi ^ 2) * s - η / 2 ≤ θ * Rr := by
    have hRr_ge : σr / (Real.pi ^ 2 / 4 + 2 * ε_ring) ≤ Rr := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hθRr : s / (Real.pi ^ 2 / 4 + 2 * ε_ring) ≤ θ * Rr := by
      have h1 := mul_le_mul_of_nonneg_left hRr_ge (le_of_lt hθ0)
      have h2 : θ * (σr / (Real.pi ^ 2 / 4 + 2 * ε_ring)) = s / (Real.pi ^ 2 / 4 + 2 * ε_ring) := by
        dsimp only [θ]; field_simp [ne_of_gt hσ_pos, show Real.pi ^ 2 / 4 + 2 * ε_ring ≠ 0 by positivity]
      linarith
    have hdiff_le : (4 / Real.pi ^ 2) * s - s / (Real.pi ^ 2 / 4 + 2 * ε_ring) ≤ η / 2 := by
      have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      have hden_pos : 0 < Real.pi ^ 2 / 4 + 2 * ε_ring := by positivity
      have hid : (4 / Real.pi ^ 2) * s - s / (Real.pi ^ 2 / 4 + 2 * ε_ring) =
          (8 * s * ε_ring) / (Real.pi ^ 2 * (Real.pi ^ 2 / 4 + 2 * ε_ring)) := by
        field_simp [hpi_ne, ne_of_gt hden_pos]; ring
      rw [hid, div_le_iff₀ (by positivity)]
      have hnum : 8 * s * ε_ring = η * Real.pi ^ 4 / 8 := by
        dsimp only [ε_ring]; field_simp [ne_of_gt hs]; ring
      rw [hnum]
      have hpos_term : 0 ≤ η * Real.pi ^ 2 * ε_ring := by positivity
      linarith [show η / 2 * (Real.pi ^ 2 * (Real.pi ^ 2 / 4 + 2 * ε_ring)) =
        η * Real.pi ^ 4 / 8 + η * Real.pi ^ 2 * ε_ring by ring]
    linarith
  have hθhalf : θ / 2 ≤ η / 2 := by
    have : θ < η := by
      dsimp only [θ]; rw [div_lt_iff₀ hσ_pos]
      have := (div_lt_iff₀ hη).mp hσ_ge_big
      linarith
    linarith
  have hcomb : θ * Rr + (1 - θ) * (1 / 2 : ℝ) ≤ frontier s := by
    have h1 := mul_le_mul_of_nonneg_left hRr_le_F (le_of_lt hθ0)
    have h2 := mul_le_mul_of_nonneg_left hF0 (show (0 : ℝ) ≤ 1 - θ by linarith)
    linarith
  linarith

end FrontierAndMixtures

end ClockBounds
