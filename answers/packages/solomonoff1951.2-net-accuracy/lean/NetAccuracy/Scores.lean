module

public import NetAccuracy.Occupancy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The accumulated squared errors over a range of explored prefix lengths.
A stop in the interior forces a whole interval of large errors. -/

public section

namespace NetAccuracy

open Finset
open scoped BigOperators

variable {n m K R : ℕ} {δ a : ℝ}

/-- Squared deviations of the prefix budget and its occupancy. -/
@[expose] noncomputable def errors (a : ℝ) (d : Fin (n+1) → ℕ) (x : ℕ → ℕ) (j : ℕ) :=
  ((budget d j : ℝ) - j * a)^2 + ((x (budget d j) : ℝ) - occupancy n (budget d j))^2

/-- A weighted sum that detects a sustained deficit. -/
@[expose] noncomputable def score (K R : ℕ) (δ a : ℝ) (d : Fin (n+1) → ℕ)
    (x : ℕ → ℕ) :=
  ∑ j ∈ Icc K R, (2 / (δ^3 * (j : ℝ)^3)) * errors a d x j

private lemma errors_nonneg (d : Fin (n+1) → ℕ) (x : ℕ → ℕ) (j : ℕ) :
    0 ≤ errors a d x j :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma score_nonneg (K R : ℕ) (hδ : 0 < δ) (d : Fin (n+1) → ℕ) (x : ℕ → ℕ) :
    0 ≤ score K R δ a d x := by
  apply sum_nonneg
  intro j _
  exact mul_nonneg (by positivity) (errors_nonneg _ _ _)

private lemma large_error (d : Fin (n+1) → ℕ) (x : ℕ → ℕ) {j : ℕ}
    (h : Margin n K R a δ) (hj : j ∈ Icc K R) (hδ : 0 < δ)
    (hx : (x (budget d j) : ℝ) ≤ (1+δ)*j) :
    (δ * j)^2 ≤ errors a d x j := by
  have hm : 0 ≤ δ * j := by positivity
  unfold errors
  rcases le_total (a*j - δ*j) (budget d j : ℝ) with hb | hb
  · have he := h _ hj _ hb
    have hh : δ * j ≤ occupancy n (budget d j) - (x (budget d j) : ℝ) := by linarith
    apply le_trans _ (le_add_of_nonneg_left (sq_nonneg _))
    rw [← neg_sub, neg_sq]
    exact pow_le_pow_left₀ hm hh 2
  · have hh : δ * j ≤ j * a - (budget d j : ℝ) := by linarith
    apply le_trans _ (le_add_of_nonneg_right (sq_nonneg _))
    rw [← neg_sub, neg_sq]
    exact pow_le_pow_left₀ hm hh 2

/-- A stop at L forces a score of at least one through a block of approximately
δ L/2 consecutive prefix lengths. -/
lemma score_one (d : Fin (n+1) → ℕ) (x : ℕ → ℕ) {L : ℕ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hK : 2 ≤ K) (hL : 2*K ≤ L) (hr : L ≤ R)
    (h : Margin n K R a δ) (hx : ∀ j ≤ L, x (budget d j) ≤ L) :
    1 ≤ score K R δ a d x := by
  let p := ⌊δ * L / 2⌋₊
  have hp : (p : ℝ) ≤ δ * L / 2 := Nat.floor_le (by positivity)
  have hq : δ * L / 2 < (p : ℝ) + 1 := Nat.lt_floor_add_one _
  have hL' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hp' : 2*p ≤ L := by
    have he : (2 : ℝ)*p ≤ L := by nlinarith
    exact_mod_cast he
  have hs : Icc (L-p) L ⊆ Icc K R := by
    intro j hj
    rw [mem_Icc] at *
    omega
  apply le_trans (b := ∑ _j ∈ Icc (L-p) L, 2/(δ*L))
  · rw [sum_const, nsmul_eq_mul, Nat.card_Icc, show L+1-(L-p) = p+1 by omega,
      Nat.cast_add, Nat.cast_one, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ =>
    mul_nonneg (by positivity) (errors_nonneg _ _ _)))
  apply sum_le_sum
  intro j hj
  have hj' := mem_Icc.mp hj
  have hjp : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hl : (L : ℝ) ≤ (j : ℝ) + p := by
    exact_mod_cast (show L ≤ j + p by omega)
  have hl' : (L : ℝ) ≤ 2*(j : ℝ) := by
    exact_mod_cast (show L ≤ 2*j by omega)
  have hb : (x (budget d j) : ℝ) ≤ (1+δ)*j := by
    apply (Nat.cast_le.mpr (hx j hj'.2)).trans
    nlinarith
  have he := large_error d x h (hs hj) hδ hb
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ 2 / (δ^3 * (j : ℝ)^3)))
  rw [show 2 / (δ^3 * (j : ℝ)^3) * (δ * j)^2 = 2/(δ*j) by field_simp]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj'.2) hδ.le)

private lemma tail (hK : 2 ≤ K) (hR : K ≤ R) :
    (∑ j ∈ Icc K R, 1 / (j : ℝ)^2) ≤ 1 / ((K : ℝ)-1) := by
  let f := fun j : ℕ => -(1/((j : ℝ)-1))
  have he (j : ℕ) (hj : j ∈ Icc K R) : 1 / (j : ℝ)^2 ≤ f (j+1) - f j := by
    have hp : (1 : ℝ) < j := by
      exact_mod_cast (show 1 < j from hK.trans (mem_Icc.mp hj).1)
    have hn : (0 : ℝ) < j := by linarith
    have hh : (0 : ℝ) < j-1 := by linarith
    simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    field_simp
    linarith
  apply (sum_le_sum he).trans
  rw [sum_Icc_sub hR f]
  simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  linarith [show (0 : ℝ) ≤ 1/R by positivity]

variable [NeZero n]

private lemma error_mean (d : Fin (n+1) → ℕ) (B : ℕ) (hd : ∀ i, d i ≤ B)
    (j : ℕ) (hj : j ≤ n+1) :
    (𝔼 σ : Equiv.Perm (Fin (n+1)), 𝔼 w : Tape n (∑ i, d i),
      errors (density d) (d ∘ σ) (visits (large n) w) j) ≤
    j * (((B : ℝ)+1)*density d) := by
  have h (σ : Equiv.Perm (Fin (n+1))) :
      budget (d ∘ σ) j ≤ ∑ i, d i :=
    (budget_le (d ∘ σ) j).trans_eq (Equiv.sum_comp σ d)
  unfold errors
  simp_rw [expect_add_distrib, Fintype.expect_const]
  have hh := expect_le_expect (s := univ) (fun σ _ => occupancy_moment (n := n) _ _ (h σ))
  rw [prefix_mean d hj] at hh
  linarith [prefix_moment d B hd j hj]

/-- Uniform bound for the expected error score. -/
lemma score_mean (d : Fin (n+1) → ℕ) (B : ℕ) (hd : ∀ i, d i ≤ B)
    (hδ : 0 < δ) (hK : 2 ≤ K) (hr : K ≤ R) (hR : R ≤ n) :
    (𝔼 σ : Equiv.Perm (Fin (n+1)), 𝔼 w : Tape n (∑ i, d i),
      score K R δ (density d) (d ∘ σ) (visits (large n) w)) ≤
    2*((B : ℝ)+1)*density d/(δ^3*((K : ℝ)-1)) := by
  let c := 2*((B : ℝ)+1)*density d/δ^3
  have hc : 0 ≤ c := by
    have := density_nonneg d
    unfold c
    positivity
  have hh := mul_le_mul_of_nonneg_left (tail hK hr) hc
  rw [show c * (1/((K : ℝ)-1)) = 2*((B : ℝ)+1)*density d/(δ^3*((K : ℝ)-1))
    by unfold c; rw [div_mul_div_comm, mul_one]] at hh
  apply le_trans _ hh
  simp_rw [score, expect_sum_comm, ← mul_expect]
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  obtain ⟨hj, hj'⟩ := mem_Icc.mp hj
  have hp : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  apply (mul_le_mul_of_nonneg_left (error_mean d B hd j (by omega)) (by positivity)).trans
  unfold c
  apply le_of_eq
  field_simp

end NetAccuracy
