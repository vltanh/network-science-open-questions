module

public import NetAccuracy.Coupling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Averaging over discovery order. An earlier large degree makes discovery
more likely. The degree at the queried position is not used to discover it. -/

public section

namespace NetAccuracy

open Finset
open scoped BigOperators

variable {n m : ℕ}

/-- The number of positions in a reached prefix. -/
lemma prefix_card {n r : ℕ} (hr : r ≤ n) :
    #{i : Fin n | i.val < r} = r := by
  rcases hr.eq_or_lt with h | h
  · subst r
    simp
  · have he : (univ.filter fun i : Fin n => i.val < r) = Iio (⟨r, h⟩ : Fin n) := by
      ext i
      simp [Fin.lt_def]
    rw [he, Fin.card_Iio]

private lemma prefix_compare (d e : Fin (n+1) → ℕ) {x : ℕ → ℕ} (hx : Monotone x)
    (j : Fin (n+1)) (hle : ∀ i, i.val < j.val → d i ≤ e i) (t : ℕ) :
    reached d x t ≤ reached e x t ∨ j.val < reached e x t := by
  induction t with
  | zero => exact Or.inl le_rfl
  | succ t ih =>
    by_cases h : j.val < reached e x t
    · exact Or.inr (h.trans_le (reached_mono e hx (Nat.le_succ t)))
    have hd : reached d x t ≤ reached e x t := ih.resolve_right h
    left
    rw [reached, reached]
    apply Nat.add_le_add_left
    apply hx
    apply le_trans _ (budget_mono e hd)
    apply sum_le_sum
    intro i _
    split
    · rename_i hi
      exact hle i (by omega)
    · exact le_rfl

private noncomputable def hit (d : Fin (n+1) → ℕ) (x : ℕ → ℕ) (t : ℕ)
    (j : Fin (n+1)) : ℝ := if j.val < reached d x t then 1 else 0

private lemma hit_le (d e : Fin (n+1) → ℕ) {x : ℕ → ℕ} (hx : Monotone x)
    (j : Fin (n+1)) (hle : ∀ i, i.val < j.val → d i ≤ e i) (t : ℕ) :
    hit d x t j ≤ hit e x t j := by
  have := prefix_compare d e hx j hle t
  unfold hit
  split_ifs <;> first | exact le_rfl | exact zero_le_one | omega

private lemma paired (d : Fin (n+1) → ℕ) {x : ℕ → ℕ} (hx : Monotone x)
    (t : ℕ) (i j : Fin (n+1)) :
    ((d j : ℝ) - d i) * hit d x t j +
      (((d ∘ Equiv.swap i j) j : ℝ) - (d ∘ Equiv.swap i j) i) *
        hit (d ∘ Equiv.swap i j) x t j ≤ 0 := by
  simp only [Function.comp_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
  rcases le_total (d i) (d j) with h | h
  · have he : hit d x t j ≤ hit (d ∘ Equiv.swap i j) x t j := by
      apply hit_le _ _ hx
      intro k hk
      by_cases he : k = i
      · simpa [he] using h
      · simp [Equiv.swap_apply_of_ne_of_ne he (show k ≠ j by omega)]
    have hp : 0 ≤ (d j : ℝ) - d i := sub_nonneg.mpr (Nat.cast_le.mpr h)
    linarith [mul_le_mul_of_nonneg_left he hp]
  · have he : hit (d ∘ Equiv.swap i j) x t j ≤ hit d x t j := by
      apply hit_le _ _ hx
      intro k hk
      by_cases he : k = i
      · simpa [he] using h
      · simp [Equiv.swap_apply_of_ne_of_ne he (show k ≠ j by omega)]
    have hp : 0 ≤ (d i : ℝ) - d j := sub_nonneg.mpr (Nat.cast_le.mpr h)
    linarith [mul_le_mul_of_nonneg_left he hp]

private lemma pair_expect (d : Fin (n+1) → ℕ) {x : ℕ → ℕ} (hx : Monotone x)
    (t : ℕ) (i j : Fin (n+1)) :
    (𝔼 σ : Equiv.Perm (Fin (n+1)), (d (σ j) : ℝ) * hit (d ∘ σ) x t j) ≤
      𝔼 σ : Equiv.Perm (Fin (n+1)), (d (σ i) : ℝ) * hit (d ∘ σ) x t j := by
  let H := fun σ : Equiv.Perm (Fin (n+1)) =>
    ((d (σ j) : ℝ) - d (σ i)) * hit (d ∘ σ) x t j
  let τ := Equiv.mulRight (Equiv.swap i j)
  have hs : (𝔼 σ, H σ) = 𝔼 σ, H (τ σ) :=
    (Fintype.expect_equiv τ _ H (fun _ => rfl)).symm
  have he : (𝔼 σ, H σ) + 𝔼 σ, H (τ σ) ≤ 0 := by
    rw [← expect_add_distrib]
    exact expect_le univ_nonempty (fun σ _ => paired (d ∘ σ) hx t i j)
  rw [← hs] at he
  have hn : (𝔼 σ, H σ) ≤ 0 := by linarith
  simp only [H, sub_mul, expect_sub_distrib] at hn
  exact sub_nonpos.mp hn

private lemma position (d : Fin (n+1) → ℕ) {x : ℕ → ℕ} (hx : Monotone x)
    (t : ℕ) (j : Fin (n+1)) :
    (𝔼 σ : Equiv.Perm (Fin (n+1)), (d (σ j) : ℝ) * hit (d ∘ σ) x t j) ≤
      𝔼 σ : Equiv.Perm (Fin (n+1)), density d * hit (d ∘ σ) x t j := by
  apply le_trans (b := 𝔼 i, 𝔼 σ : Equiv.Perm (Fin (n+1)),
    (d (σ i) : ℝ) * hit (d ∘ σ) x t j)
  · exact le_expect univ_nonempty (fun i _ => pair_expect d hx t i j)
  rw [expect_comm]
  apply expect_le_expect
  intro σ _
  rw [← expect_mul]
  have he : (𝔼 i, (d (σ i) : ℝ)) = density d :=
    Fintype.expect_equiv σ _ (fun i => (d i : ℝ)) (fun _ => rfl)
  rw [he]

private lemma hit_sum (d : Fin (n+1) → ℕ) (x : ℕ → ℕ) (t : ℕ)
    (h : reached d x t ≤ n+1) : (∑ j, hit d x t j) = (reached d x t : ℝ) := by
  have he := congrArg (Nat.cast : ℕ → ℝ) (prefix_card h)
  rw [card_filter] at he
  simpa only [hit, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using he

private lemma weighted_hit_sum (d : Fin (n+1) → ℕ) (x : ℕ → ℕ) (t : ℕ) :
    (∑ j, (d j : ℝ) * hit d x t j) = (used d x t : ℝ) := by
  simp [hit, used, budget, mul_ite, Nat.cast_ite]

private lemma used_expect (d : Fin (n+1) → ℕ) (w : Tape n m) (t : ℕ) :
    (𝔼 σ : Equiv.Perm (Fin (n+1)), (used (d ∘ σ) (visits (small n) w) t : ℝ)) ≤
    density d * 𝔼 σ : Equiv.Perm (Fin (n+1)),
      (reached (d ∘ σ) (visits (small n) w) t : ℝ) := by
  let x := visits (small n) w
  have h (e : Fin (n+1) → ℕ) : reached e x t ≤ n+1 := by
    cases t with
    | zero => rw [reached]; omega
    | succ k =>
      rw [reached, Nat.add_comm]
      exact Nat.add_le_add_right (visits_le w (by simp [small]) _) _
  have he (e : Fin (n+1) → ℕ) := hit_sum e x t (h e)
  change (𝔼 σ : Equiv.Perm (Fin (n+1)), (used (d ∘ σ) x t : ℝ)) ≤
    density d * 𝔼 σ : Equiv.Perm (Fin (n+1)), (reached (d ∘ σ) x t : ℝ)
  simp_rw [← weighted_hit_sum, ← he, mul_expect, mul_sum]
  rw [expect_sum_comm, expect_sum_comm]
  exact sum_le_sum (fun j _ => position d (visits_mono _ _) t j)

/-- The expected budget spent in the reduced net is at most the population
mean degree times the expected number of reached vertices. -/
theorem budget_bound (d : Fin (n+1) → ℕ) (t : ℕ) :
    (𝔼 σ : Equiv.Perm (Fin (n+1)), 𝔼 w : Tape n (∑ i, d i),
      (used (d ∘ σ) (visits (small n) w) t : ℝ)) ≤
      density d * expected (small n) d t := by
  unfold expected
  rw [expect_comm, expect_comm (f := fun (σ : Equiv.Perm (Fin (n+1)))
    (w : Tape n (∑ i, d i)) => (reached (d ∘ σ) (visits (small n) w) t : ℝ)),
    mul_expect]
  exact expect_le_expect fun w _ => used_expect d w t

end NetAccuracy
