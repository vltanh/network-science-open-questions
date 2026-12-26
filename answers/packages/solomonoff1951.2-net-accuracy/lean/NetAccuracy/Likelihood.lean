module

public import NetAccuracy.Tickets
import Mathlib.Tactic.Ring

/-! A likelihood identity for any event observed by a deterministic draw time. -/

public section

namespace NetAccuracy

open Finset
open scoped BigOperators

variable {n m j : ℕ}

/-- A function on discovery paths depends only on the counts up to j. -/
@[expose] def LocalAt (j : ℕ) (H : (ℕ → ℕ) → ℝ) : Prop :=
  ∀ x y, (∀ i ≤ j, x i = y i) → H x = H y

private lemma same_past (g : ℕ → ℕ) (w : Tape n m) (i : Fin m)
    (u : Fin (n*(n+1))) (k : ℕ) (hk : k ≤ i.val) :
    visits g (Function.update w i u) k = visits g w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hm : k < m := by omega
    have hne : (⟨k, hm⟩ : Fin m) ≠ i := by exact ne_of_lt (show k < i.val from hk)
    rw [visits, visits, dite_eq_left hm, dite_eq_left hm, ih (by omega), Function.update_of_ne hne]

variable [NeZero n]

@[expose] noncomputable def next (g : ℕ → ℕ) (x : ℕ → ℕ) (j : ℕ)
    (u : Fin (n*(n+1))) :=
  Function.update x (j+1) (step g (x j) u.val)

lemma one_ticket (g : ℕ → ℕ) (hj : j < m)
    {H : (ℕ → ℕ) → ℝ} (hH : LocalAt (j+1) H) :
    (𝔼 w : Tape n m, H (visits g w)) =
    𝔼 w : Tape n m, 𝔼 u : Fin (n*(n+1)), H (next g (visits g w) j u) := by
  rw [resample ⟨j, hj⟩ (fun w : Tape n m => H (visits g w))]
  apply expect_congr rfl
  intro w _
  apply expect_congr rfl
  intro u _
  apply hH
  intro k hk
  unfold next
  by_cases he : k = j+1
  · subst k
    rw [visits, dite_eq_left hj, same_past _ _ _ _ j le_rfl, Function.update_self,
      Function.update_self]
  rw [Function.update_of_ne he]
  exact same_past _ _ _ _ _ (show k ≤ j by omega)

private noncomputable def continuation (n j : ℕ) (H : (ℕ → ℕ) → ℝ) (x : ℕ → ℕ) :=
  avoid n * 𝔼 u : Fin (n*(n+1)), H (next (small n) x j u)

omit [NeZero n] in
private lemma local_continuation {H : (ℕ → ℕ) → ℝ} (hH : LocalAt (j+1) H) :
    LocalAt j (continuation n j H) := by
  intro x y he
  unfold continuation
  congr 1
  apply expect_congr rfl
  intro u _
  apply hH
  intro k hk
  unfold next
  by_cases h : k = j+1
  · subst k
    rw [Function.update_self, Function.update_self, he j le_rfl]
  rw [Function.update_of_ne h, Function.update_of_ne h, he k (by omega)]

private lemma weight_step (hj : j < m) {H : (ℕ → ℕ) → ℝ} (hH : LocalAt (j+1) H) :
    (𝔼 w : Tape n m, ((n : ℝ) - visits (large n) w (j+1)) * H (visits (large n) w)) =
    𝔼 w : Tape n m, ((n : ℝ) - visits (large n) w j) *
      continuation n j H (visits (large n) w) := by
  have hl : LocalAt (j+1) (fun x => ((n : ℝ) - x (j+1)) * H x) := by
    intro x y he
    dsimp only
    rw [he (j+1) le_rfl, hH x y he]
  rw [one_ticket (large n) hj hl]
  apply expect_congr rfl
  intro w _
  unfold continuation next
  simp only [Function.update_self]
  exact step_weight _ (visits_le w (by simp [large]) j)
    (fun k => H (Function.update (visits (large n) w) (j+1) k))

/-- Weight each full path by its number of unseen vertices at time j.
After normalization this is the reduced path law to the same time. -/
lemma likelihood (hj : j ≤ m) (H : (ℕ → ℕ) → ℝ) (hH : LocalAt j H) :
    (𝔼 w : Tape n m, ((n : ℝ) - visits (large n) w j) * H (visits (large n) w)) =
    n * avoid n ^ j * 𝔼 w : Tape n m, H (visits (small n) w) := by
  induction j generalizing H with
  | zero =>
    simp only [visits, Nat.cast_zero, sub_zero, pow_zero, mul_one, mul_expect]
    apply expect_congr rfl
    intro w _
    rw [hH (visits (large n) w) (visits (small n) w) (by
      intro i hi
      have : i = 0 := by omega
      simp [this, visits])]
  | succ j ih =>
    rw [weight_step hj hH, ih (by omega) _ (local_continuation hH),
      one_ticket (small n) hj hH]
    unfold continuation
    rw [← mul_expect, pow_succ]
    ring

end NetAccuracy
