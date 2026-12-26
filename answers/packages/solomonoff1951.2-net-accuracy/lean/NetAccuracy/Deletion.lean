module

public import NetAccuracy.Likelihood
import Mathlib.Tactic.Ring

/-! Stop the likelihood identity after the layers determining the next count. -/

public section

namespace NetAccuracy

open Finset
open scoped BigOperators

variable {n m : ℕ}

/-- The budget through depth t equals j and each earlier depth uses at most j.
The second condition makes the event local even on arbitrary input sequences. -/
private def Ends (d : Fin (n+1) → ℕ) (j t : ℕ) (x : ℕ → ℕ) : Prop :=
  used d x t = j ∧ ∀ i ≤ t, used d x i ≤ j

private lemma ends_transfer (d : Fin (n+1) → ℕ) {j t : ℕ} {x y : ℕ → ℕ}
    (h : ∀ i ≤ j, x i = y i) (hx : Ends d j t x) : Ends d j t y := by
  have he (i : ℕ) (hi : i ≤ t) : used d x i = used d y i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change budget d (1 + x (used d x i)) = budget d (1 + y (used d y i))
      rw [h _ (hx.2 i (by omega)), ih (by omega)]
  exact ⟨(he t le_rfl).symm.trans hx.1, fun i hi => (he i hi) ▸ hx.2 i hi⟩

private noncomputable def mark (d : Fin (n+1) → ℕ) (j t : ℕ) (x : ℕ → ℕ) : ℝ := by
  classical
  exact if Ends d j t x then 1 else 0

private lemma mark_local (d : Fin (n+1) → ℕ) (j t : ℕ) :
    LocalAt j (mark d j t) := by
  intro x y h
  have he : Ends d j t x ↔ Ends d j t y :=
    ⟨ends_transfer d h, ends_transfer d (fun i hi => (h i hi).symm)⟩
  unfold mark
  split_ifs <;> tauto

private lemma mark_sum (d : Fin (n+1) → ℕ) (hd : ∑ i, d i = m)
    (t : ℕ) (x : ℕ → ℕ) (hx : Monotone x) (f : ℕ → ℝ) :
    (∑ j ∈ range (m+1), f j * mark d j t x) = f (used d x t) := by
  have h : used d x t ∈ range (m+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((budget_le d _).trans_eq hd))
  rw [sum_eq_single_of_mem _ h]
  · have he : Ends d (used d x t) t x :=
      ⟨rfl, fun i hi => budget_mono d (reached_mono d hx hi)⟩
    simp [mark, he]
  intro j _ hj
  have he : ¬Ends d j t x := fun h => hj h.1.symm
  simp [mark, he]

variable [NeZero n]

lemma stopped (d : Fin (n+1) → ℕ) (hd : ∑ i, d i = m) (t : ℕ) :
    (𝔼 w : Tape n m, ((n : ℝ)+1 - reached d (visits (large n) w) (t+1))) =
    𝔼 w : Tape n m, n * avoid n ^ used d (visits (small n) w) t := by
  have hh (j : ℕ) (hj : j ∈ range (m+1)) :=
    likelihood (n := n) (m := m) (Nat.le_of_lt_succ (mem_range.mp hj))
      (mark d j t) (mark_local d j t)
  have he := sum_congr (s₁ := range (m+1)) rfl hh
  simp_rw [mul_expect] at he
  rw [← expect_sum_comm, ← expect_sum_comm] at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply expect_congr rfl
    intro w _
    rw [mark_sum d hd t _ (visits_mono _ _) (fun j => (n : ℝ) - visits (large n) w j)]
    simp only [reached, used, Nat.cast_add, Nat.cast_one]
    ring
  · apply expect_congr rfl
    intro w _
    exact mark_sum d hd t _ (visits_mono _ _) (fun j => n * avoid n ^ j)

/-- The exact target deletion identity for all layers and prescribed degree lists. -/
theorem deletion (d : Fin (n+1) → ℕ) (t : ℕ) :
    (n : ℝ) + 1 - mean d (t+1) = missed d t := by
  have h (σ : Equiv.Perm (Fin (n+1))) :
      ∑ i, (d ∘ σ) i = ∑ i, d i := Equiv.sum_comp σ d
  have he := expect_congr (s := univ) rfl (fun σ _ => stopped _ (h σ) t)
  simp only [expect_sub_distrib, Fintype.expect_const] at he
  exact he

end NetAccuracy
