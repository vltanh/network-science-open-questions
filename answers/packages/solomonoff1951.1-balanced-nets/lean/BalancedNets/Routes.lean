module

public import BalancedNets.Defs

/-! Earliest possible arrival and decomposition at the last departure from a variable row. -/

@[expose] public section

namespace BalancedNets

open Finset

variable {V : Type*} {g : Net V} {x y z u v : V} {m n k : ℕ} {S T A : Finset V}

lemma Route.later (h : Route g x y m) (hle : m ≤ n) : Route g x y n := by
  induction h generalizing n with
  | stop => exact .stop _ _
  | step h _ ih =>
    cases n with
    | zero => omega
    | succ => exact .step h (ih (by omega))

lemma Route.chain (h : Route g x y m) (h' : Route g y z n) :
    Route g x z (m + n) := by
  induction h with
  | stop => exact h'.later (by omega)
  | step h _ ih =>
    rw [Nat.succ_add]
    exact .step h (ih h')

private lemma Route.layer (h : Route g x y m) (hn : ¬Route g x y n) :
    ∃ w, Route g w y (n + 1) ∧ ¬Route g w y n := by
  induction h with
  | stop => exact (hn (.stop _ _)).elim
  | @step x w y _ h _ ih =>
    by_cases hw : Route g w y n
    · exact ⟨x, .step h hw, hn⟩
    · exact ih hw

section

variable [Fintype V]

private noncomputable def ball (g : Net V) (y : V) (n : ℕ) : Finset V := by
  classical
  exact univ.filter fun x => Route g x y n

private lemma mem_ball : x ∈ ball g y n ↔ Route g x y n := by
  classical
  simp [ball]

private lemma Route.growth (h : Route g x y m) (hn : ¬Route g x y n) :
    n < (ball g y n).card := by
  induction n with
  | zero => exact card_pos.mpr ⟨y, mem_ball.mpr (.stop _ _)⟩
  | succ n ih =>
    have hprev : ¬Route g x y n := fun r => hn (r.later (by omega))
    obtain ⟨w, hw, hw'⟩ := h.layer hprev
    have hs : ball g y n ⊆ ball g y (n + 1) :=
      fun _ hr => mem_ball.mpr ((mem_ball.mp hr).later (by omega))
    have he := card_lt_card ((ssubset_iff_of_subset hs).mpr
      ⟨w, mem_ball.mpr hw, fun h' => hw' (mem_ball.mp h')⟩)
    exact lt_of_le_of_lt (ih hprev) he

/-- A finite hitting event stabilizes by the last possible new distance. -/
theorem reach_final (g : Net V) (S T : Finset V) (t : ℕ) :
    Hit g S T t → Hit g S T (Fintype.card V - 1) := by
  rintro ⟨x, hx, y, hy, h⟩
  refine ⟨x, hx, y, hy, ?_⟩
  by_contra hn
  have hc := h.growth hn
  have hu := card_lt_card ((ssubset_iff_of_subset (subset_univ
    (ball g y (Fintype.card V - 1)))).mpr
      ⟨x, mem_univ x, fun h' => hn (mem_ball.mp h')⟩)
  rw [card_univ] at hu
  omega

end

/-- Remaining time at the earliest arrival at `u`, or zero if no departure is possible. -/
noncomputable def room (g : Net V) (S : Finset V) (u : V) (n : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun k => k = 0 ∨ ∃ x ∈ S, ∃ i, Route g x u i ∧ i + k ≤ n) n

lemma room_ge (hx : x ∈ S) (h : Route g x u m) (ht : m + k ≤ n) :
    k ≤ room g S u n := by
  classical
  unfold room
  exact Nat.le_findGreatest (by omega) (.inr ⟨x, hx, m, h, ht⟩)

lemma room_spec (h : 0 < room g S u n) :
    ∃ x ∈ S, ∃ i, Route g x u i ∧ i + room g S u n ≤ n := by
  classical
  unfold room at *
  exact (Nat.findGreatest_spec (P := fun k => k = 0 ∨ ∃ x ∈ S, ∃ i, Route g x u i ∧ i + k ≤ n)
    (Nat.zero_le n) (.inl rfl)).resolve_left (Nat.ne_of_gt h)

section

variable [Fintype V]

/-- Destinations which cannot reach `T` in fewer than `k` further steps. -/
noncomputable def safe (g : Net V) (T : Finset V) (k : ℕ) : Finset V := by
  classical
  exact univ.filter fun z => ¬∃ y ∈ T, ∃ j < k, Route g z y j

lemma mem_safe : z ∈ safe g T k ↔ ¬∃ y ∈ T, ∃ j < k, Route g z y j := by
  classical
  simp [safe]

lemma not_safe : ¬ A ⊆ safe g T k ↔ ∃ z ∈ A, ∃ y ∈ T, ∃ j < k, Route g z y j := by
  classical
  simp only [not_subset, mem_safe, not_not]

lemma safe_anti (g : Net V) (T : Finset V) : Antitone (safe g T) := by
  intro i j hij x hx
  rw [mem_safe] at *
  rintro ⟨y, hy, d, hd, r⟩
  exact hx ⟨y, hy, d, lt_of_lt_of_le hd hij, r⟩

end

variable [DecidableEq V]

/-- Add `A` to the row of `u`. -/
def add (g : Net V) (u : V) (A : Finset V) : Net V :=
  Function.update g u (g u ∪ A)

lemma mem_add : y ∈ add g u A x ↔ y ∈ g x ∨ (x = u ∧ y ∈ A) := by
  by_cases h : x = u
  · subst x
    simp [add]
  · simp [add, h]

lemma Route.add (h : Route g x y m) (u : V) (A : Finset V) :
    Route (BalancedNets.add g u A) x y m := by
  induction h with
  | stop => exact .stop _ _
  | step h _ ih => exact .step (mem_add.mpr (.inl h)) ih

lemma Route.use (h : Route g x u m) (hy : y ∈ A) (h' : Route g y z k) (ht : m + 1 + k ≤ n) :
    Route (BalancedNets.add g u A) x z n :=
  ((h.add u A).chain (.step (mem_add.mpr (.inr ⟨rfl, hy⟩)) (h'.add u A))).later (by omega)

/-- When a walk uses the new row more than once, keep only its last departure. -/
lemma Route.split_add (h : Route (BalancedNets.add g u A) x y n) :
    Route g x y n ∨ ∃ i j, i + 1 + j ≤ n ∧ Route g x u i ∧ ∃ z ∈ A, Route g z y j := by
  induction h with
  | stop => exact .inl (.stop _ _)
  | @step x w y k h _ ih =>
    rcases mem_add.mp h with h | ⟨rfl, hw⟩
    · rcases ih with r | ⟨i, j, hij, r, htail⟩
      · exact .inl (.step h r)
      · exact .inr ⟨i + 1, j, by omega, .step h r, htail⟩
    · rcases ih with r | ⟨i, j, hij, _, htail⟩
      · exact .inr ⟨0, k, by omega, .stop _ _, w, hw, r⟩
      · exact .inr ⟨0, j, by omega, .stop _ _, htail⟩

end BalancedNets
