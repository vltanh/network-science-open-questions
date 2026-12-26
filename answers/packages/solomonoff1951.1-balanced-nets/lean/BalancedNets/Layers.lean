module

public import BalancedNets.Routes

/-! The past of a breadth-first search only observes rows strictly before its current frontier. -/

public section

namespace BalancedNets

open Finset

variable {V : Type*} {g h : Net V} {x y : V} {S : Finset V} {R : ℕ → Finset V} {n : ℕ}

private lemma Route.last (r : Route g x y (n + 1)) :
    x = y ∨ ∃ z, Route g x z n ∧ y ∈ g z := by
  induction n generalizing x with
  | zero =>
    cases r with
    | stop => exact .inl rfl
    | step h r =>
      cases r with
      | stop => exact .inr ⟨_, .stop _ _, h⟩
  | succ n ih =>
    cases r with
    | stop => exact .inl rfl
    | step h r =>
      rcases ih r with rfl | ⟨z, r', hz⟩
      · exact .inr ⟨_, .stop _ _, h⟩
      · exact .inr ⟨z, .step h r', hz⟩

variable [Fintype V]

lemma mem_reached : y ∈ reached g S n ↔ ∃ x ∈ S, Route g x y n := by
  classical
  simp [reached, Hit]

lemma reached_zero (g : Net V) (S : Finset V) : reached g S 0 = S := by
  ext x
  rw [mem_reached]
  constructor
  · rintro ⟨y, hy, r⟩
    cases r with
    | stop => exact hy
  · exact fun h => ⟨_, h, .stop _ _⟩

lemma reached_mono (g : Net V) (S : Finset V) : Monotone (reached g S) := by
  intro i j hij y hy
  obtain ⟨x, hx, r⟩ := mem_reached.mp hy
  exact mem_reached.mpr ⟨x, hx, r.later hij⟩

variable [DecidableEq V]

lemma reached_succ (g : Net V) (S : Finset V) (n : ℕ) :
    reached g S (n + 1) = S ∪ (reached g S n).biUnion g := by
  ext y
  rw [mem_reached, mem_union, mem_biUnion]
  constructor
  · rintro ⟨x, hx, r⟩
    rcases r.last with rfl | ⟨z, r', hz⟩
    · exact .inl hx
    · exact .inr ⟨z, mem_reached.mpr ⟨x, hx, r'⟩, hz⟩
  · rintro (hy | ⟨z, hz, hy⟩)
    · exact ⟨y, hy, .stop _ _⟩
    obtain ⟨x, hx, r⟩ := mem_reached.mp hz
    exact ⟨x, hx, r.chain (.step hy (.stop _ 0))⟩

/-- All earlier rows lie outside the current frontier. -/
private lemma Observed.before (ho : Observed g S R n) {i : ℕ} (hi : i < n)
    (hx : x ∈ reached g S i) : x ∉ frontier R n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [frontier, ← ho n (by omega)]
    intro h
    exact (mem_sdiff.mp h).2 (reached_mono g S (show i ≤ n by omega) hx)

/-- Changing frontier rows preserves the specified observations. -/
lemma Observed.change (ho : Observed g S R n)
    (he : ∀ x ∉ frontier R n, g x = h x) : Observed h S R n := by
  intro i hi
  induction i with
  | zero => rw [reached_zero, ← ho 0 hi, reached_zero]
  | succ i ih =>
    have he' : reached h S i = reached g S i :=
      (ih (by omega)).trans (ho i (by omega)).symm
    rw [← ho _ hi, reached_succ, reached_succ, he']
    congr 1
    apply biUnion_congr rfl
    exact fun x hx => (he x (ho.before hi hx)).symm

/-- The new layer is exactly the fresh destinations of the current frontier. -/
lemma Observed.next (ho : Observed g S R n) :
    reached g S (n + 1) \ reached g S n = (frontier R n).biUnion g \ R n := by
  ext y
  rw [mem_sdiff, mem_sdiff, reached_succ, mem_union, mem_biUnion, mem_biUnion, ho n le_rfl]
  have prev (x : V) (hx : x ∈ R n) (hy : y ∈ g x) (hn : y ∉ R n) :
      x ∈ frontier R n := by
    cases n with
    | zero => exact hx
    | succ n =>
      rw [frontier, mem_sdiff]
      refine ⟨hx, fun h => hn ?_⟩
      rw [← ho _ le_rfl, reached_succ, ho n (by omega)]
      exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨x, h, hy⟩))
  constructor
  · rintro ⟨hy | ⟨x, hx, hy⟩, hn⟩
    · rw [← ho n le_rfl] at hn
      exact (hn (mem_reached.mpr ⟨y, hy, .stop _ _⟩)).elim
    · exact ⟨⟨x, prev x hx hy hn, hy⟩, hn⟩
  · rintro ⟨⟨x, hx, hy⟩, hn⟩
    have h : x ∈ R n := by
      cases n with
      | zero => exact hx
      | succ n => exact (mem_sdiff.mp hx).1
    exact ⟨.inr ⟨x, h, hy⟩, hn⟩

end BalancedNets
