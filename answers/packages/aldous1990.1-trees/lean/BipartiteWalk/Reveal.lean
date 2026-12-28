module

public import BipartiteWalk.Gates

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace BipartiteWalk

variable {V : Type} {c : V → Bool} {s : Finset V}
  {p : V → V} {x y z a b u v : V}

lemma mark_test :
    Mark c s p x a b ↔
      c a = c x ∧ c b = !c x ∧ c (owner s p a) = c a ∧
      (if c (owner s p b) = c a then owner s p b = x else owner s p a = x) := by
  simp only [Mark,tip]
  split <;> simp_all

lemma readyOutside (hp : Forest c s p) (hr : Ready c s p a b) :
    tip c s p a b ∉ s := by
  obtain ⟨h,h',h''⟩ := hr
  unfold tip
  split
  · intro hb
    have := owner_old hp hb
    grind
  · exact h''.resolve_right ‹_›

lemma readyColor (hr : Ready c s p a b) :
    c (owner s p (tip c s p a b)) = c a := by
  unfold tip
  split <;> first | assumption | exact hr.2.1

variable [LinearOrder V]

lemma reveal (hp : Forest c s p) (hy : y ∉ s) (hz : p y ∈ s)
    (ha : c a = c (p y)) (hb : c b = c y) :
    Mark c (insert y s) (close p y) y b a ↔
      Ready c s p a b ∧ gate s p (tip c s p a b) = y := by
  have he := hp.2.1 y hy
  have ua : gate s p a = y → owner s p a = p y := fun h ↦ congrArg p h
  have ub : gate s p b = y → owner s p b = p y := fun h ↦ congrArg p h
  have ga : a ∈ s → gate s p a = a := fun h ↦ gate_old hp h
  have za := owner_mem hp a
  have zb := owner_mem hp b
  rw [mark_test, prune_owner hp hy hz, prune_owner hp hy hz]
  unfold Ready tip
  cases h : c y <;> grind

end BipartiteWalk
