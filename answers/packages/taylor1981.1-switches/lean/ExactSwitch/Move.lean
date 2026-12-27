module

public import ExactSwitch.Shore

@[expose] public section
open Finset

namespace ExactSwitch

variable {V : Type} [Fintype V] [DecidableEq V] {G H : Graph V} {l : Bool} {k : ℕ}

omit [Fintype V] in
theorem Switch.reverse (s : Switch l G H) : Switch l H G := by
  obtain ⟨a,b,c,d,f,e⟩ := s
  refine ⟨a,c,b,d,?_,?_⟩
  · unfold Four at *
    grind
  · intro i j
    obtain ⟨u,v⟩ := e i j
    omega

theorem Switch.degree_eq (s : Switch l G H) : degree H = degree G := by
  obtain ⟨a,b,c,d,_,e⟩ := s
  funext i
  have q := sum_congr (s₁ := univ) rfl (fun j _ ↦ (e i j).2)
  simp [edge, ite_and, sum_add_distrib] at q
  unfold degree
  omega

theorem Walk.reverse (p : Walk l k G H) : Walk l k H G := by
  induction p with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ s ih =>
    obtain ⟨u,v,w,x,y⟩ := s
    exact Relation.ReflTransGen.head ⟨w,x,u,v,y.reverse⟩ ih

theorem Walk.trans {J : Graph V} (p : Walk l k G H) (q : Walk l k H J) : Walk l k G J :=
  Relation.ReflTransGen.trans p q

theorem Walk.isolated (p : Walk l k G H) (stop : ∀ J, Step l k G J → J = G) : H = G := by
  induction p with
  | refl => rfl
  | tail _ s ih =>
    rw [ih] at s
    exact stop _ s

theorem Walk.degree_eq (p : Walk l k G H) : degree H = degree G := by
  induction p with
  | refl => rfl
  | tail _ s ih => exact s.2.2.2.2.degree_eq.trans ih

end ExactSwitch
