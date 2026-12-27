module

public import ExactSwitch.Reduction

@[expose] public section
open Finset

namespace ExactSwitch

variable {V : Type} [Fintype V] [DecidableEq V] {G H : Graph V} {l : Bool} {k : ℕ}

def unresolved (G H : Graph V) : Finset (V × V) :=
  univ.filter fun z ↦ 0 < G z.1 z.2 ∧ H z.1 z.2 = 0

omit [DecidableEq V] in
private lemma discrepancy (s : Simple G) (d : degree G = degree H) (e : G ≠ H) :
    ∃ a b, 0 < G a b ∧ H a b = 0 := by
  by_contra! bad
  apply e
  funext i j
  have le (t : V) : G i t ≤ H i t := by
    have := s i t
    have := bad i t
    omega
  by_contra hn
  have lt : degree G i < degree H i :=
    sum_lt_sum (fun t _ ↦ le t) ⟨j,mem_univ _,lt_of_le_of_ne (le j) hn⟩
  rw [d] at lt
  exact lt_irrefl _ lt

private lemma associated (g : Thin k G) (h : Thin k H) (s : Simple G) (t : Simple H)
    (d : degree G = degree H) {i j : V} (ij : i ≠ j) (z : H i j = 0) :
    ∃ c, i ≠ c ∧ G i c = 0 := by
  apply (holes_pos_iff G i).mp
  have y := (holes_pos_iff H i).mpr ⟨j,ij,z⟩
  have q := g.simple_degree s i
  rw [d] at q
  have r := h.simple_degree t i
  omega

private lemma correct_pair {a b c d : V} (s : Simple G) (h : Thin k H) (p : Pivot G a b c d)
    (z : H a b = 0) :
    #(unresolved (flip G a b c d) H) < #(unresolved G H) := by
  apply card_lt_card
  constructor
  · rintro ⟨i,j⟩
    simp [unresolved]
    intro x y
    have ac : H a c ≠ 0 := fun u ↦ p.four.2.2.2.1
      (h.zeros a b c p.four.1 p.four.2.1 z u)
    have bd : H b d ≠ 0 := fun u ↦ p.four.2.2.1
      (h.zeros b a d p.four.1.symm p.four.2.2.2.2.1 ((h.symm b a).trans z) u)
    have sym := h.symm i j
    unfold flip Pairs at x
    grind
  · intro sub
    have v := sub (show (a,b) ∈ unresolved G H by simp [unresolved, z, p.ab])
    simp [unresolved] at v
    have := s a b
    have := p.four
    unfold Four at this
    unfold flip Pairs at v
    grind

omit [DecidableEq V] [Fintype V] in
private lemma simple_flip {a b c d : V} (s : Simple G) :
    Simple (flip G a b c d) := by
  intro i j
  have := s i j
  unfold flip
  split_ifs <;> omega

omit [DecidableEq V] [Fintype V] in
private lemma flip_missing {a b c d : V} (s : Simple G) (p : Pivot G a b c d) :
    flip G a b c d a b = 0 := by
  have := s a b
  have f := p.four
  unfold Four at f
  unfold flip Pairs
  grind

/-- Endpoints of the same degree list with only single edges are joined by
    matching flips. `lem:simple` -/
theorem simple_connected {G : Graph V} (g : Thin k G) (h : Thin k H)
    (s : Simple G) (t : Simple H) (d : degree G = degree H) : Walk false k G H := by
  by_cases eq : G = H
  · subst G
    exact Relation.ReflTransGen.refl
  obtain ⟨a,b,pos,z⟩ := discrepancy s d eq
  have ne : a ≠ b := by rintro rfl; simp [g.diag] at pos
  obtain ⟨c,ac,x⟩ := associated g h s t d ne z
  obtain ⟨u,bu,y⟩ := associated g h s t d ne.symm ((h.symm b a).trans z)
  have p := g.pivot pos ac bu x y
  obtain ⟨r,step⟩ := p.move g ⟨a,b,ne,flip_missing s p⟩
  have dec := correct_pair s h p z
  exact Relation.ReflTransGen.head step
    (simple_connected r h (simple_flip s) t (step.2.2.2.2.degree_eq.trans d))
termination_by #(unresolved G H)

end ExactSwitch
