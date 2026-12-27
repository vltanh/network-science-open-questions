module

public import ExactSwitch.Pivot

@[expose] public section
open Finset

namespace ExactSwitch

variable {V : Type} [Fintype V] [DecidableEq V] {G H : Graph V} {l : Bool} {k : ℕ}

open scoped Classical
noncomputable section

variable {a b c d : V}

/-- The complete support apart from ac and bd, with ab and cd doubled. -/
def frame (a b c d : V) : Graph V := fun i j ↦
  if i = j ∨ Pairs a c b d i j then 0 else if Pairs a b c d i j then 2 else 1

def Normal (G : Graph V) : Prop :=
  Simple G ∨ ∃ a b c d, Four a b c d ∧ G = frame a b c d

def doubles (G : Graph V) : Finset (V × V) := univ.filter (fun z ↦ G z.1 z.2 = 2)

theorem flip_smaller (g : Thin k G) (c d : V) (e : G a b = 2) :
    #(doubles (flip G a b c d)) < #(doubles G) := by
  apply card_lt_card
  constructor
  · rintro ⟨i,j⟩
    have := g.le_two i j
    simp [doubles]
    unfold flip
    split_ifs <;> omega
  · intro sub
    have z := sub (show (a,b) ∈ doubles G by simp [doubles, e])
    simp [doubles] at z
    unfold flip Pairs at z
    grind

private lemma Pivot.full_doubles (p : Pivot G a b c d) (g : Thin k G)
    (m : ¬ Missing (flip G a b c d)) : G a b = 2 ∧ G c d = 2 := by
  have z : flip G a b c d a b ≠ 0 := fun h ↦ m ⟨a,b,p.four.1,h⟩
  have w : flip G a b c d c d ≠ 0 := fun h ↦ m ⟨c,d,p.four.2.2.2.2.2,h⟩
  have f := p.four
  have := g.le_two a b
  have := g.le_two c d
  unfold Four at f
  unfold flip Pairs at z w
  grind

private lemma Pivot.only_doubles (p : Pivot G a b c d) (g : Thin k G)
    (m : ¬ Missing (flip G a b c d)) {i j : V} (e : G i j = 2) : Pairs a b c d i j := by
  obtain ⟨ab,cd⟩ := p.full_doubles g m
  obtain ⟨t,it,x⟩ := g.partner e
  have nz : flip G a b c d i t ≠ 0 := fun h ↦ m ⟨i,t,it,h⟩
  have h : Pairs a c b d i t := by
    unfold flip at nz
    grind
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl, g.unique e ab⟩
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, g.unique e cd⟩))
  · exact Or.inr (Or.inl ⟨rfl, g.unique e ((g.symm _ _).trans ab)⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, g.unique e ((g.symm _ _).trans cd)⟩))

theorem Pivot.terminal (p : Pivot G a b c d) (g : Thin k G)
    (m : ¬ Missing (flip G a b c d)) : G = frame a b c d := by
  funext i j
  have sym := g.symm i j
  have ac := p.ac
  have bd := p.bd
  obtain ⟨ab,cd⟩ := p.full_doubles g m
  have u := g.le_two i j
  have v := g.diag i
  have w := p.only_doubles g m (i := i) (j := j)
  have nz : i ≠ j → flip G a b c d i j ≠ 0 := fun ne z ↦ m ⟨i,j,ne,z⟩
  unfold frame
  split
  · unfold Pairs at *
    grind
  · split
    · unfold Pairs at *
      grind
    · unfold flip at nz
      grind

/-- Every bounded realization reaches a simple one or a four-vertex frame.
    `lem:reduce` -/
theorem normalize {G : Graph V} (g : Thin k G) :
    ∃ J, Walk false k G J ∧ Thin k J ∧ Normal J := by
  by_cases s : Simple G
  · exact ⟨G, Relation.ReflTransGen.refl, g, Or.inl s⟩
  unfold Simple at s
  push Not at s
  obtain ⟨a,b,u⟩ := s
  have e : G a b = 2 := le_antisymm (g.le_two _ _) u
  have f : G b a = 2 := (g.symm _ _).trans e
  obtain ⟨c,ac,x⟩ := g.partner e
  obtain ⟨d,bd,y⟩ := g.partner f
  have p := g.pivot (by omega : 0 < G a b) ac bd x y
  by_cases m : Missing (flip G a b c d)
  · obtain ⟨h,v⟩ := p.move g m
    have decr := flip_smaller g c d e
    obtain ⟨J,w,t,n⟩ := normalize h
    exact ⟨J, Relation.ReflTransGen.head v w, t, n⟩
  · exact ⟨G, Relation.ReflTransGen.refl, g, Or.inr ⟨a,b,c,d,p.four,p.terminal g m⟩⟩
termination_by #(doubles G)

end

end ExactSwitch
