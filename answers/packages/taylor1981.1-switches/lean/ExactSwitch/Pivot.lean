module

public import ExactSwitch.Rows

@[expose] public section
open Finset

namespace ExactSwitch

variable {V : Type} [Fintype V] [DecidableEq V] {G H : Graph V} {l : Bool} {k : ℕ}

open scoped Classical
noncomputable section

variable {a b c d i j : V}

/-- One of the two unordered pairs, read in either direction. -/
def Pairs (a b c d i j : V) : Prop :=
  (i = a ∧ j = b) ∨ (i = b ∧ j = a) ∨ (i = c ∧ j = d) ∨ (i = d ∧ j = c)

def flip (G : Graph V) (a b c d : V) : Graph V := fun i j ↦
  if Pairs a c b d i j then 1 else
  if Pairs a b c d i j then G i j - 1 else G i j

/-- A choice of present edges with opposite pairs missing. -/
structure Pivot (G : Graph V) (a b c d : V) : Prop where
  four : Four a b c d
  ab : 0 < G a b
  cd : 0 < G c d
  ac : G a c = 0
  bd : G b d = 0

omit [Fintype V] in
theorem Four.unit (f : Four a b c d) (i j : V) :
    edge a b i j + edge c d i j = if Pairs a b c d i j then 1 else 0 := by
  unfold Four at f
  unfold edge Pairs
  grind

omit [DecidableEq V] [Fintype V] in
theorem Four.cross (f : Four a b c d) : Four a c b d := by
  unfold Four at *
  grind

omit [DecidableEq V] in
theorem Thin.pivot (g : Thin k G) (ab : 0 < G a b) (ac : a ≠ c) (bd : b ≠ d)
    (m : G a c = 0) (n : G b d = 0) : Pivot G a b c d := by
  have ab' : a ≠ b := by rintro rfl; simp [g.diag] at ab
  have ad : a ≠ d := by rintro rfl; rw [g.symm] at ab; omega
  have bc : b ≠ c := by rintro rfl; omega
  have ca : G c a = 0 := (g.symm _ _).trans m
  have cd : c ≠ d := by
    rintro rfl
    exact ab' (g.zeros c a b ac.symm bc.symm ca ((g.symm _ _).trans n))
  have pos : 0 < G c d := by
    by_contra! e
    exact ad (g.zeros c a d ac.symm cd ca (by omega))
  exact ⟨⟨ab',ac,ad,bc,bd,cd⟩,ab,pos,m,n⟩

omit [DecidableEq V] in
theorem Pivot.valid (p : Pivot G a b c d) (g : Thin k G) :
    Valid false (flip G a b c d) := by
  have f := p.four
  unfold Four at f
  constructor
  · intro i j
    have := g.symm i j
    unfold flip Pairs
    grind
  · intro i
    change flip G a b c d i i = 0
    have := g.diag i
    unfold flip Pairs
    grind

theorem Pivot.switch (p : Pivot G a b c d) (g : Thin k G) :
    Switch false G (flip G a b c d) := by
  refine ⟨a,b,c,d,Or.inr p.four,?_⟩
  intro i j
  rw [add_assoc (flip ..), add_assoc (G i j), p.four.unit, p.four.cross.unit]
  have pos : Pairs a b c d i j → 0 < G i j := by
    have := g.symm i j
    have := p.ab
    have := p.cd
    unfold Pairs
    grind
  have neg : Pairs a c b d i j → G i j = 0 := by
    have := g.symm i j
    have := p.ac
    have := p.bd
    unfold Pairs
    grind
  unfold flip
  split_ifs <;> grind

omit [DecidableEq V] in
private lemma covered (p : Pivot G a b c d) (g : Thin k G) {t : V}
    (old : G i t = 0) (it : i ≠ t) (x : Pairs a b c d i j) : Pairs a c b d i t := by
  have z := p.four
  obtain ⟨_,ac,_,_,bd,_⟩ := z
  rcases x with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl, g.zeros _ _ _ it ac old p.ac⟩
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, g.zeros _ _ _ it bd old p.bd⟩))
  · exact Or.inr (Or.inl ⟨rfl, g.zeros _ _ _ it ac.symm old ((g.symm _ _).trans p.ac)⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, g.zeros _ _ _ it bd.symm old ((g.symm _ _).trans p.bd)⟩))

omit [DecidableEq V] in
theorem Pivot.matching (p : Pivot G a b c d) (g : Thin k G) :
    MatchingZeros (flip G a b c d) := by
  intro i j t ij it z w
  have test (x : V) (h : flip G a b c d i x = 0) :
      ¬ Pairs a c b d i x ∧ (Pairs a b c d i x ∨ G i x = 0) := by
    unfold flip at h
    split_ifs at h <;> grind
  rcases test j z with ⟨nj, q | q⟩ <;> rcases test t w with ⟨nt, r | r⟩
  · have := p.four
    unfold Four at this
    unfold Pairs at q r
    grind
  · exact (nt (covered p g r it q)).elim
  · exact (nj (covered p g q ij r)).elim
  · exact g.zeros i j t ij it q r

theorem Pivot.move (p : Pivot G a b c d) (g : Thin k G) (m : Missing (flip G a b c d)) :
    Thin k (flip G a b c d) ∧ Step false k G (flip G a b c d) := by
  have s := p.switch g
  have h : Thin k (flip G a b c d) :=
    ⟨g.card, p.valid g, m, p.matching g, s.degree_eq.symm ▸ g.bound⟩
  exact ⟨h,g.valid,g.exactly,h.valid,h.exactly,s⟩

end

end ExactSwitch
