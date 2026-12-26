module

public import FactorObstructions.Hall

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

variable {I : Type*} {A B : Finset V} {C : I → Finset V}

/-- Sides A and B, and the remaining regions without edges between them. -/
structure Regions (G : Graph V E) (A B : Finset V) (C : I → Finset V) : Prop where
  independent : G.Independent A
  separate : ∀ v ∈ A, v ∉ B
  away : ∀ i v, v ∈ C i → v ∉ A ∧ v ∉ B
  parts : ∀ i j v, v ∈ C i → v ∈ C j → i = j
  total : ∀ v, v ∈ A ∨ v ∈ B ∨ ∃ i, v ∈ C i
  closed : ∀ i j e, G.left e ∈ C i → G.right e ∈ C j → i = j

def between (G : Graph V E) (A B : Finset V) (e : E) :=
  G.left e ∈ A ∧ G.right e ∈ B ∨ G.right e ∈ A ∧ G.left e ∈ B

noncomputable def boundary (G : Graph V E) (A B : Finset V) :=
  univ.filter (G.between A B)

noncomputable def inside (G : Graph V E) (B : Finset V) :=
  univ.filter fun e => G.left e ∈ B ∧ G.right e ∈ B

omit [Fintype V] in
lemma mem_boundary : e ∈ G.boundary A B ↔ G.between A B e := by simp [boundary]

omit [Fintype V] in
lemma mem_inside : e ∈ G.inside B ↔ G.left e ∈ B ∧ G.right e ∈ B := by simp [inside]

omit [Fintype V] in
lemma boundary_comm (G : Graph V E) (A B : Finset V) :
    G.boundary A B = G.boundary B A := by
  ext e
  simp only [mem_boundary,between]
  tauto

omit [Fintype V] in
lemma Independent.empty (hi : G.Independent A) : G.inside A = ∅ := by
  have he (e : E) (h : e ∈ G.inside A) : False :=
    hi _ (mem_inside.mp h).1 _ (mem_inside.mp h).2 ⟨e,.inl ⟨rfl,rfl⟩⟩
  exact eq_empty_iff_forall_notMem.mpr he

variable [Fintype I]

structure Obstruction (G : Graph V E) (A B : Finset V) (C : I → Finset V) : Prop
    extends G.Regions A B C where
  excess : B.card + (∑ i, (G.boundary A (C i)).card / 2) < A.card

end FactorObstructions.Graph
