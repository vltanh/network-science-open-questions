module

public import MatchingRatio.Color

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] [Fintype V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

def front (G : Edges V) (A : Finset V) : Finset V :=
  univ.filter (fun y => ∃ x ∈ A, ({x,y} : Finset V) ∈ G)

theorem mem_front : y ∈ front G A ↔ ∃ x ∈ A, ({x,y} : Finset V) ∈ G := by
  simp [front]

def Bridge (G : Edges V) (H A E : Finset V) : Prop :=
  ∃ k ∈ H, k ∉ A ∧ ∃ y ∈ front G A, E = {k,y}

theorem Model.hit (h : Model G b K) (s : Split G H) (sub : A ⊆ H)
    (ua : u ∈ A) (zn : z ∉ front G A) (n : N ∈ states G {u,z}) :
    ∃ e ∈ N, Bridge G H A e := by
  classical
  obtain ⟨M,m⟩ := h.has_perfect
  have a : #A ≤ #(front G A) := by
    apply matched_le h.graph m u (disjoint_empty_right A)
    exact fun x hx y e => mem_front.mpr ⟨x,hx,state_sub m e⟩
  have side (y) (hy : y ∈ front G A) : y ∉ H := by
    obtain ⟨x,hx,xy⟩ := mem_front.mp hy
    exact (s x y xy).mp (sub hx)
  have dis : Disjoint (front G A) ({u,z} : Finset V) := by
    refine disjoint_left.mpr ?_
    intro t ht lt
    simp only [mem_insert,mem_singleton] at lt
    rcases lt with rfl|rfl
    · exact side t ht (sub ua)
    exact zn ht
  by_contra! no
  have loss : #(front G A) ≤ #(A.erase u) := by
    apply matched_le h.graph n u dis
    intro y hy k e
    rw [pair_comm] at e
    have ks := (s k y (state_sub n e)).mpr (side y hy)
    have kn : k ≠ u := fun eq => fresh n (mem_insert_self _ _) (by simp [eq] :
      u ∈ ({k,y} : Finset V)) e
    refine mem_erase.mpr ⟨kn,?_⟩
    exact of_not_not fun ka => no _ e ⟨k,ks,ka,y,hy,rfl⟩
  exact not_lt_of_ge (a.trans loss) (card_erase_lt_of_mem ua)


variable {a : ℝ}

theorem Model.beyond (h : Model G b K) (s : Split G H) (sub : A ⊆ H)
    (hi : ∀ x ∈ A, a ≤ height G b x) (ha : 2 < a) (ua : u ∈ A)
    (eq : C G b u z = height G b u) : z ∉ front G A := by
  intro front
  obtain ⟨x,xa,e⟩ := mem_front.mp front
  have p := h.cross_part s (sub ua) (sub xa) e
  rw [eq,mul_comm] at p
  exact (not_lt_of_ge (le_of_mul_le_mul_right p (h.h_pos _))) (ha.trans_le (hi _ xa))

end MatchingRatio
