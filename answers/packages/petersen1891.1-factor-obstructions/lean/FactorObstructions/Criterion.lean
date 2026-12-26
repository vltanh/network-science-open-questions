module

public import FactorObstructions.ClassSize
public import FactorObstructions.Accounting

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

variable {I : Type*} [Fintype I] {A B : Finset V} {C : I → Finset V}

omit [Fintype V] in
lemma volume_inside (gl : G.Loopless) (M : Finset E) (A : Finset V) :
    (∑ v ∈ A, (M ∩ G.star v).card) =
      (M ∩ G.cut A).card + 2 * (M ∩ G.inside A).card := by
  have he : M ∩ G.inside A = M.filter fun e => G.left e ∈ A ∧ G.right e ∈ A :=
    by ext; simp [mem_inside]
  rw [he]
  exact degree_sum gl _ _

variable {k : ℕ}

omit [Fintype V] in
lemma RegularOn.count (m : G.RegularOn M k) (gl : G.Loopless) (A : Finset V) :
    k * A.card = (M ∩ G.cut A).card + 2 * (M ∩ G.inside A).card := by
  have h := volume_inside gl M A
  simpa [m _,mul_comm] using h

omit [Fintype V] in
lemma RegularOn.no_obstruction (m : G.RegularOn M k) (gl : G.Loopless)
    (hk : Even k) (hp : 0 < k) (r : G.Obstruction A B C) : False := by
  have hl := m.count gl A
  have hr := m.count gl B
  rw [r.toRegions.left_count,r.independent.empty,inter_empty,card_empty] at hl
  rw [r.toRegions.right_count] at hr
  have h (i) : (M ∩ G.boundary A (C i)).card ≤ (M ∩ G.boundary B (C i)).card +
      2 * ((G.boundary A (C i)).card / 2) := by
    have hc := m.count gl (C i)
    have he : Even (k * (C i).card) := hk.mul_right _
    rw [Nat.even_iff] at he
    rw [r.toRegions.region_count] at hc
    have hb : (M ∩ G.boundary A (C i)).card ≤ (G.boundary A (C i)).card :=
      card_le_card inter_subset_right
    omega
  have hs := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_add_distrib,← mul_sum] at hs
  have ht := Nat.mul_lt_mul_of_pos_left r.excess hp
  rw [Nat.mul_add] at ht
  have hk' : 2 ≤ k := by rw [Nat.even_iff] at hk; omega
  have hb := Nat.mul_le_mul_right (∑ i, (G.boundary A (C i)).card / 2) hk'
  omega

omit [Fintype V] in
lemma Obstruction.no_factor (r : G.Obstruction A B C) (gl : G.Loopless) :
    ¬∃ M, G.TwoFactor M := by
  rintro ⟨M,m⟩
  exact RegularOn.no_obstruction (k := 2) m gl even_two (by decide) r

universe u v

/-- Independent cut criterion. The residual regions can be unions of components. -/
theorem criterion {V : Type u} {E : Type v} [Fintype V] [Fintype E] {G : Graph V E}
    (gl : G.Loopless) : (¬∃ M, G.TwoFactor M) ↔
      ∃ (I : Type (max u v)) (_ : Fintype I) (A B : Finset V) (C : I → Finset V),
        G.Obstruction A B C := by
  constructor
  · intro hn
    have he : ¬∃ N : (Frame.frame G).Subgraph, N.IsPerfectMatching := by
      rintro ⟨N,hN⟩
      exact hn (Frame.extract gl hN)
    obtain ⟨I,hi,f,hf⟩ := Barrier.normal_of_missing _ he
    let : Fintype I := hi
    exact ⟨I,hi,_,_,_,Frame.obstruction hf⟩
  rintro ⟨I,hi,A,B,C,r⟩
  let : Fintype I := hi
  exact r.no_factor gl

end FactorObstructions.Graph
