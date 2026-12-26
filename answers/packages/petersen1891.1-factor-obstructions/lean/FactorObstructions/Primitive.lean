module

public import FactorObstructions.Classification

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

/-- Primitivity for a graph of prescribed degree d. The two edge sets
partition the labeled multiset. -/
def Primitive (G : Graph V E) (d : ℕ) : Prop :=
  ¬ ∃ M k l, 0 < k ∧ 0 < l ∧ k + l = d ∧ G.RegularOn M k ∧ G.RegularOn Mᶜ l

variable {d k : ℕ}

theorem RegularOn.twoFactor (m : G.RegularOn M k) (gl : G.Loopless)
    (hk : Even k) (hp : 0 < k) : ∃ N, G.TwoFactor N := by
  by_contra hn
  obtain ⟨I,hi,A,B,C,r⟩ := (criterion gl).mp hn
  let : Fintype I := hi
  exact m.no_obstruction gl hk hp r

omit [Fintype V] in
lemma RegularOn.remainder (gd : G.RegularOn univ d) (m : G.RegularOn M k) :
    G.RegularOn Mᶜ (d-k) := by
  intro v
  have he : Mᶜ ∩ G.star v = G.star v \ M := by ext; simp [and_comm]
  have hv := gd v
  rw [univ_inter] at hv
  rw [he,card_sdiff,hv,m v]

theorem primitive_iff (gl : G.Loopless) (gd : G.RegularOn univ d)
    (ho : Odd d) (hd : 3 ≤ d) :
    G.Primitive d ↔ ¬∃ M, G.TwoFactor M := by
  constructor
  · rintro hp ⟨M,hm⟩
    exact hp ⟨M,2,d-2,by decide,by omega,by omega,hm,gd.remainder hm⟩
  rintro hn ⟨M,k,l,hk,hl,he,h₁,h₂⟩
  by_cases h : Even k
  · exact hn (h₁.twoFactor gl h hk)
  have he' : Even l := by
    rw [Nat.odd_iff] at ho
    rw [Nat.even_iff] at h ⊢
    omega
  exact hn (h₂.twoFactor gl he' hl)

universe u v

theorem primitive_criterion {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    {G : Graph V E} (gl : G.Loopless) (gd : G.RegularOn univ d)
    (ho : Odd d) (hd : 3 ≤ d) :
    G.Primitive d ↔
      ∃ (I : Type (max u v)) (_ : Fintype I) (A B : Finset V) (C : I → Finset V),
        G.Obstruction A B C :=
  (primitive_iff gl gd ho hd).trans (criterion gl)

end FactorObstructions.Graph
