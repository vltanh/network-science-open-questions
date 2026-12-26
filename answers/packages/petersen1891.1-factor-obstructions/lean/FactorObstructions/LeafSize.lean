module

public import FactorObstructions.Leaves

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

/-- Distinct vertices admit at most one common edge label. -/
def NoParallel (G : Graph V E) :=
  ∀ u v, u ≠ v → ∀ a b, G.hits u a → G.hits v a → G.hits u b → G.hits v b → a = b

variable {d : ℕ}

omit [Fintype V] in
lemma size_equation (gl : G.Loopless) (gd : G.RegularOn univ d) (S : Finset V) :
    d * S.card = (G.cut S).card + 2 * (G.inside S).card := by
  simpa only [univ_inter] using gd.count gl S

omit [Fintype V] in
lemma singleton_size (gl : G.Loopless) (gd : G.RegularOn univ d) (hs : S.card = 1) :
    (G.cut S).card = d := by
  obtain ⟨v,rfl⟩ := card_eq_one.mp hs
  have he : G.inside {v} = ∅ := by
    ext a
    rw [mem_inside]
    simp only [mem_singleton,notMem_empty,iff_false]
    exact fun h => gl a (h.1.trans h.2.symm)
  simpa [he] using (size_equation gl gd {v}).symm

omit [Fintype V] in
lemma leaf_odd (gl : G.Loopless) (gd : G.RegularOn univ d) (hc : (G.cut S).card = 1) :
    Odd S.card := by
  have he := size_equation gl gd S
  apply (Nat.odd_mul.mp (show Odd (d * S.card) from ?_)).2
  rw [he,hc,Nat.odd_iff]
  omega

omit [Fintype V] in
lemma leaf_min (gl : G.Loopless) (gd : G.RegularOn univ d) (hd : 5 ≤ d)
    (hc : (G.cut S).card = 1) : 3 ≤ S.card := by
  have h₁ := leaf_odd gl gd hc
  rw [Nat.odd_iff] at h₁
  by_contra! hn
  have h₂ := singleton_size gl gd (show S.card = 1 by omega)
  omega

omit [Fintype V] in
lemma interior_vertex (gl : G.Loopless) (gd : G.RegularOn univ d) (hd : 5 ≤ d)
    (hc : (G.cut S).card = 1) : ∃ v ∈ S, G.star v ⊆ G.inside S := by
  obtain ⟨a,ha⟩ := card_eq_one.mp hc
  have hn : ¬ S ⊆ {G.left a,G.right a} := by
    intro h
    have hle := card_le_card h
    rw [card_pair (gl a)] at hle
    have := leaf_min gl gd hd hc
    omega
  obtain ⟨v,hv,hx⟩ := not_subset.mp hn
  refine ⟨v,hv,fun e he => ?_⟩
  have hn' : e ∉ G.cut S := by
    intro h
    obtain rfl := mem_singleton.mp (ha ▸ h : e ∈ ({a} : Finset E))
    exact hx (by simpa [hits,eq_comm] using mem_star.mp he)
  simp only [mem_cut,crosses,not_not] at hn'
  rw [mem_inside]
  rcases mem_star.mp he with hl|hr
  · exact ⟨hl.symm ▸ hv,hn'.mp (hl.symm ▸ hv)⟩
  exact ⟨hn'.mpr (hr.symm ▸ hv),hr.symm ▸ hv⟩

omit [Fintype V] in
lemma leaf_simple_min (gl : G.Loopless) (gp : G.NoParallel)
    (gd : G.RegularOn univ d) (hd : 5 ≤ d) (hc : (G.cut S).card = 1) : d + 2 ≤ S.card := by
  obtain ⟨v,hv,h⟩ := interior_vertex gl gd hd hc
  let f (e : E) := if G.left e = v then G.right e else G.left e
  have hp (e) (he : e ∈ G.star v) : f e ≠ v ∧ f e ∈ S ∧ G.hits (f e) e := by
    obtain ⟨hl,hr⟩ := mem_inside.mp (h he)
    by_cases hn : G.left e = v
    · rw [show f e = G.right e from ite_eq_left hn]
      exact ⟨fun h => gl e (hn.trans h.symm),hr,.inr rfl⟩
    rw [show f e = G.left e from ite_eq_right hn]
    exact ⟨hn,hl,.inl rfl⟩
  have ht : (G.star v).card ≤ (S.erase v).card := by
    refine card_le_card_of_injOn f (fun e he => mem_erase.mpr ⟨(hp e he).1,(hp e he).2.1⟩) ?_
    intro a ha b hb he
    exact gp _ _ (hp a ha).1 a b (hp a ha).2.2 (mem_star.mp ha)
      (he.symm ▸ (hp b hb).2.2) (mem_star.mp hb)
  have he := gd v
  rw [univ_inter] at he
  rw [he,card_erase_of_mem hv] at ht
  have ho := leaf_odd gl gd hc
  have ho' : Odd (d * S.card) := by
    rw [size_equation gl gd,hc,Nat.odd_iff]
    omega
  have hh := (Nat.odd_mul.mp ho').1
  rw [Nat.odd_iff] at hh ho
  omega

end FactorObstructions.Graph
