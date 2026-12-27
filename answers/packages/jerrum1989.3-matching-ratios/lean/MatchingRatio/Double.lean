module

public import MatchingRatio.Tips

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

/-- Joining at the roots factors the corresponding deletion counts. -/
theorem root_join (g : Pairs G) (dis : Disjoint S T) (odd : #S % 2 = 1)
    (us : u ∈ S) (vt : v ∈ T)
    (e : ({u,v} : Finset V) ∈ G) (sep : Apart (G.erase {u,v}) S T) :
    count G (S ∪ T) = count G (S.erase u) * count G (T.erase v) := by
  rw [count_bridge g dis us vt e sep,count_odd g odd,zero_mul,add_zero]

/-- A root adjacent to both sets of distinguished vertices gives a product lower bound. -/
theorem extend_roots (g : Pairs G) (dis : Disjoint S T) (xs : x ∉ S) (xt : x ∉ T)
    (sa : A ⊆ S) (tb : B ⊆ T) (adj : ∀ v ∈ A ∪ B, ({x,v} : Finset V) ∈ G) :
    2 * tips G S A * tips G T B ≤ tips G (insert x (S ∪ T)) (A ∪ B) := by
  have left := one_side g dis xs xt sa tb (fun _ h => adj _ (mem_union_right _ h))
  have right := one_side g dis.symm xt xs tb sa (fun _ h => adj _ (mem_union_left _ h))
  rw [union_comm T S,mul_comm] at right
  rw [mul_assoc,two_mul]
  unfold tips at *
  rw [sum_union (dis.mono sa tb)]
  exact add_le_add left right

variable [Fintype V]

theorem pair_sum_lower (G : Edges V) (d : Disjoint A B) :
    ∑ p ∈ A ×ˢ B, count G (univ \ {p.1,p.2}) ≤
      #((ensemble G).filter fun M => #(missed M) = 2) := by
  let F (p : V × V) := states G {p.1,p.2}
  have dis : (↑(A ×ˢ B) : Set (V × V)).PairwiseDisjoint F := by
    intro p hp q hq ne
    apply disjoint_left.mpr
    intro M mp mq
    unfold F at mp mq
    rw [state_iff] at mp mq
    have eq := (mem_filter.mp mp).2.symm.trans (mem_filter.mp mq).2
    have pn := disjoint_left.mp d (mem_product.mp hp).1
    have qn := disjoint_left.mp d (mem_product.mp hq).1
    have pb := (mem_product.mp hp).2
    have qb := (mem_product.mp hq).2
    have a := (Finset.ext_iff.mp eq p.1).mp (mem_insert_self _ _)
    have b' := (Finset.ext_iff.mp eq p.2).mp (mem_insert_of_mem (mem_singleton_self _))
    simp only [mem_insert,mem_singleton] at a b'
    apply ne
    apply Prod.ext <;> grind
  have eq (p : V × V) : count G (univ \ {p.1,p.2}) = #(F p) := by
    have a := unweighted G {p.1,p.2}
    simp [Z,mass] at a
    exact a.symm
  simp_rw [eq]
  rw [← card_biUnion dis]
  apply card_le_card
  refine biUnion_subset.mpr ?_
  intro p hp M h
  have ne : p.1 ≠ p.2 := by
    obtain ⟨pa,pb⟩ := mem_product.mp hp
    exact fun eq => disjoint_left.mp d pa (eq.symm ▸ pb)
  unfold F at h
  rw [state_iff] at h
  obtain ⟨m,ms⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨m,by simp [ms,ne]⟩

theorem join_lower (g : Pairs G) (dis : Disjoint S T) (all : S ∪ T = univ)
    (sa : A ⊆ S) (tb : B ⊆ T) :
    (tips G S A : ℝ) * tips G T B / count G univ ≤ near G (fun _ => 1) := by
  rw [near,unweighted,sdiff_empty]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [mass,prod_const_one,sum_const,nsmul_eq_mul,mul_one]
  suffices h : tips G S A * tips G T B ≤
      #((ensemble G).filter fun M => #(missed M) = 2) by exact_mod_cast h
  apply le_trans _ (pair_sum_lower _ (dis.mono sa tb))
  rw [sum_product,tips,tips,sum_mul]
  apply sum_le_sum
  intro u hu
  rw [mul_sum]
  apply sum_le_sum
  intro v hv
  have un := disjoint_left.mp dis (sa hu)
  have vn := disjoint_right.mp dis (tb hv)
  have eq : univ \ ({u,v} : Finset V) = S.erase u ∪ T.erase v := by
    rw [← all]
    ext
    simp
    grind
  rw [eq]
  exact count_mul_le g (dis.mono (erase_subset _ _) (erase_subset _ _))

end MatchingRatio
