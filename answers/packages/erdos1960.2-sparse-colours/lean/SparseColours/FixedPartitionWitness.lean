module

public import SparseColours.FixedPartitionEdges

/-! Degree and cost bounds for a word containing every edge on each block. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Fixed.Partition

open Occ

variable {V : Type} [Fintype V] {m q u : ℕ} {ω : Fresh V m} {F : Finset (Finset V)}
variable {A : Finset V} {v w : V}

private lemma adjacent (h : {v,w} ∈ keys ω) (hne : v ≠ w) :
    Surplus.Adj (edgeBag ω) v w := by
  obtain ⟨e,he,hk⟩ := Multiset.mem_map.mp (mem_keys.mp h)
  let f : Pair V := ⟨(v,w),mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hne⟩⟩
  rcases same_key.mp (show key e = key f from hk) with rfl|rfl
  · exact ⟨f,he,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨flipPair f,he,.inr ⟨rfl,rfl⟩⟩

private lemma min_degree (hf : F ∈ blocks V (q+1) u) (he : blockEdges F ⊆ keys ω) (v : V) :
    q ≤ (star (edgeBag ω) v).card := by
  obtain ⟨A,hA,hv⟩ := covered hf v
  have hs : A.erase v ⊆ univ.filter (Surplus.Adj (edgeBag ω) v) := by
    intro w hw
    obtain ⟨hne,hw⟩ := mem_erase.mp hw
    refine mem_filter.mpr ⟨mem_univ _,adjacent (he ?_) hne.symm⟩
    exact mem_biUnion.mpr ⟨A,hA,pair_mem hv hw hne.symm⟩
  have hc : (A.erase v).card = q := by
    rw [card_erase_of_mem hv,(mem_filter.mp hf).2.2.2.2 _ hA,Nat.add_sub_cancel]
  have hd := Surplus.deg_star (simple ω) (mem_univ v)
  rw [Surplus.inside_all] at hd
  exact hc.symm.le.trans ((card_le_card hs).trans_eq hd)

private lemma complete_inside (ha : A ∈ F) (he : blockEdges F ⊆ keys ω) :
    VectorLaw.completeOn A ((insideSet A (edgeBag ω)).map key) := by
  intro a h
  obtain ⟨e,he,rfl⟩ := Multiset.mem_map.mp (mem_keys.mp (he (mem_biUnion.mpr ⟨A,ha,h⟩)))
  have hs := (mem_powersetCard.mp h).1
  exact Multiset.mem_map.mpr ⟨e,Multiset.mem_filter.mpr
    ⟨he,hs (by simp [key]),hs (by simp [key])⟩,rfl⟩

private lemma sum_cost (hd : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B)
    (x : Graph V) (c : V → Fin q) :
    ∑ A ∈ F, cost q (insideSet A x) c ≤ cost q x c := by
  induction x using Multiset.induction_on with
  | empty => simp [insideSet,cost]
  | cons e x ih =>
    let P := fun A : Finset V => e.val.1 ∈ A ∧ e.val.2 ∈ A
    let j := if c e.val.1 = c e.val.2 then 1 else (0:ℕ)
    have hc : (F.filter P).card ≤ 1 := by
      refine card_le_one.mpr fun A ha B hb => ?_
      obtain ⟨ha,ha'⟩ := mem_filter.mp ha
      obtain ⟨hb,hb'⟩ := mem_filter.mp hb
      exact by_contra fun hne => disjoint_left.mp (hd _ ha _ hb hne) ha'.1 hb'.1
    have hstep (A : Finset V) : cost q (insideSet A (e ::ₘ x)) c =
        (if P A then j else 0) + cost q (insideSet A x) c := by
      unfold insideSet
      by_cases h : P A
      · rw [Multiset.filter_cons_of_pos x h,cost_cons,ite_eq_left h]
      rw [Multiset.filter_cons_of_neg x h,ite_eq_right h,zero_add]
    simp only [hstep,sum_add_distrib,cost_cons]
    refine Nat.add_le_add ?_ ih
    rw [← sum_filter,sum_const,smul_eq_mul]
    exact (Nat.mul_le_mul_right j hc).trans_eq (one_mul _)

variable [NeZero q]

lemma witness_of_blocks (hf : F ∈ blocks V (q+1) u) (he : blockEdges F ⊆ keys ω) :
    witness q u (Fintype.card V) (edgeBag ω) := by
  have hd := min_degree hf he
  have hv : vertices (edgeBag ω) = univ := by
    exact eq_univ_of_forall fun v => mem_filter.mpr ⟨mem_univ _,(NeZero.pos q).trans_le (hd v)⟩
  refine ⟨by rw [hv,card_univ],fun v _ => hd v,?_⟩
  obtain ⟨c,hc⟩ := exists_opt q (edgeBag ω)
  obtain ⟨hF,_,hdis,hb⟩ := (mem_filter.mp hf).2
  have h (A : Finset V) (ha : A ∈ F) : 1 ≤ cost q (insideSet A (edgeBag ω)) c :=
    (VectorLaw.clique_failure (p:=q) (hb _ ha) (complete_inside ha he)).trans_le (opt_le _ _ _)
  have h₁ := sum_le_sum h
  rw [sum_const,smul_eq_mul,mul_one,hF] at h₁
  exact h₁.trans ((sum_cost hdis _ c).trans_eq hc)

end SparseColours.Fixed.Partition
