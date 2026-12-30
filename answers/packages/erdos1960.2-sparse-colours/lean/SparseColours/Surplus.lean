module

public import SparseColours.SurplusBound

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Surplus

open Occ

variable {V : Type} [Fintype V] {x : Graph V} {S A B : Finset V} {u v w : V}

variable (q : ℕ) [NeZero q]

structure Pieces (x : Graph V) (S : Finset V) (F : Finset (Finset V)) : Prop where
  subset : ∀ A ∈ F, A ⊆ S
  nonempty : ∀ A ∈ F, A.Nonempty
  disjoint : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B
  total : opt q (insideSet S x) = ∑ A ∈ F, opt q (insideSet A x)
  surplus : ∀ A ∈ F, 1 ≤ opt q (insideSet A x) ∧
    A.card + q * opt q (insideSet A x) ≤ (insideSet A x).card + (if q = 3 then 1 else 0)

lemma join_pieces {F G : Finset (Finset V)} (h : Split x S A B) (hd : Disjoint A B)
    (hf : Pieces q x A F) (hg : Pieces q x B G) : Pieces q x S (F ∪ G) := by
  have he (U : Finset V) (hu : U ∈ F) (W : Finset V) (hw : W ∈ G) : Disjoint U W :=
    hd.mono (hf.subset _ hu) (hg.subset _ hw)
  have hd' : Disjoint F G := by
    refine disjoint_left.mpr fun U hu hw => ?_
    obtain ⟨v,hv⟩ := hf.nonempty _ hu
    exact disjoint_left.mp (he _ hu _ hw) hv hv
  constructor
  · intro U hu
    rcases mem_union.mp hu with hu|hu
    · exact (hf.subset _ hu).trans h.left
    · exact (hg.subset _ hu).trans h.right
  · intro U hu
    exact (mem_union.mp hu).elim (hf.nonempty _) (hg.nonempty _)
  · intro U hu W hw hne
    rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hw with hw|hw
    · exact hf.disjoint U hu W hw hne
    · exact he U hu W hw
    · exact (he W hw U hu).symm
    · exact hg.disjoint U hu W hw hne
  · rw [sum_union hd',h.costs q,hf.total,hg.total]
  intro U hu
  exact (mem_union.mp hu).elim (hf.surplus _) (hg.surplus _)

lemma find_pieces (hq : 3 ≤ q) (hs : Simple x) (S : Finset V) : ∃ F, Pieces q x S F := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases Nat.eq_zero_or_pos (opt q (insideSet S x)) with h|h
    · refine ⟨∅,?_⟩
      constructor <;> simp [h]
    by_cases hc : Connected x S
    · have hne : S.Nonempty := by
        by_contra hn
        rw [not_nonempty_iff_eq_empty.mp hn,inside_small x (by simp),zero_cost] at h
        omega
      have hv := connected_bound q hq hs hc
      refine ⟨{S},?_⟩
      constructor
      · simp
      · simpa using hne
      · simp
      · simp
      simp only [mem_singleton,forall_eq]
      refine ⟨h,?_⟩
      by_cases hq' : q = 3
      · rw [ite_eq_left hq']
        exact hv.basic
      rw [ite_eq_right hq',add_zero]
      exact hv.strict (by omega) h
    obtain ⟨A,hA,ha,hcl⟩ := cut_of_disconnected hc
    obtain ⟨F,hF⟩ := ih _ hA
    obtain ⟨G,hG⟩ := ih _ (sdiff_ssubset hA.1 ha)
    have hd : Disjoint A (S \ A) := disjoint_left.mpr fun _ hu hw => (mem_sdiff.mp hw).2 hu
    exact ⟨F ∪ G,join_pieces q (split_across hA.1 hcl) hd hF hG⟩

end SparseColours.Surplus

namespace SparseColours

/-- The optimal cost is a sum over disjoint induced subgraphs of positive
cost. Each has at least its order plus q times its cost in edges, with a
deduction of one edge for q equal to three. -/
theorem surplus_witness {V : Type} [Fintype V] (q : ℕ) [NeZero q] (hq : 3 ≤ q)
    (x : Multiset (Pair V)) (hs : (x.map (fun e => ({e.val.1,e.val.2} : Finset V))).Nodup) :
    ∃ F : Finset (Finset V), (∀ S ∈ F, S.Nonempty) ∧
      (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
      opt q x = ∑ S ∈ F, opt q (insideSet S x) ∧
      ∀ S ∈ F, 1 ≤ opt q (insideSet S x) ∧
        S.card + q * opt q (insideSet S x) ≤
          (insideSet S x).card + (if q = 3 then 1 else 0) := by
  obtain ⟨F,h⟩ := Surplus.find_pieces q hq (x:=x) hs univ
  exact ⟨F,h.nonempty,h.disjoint,by simpa only [Surplus.inside_all] using h.total,h.surplus⟩

end SparseColours
