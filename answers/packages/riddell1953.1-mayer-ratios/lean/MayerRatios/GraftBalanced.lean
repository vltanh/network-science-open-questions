module

public import MayerRatios.GraftCut

@[expose] public section

namespace MayerRatios.Graft

open Filter Topology Finset MeasureTheory MayerRatios.Tree
open scoped Classical
noncomputable section

variable {ι : Type} {d : ℕ} {f : Space d → ℝ}

variable [Fintype ι] {t : Tree ι} {v : Option ι} {i j : ι}

def descendants (t : Tree ι) (v : Option ι) := univ.filter (Below t v)

@[simp] lemma mem_desc : i ∈ descendants t v ↔ Below t v i := by simp [descendants]

def limb (t : Tree ι) (i : ι) := insert i (descendants t (some i))

lemma limb_cut (hp : t.parent i = v) : Cut t v (limb t i) := by
  have hi := (Below.first hp).lt
  refine ⟨fun j hj => ?_,fun j hj => ?_,fun j hj k hk => ?_⟩
  · rcases mem_insert.mp hj with h|hj
    · exact h.symm ▸ hi
    · exact hi.trans (mem_desc.mp hj).lt
  · rcases mem_insert.mp hj with h|hj
    · exact Or.inl (h.symm ▸ hp)
    cases mem_desc.mp hj with
    | first h => exact Or.inr ⟨i,mem_insert_self _ _,h⟩
    | next h h' => exact Or.inr ⟨_,mem_insert_of_mem (mem_desc.mpr h),h'⟩
  · apply mem_insert_of_mem
    apply mem_desc.mpr
    rcases mem_insert.mp hj with h|hj
    · exact .first (by rw [hk,h])
    · exact .next (mem_desc.mp hj) hk

lemma limb_exists (h : Below t v j) : ∃ i, t.parent i = v ∧ j ∈ limb t i := by
  induction h with
  | first h => exact ⟨_,h,mem_insert_self _ _⟩
  | next h hp ih =>
    obtain ⟨i,hi,hj⟩ := ih
    exact ⟨i,hi,(limb_cut hi).child _ hj _ hp⟩

/-- Choose a deepest vertex with at least one third of the labels below it. -/
lemma deep (t : Tree ι) (n : ℕ) (hn : Fintype.card ι = n) :
    ∃ v, n ≤ 3*(descendants t v).card ∧
      ∀ i, t.parent i = v → 3*(descendants t (some i)).card < n := by
  let A := univ.filter fun v => n ≤ 3*(descendants t v).card
  have hnone : descendants t none = univ := by ext i; simp [below_root]
  have hA : none ∈ A := mem_filter.mpr ⟨mem_univ _,by rw [hnone,card_univ,hn]; omega⟩
  obtain ⟨v,hv,h⟩ := exists_max_image A t.level ⟨_,hA⟩
  refine ⟨v,(mem_filter.mp hv).2,fun i hp => ?_⟩
  exact lt_of_not_ge fun hi => (Below.first hp).lt.not_ge
    (h (some i) (mem_filter.mpr ⟨mem_univ _,hi⟩))

/-- Fill a maximal branch union of size at most two thirds. If it falls
short of one third, any missing limb either fits or is itself a balanced cut. -/
lemma balanced (t : Tree ι) (n : ℕ) (hn : Fintype.card ι = n) (hn' : 2 ≤ n) :
    ∃ v U, Cut t v U ∧ U.card ∈ splitSizes n := by
  obtain ⟨v,hv,hs⟩ := deep t n hn
  let F := univ.filter fun U : Finset ι => Cut t v U ∧ 3*U.card ≤ 2*n
  have h0 : ∅ ∈ F := mem_filter.mpr ⟨mem_univ _,⟨by simp,by simp,by simp⟩,by simp⟩
  obtain ⟨U,hU,hmax⟩ := exists_max_image F card ⟨_,h0⟩
  obtain ⟨hc,hu⟩ := (mem_filter.mp hU).2
  by_cases h : n ≤ 3*U.card
  · exact ⟨v,U,hc,mem_Icc.mpr (by omega)⟩
  obtain ⟨j,hj,hj'⟩ := exists_mem_notMem_of_card_lt_card
    (show U.card < (descendants t v).card by omega)
  obtain ⟨i,hi,hij⟩ := limb_exists (mem_desc.mp hj)
  have hlimb := limb_cut hi
  have hcard : (limb t i).card ≤ (descendants t (some i)).card + 1 := card_insert_le _ _
  have hsmall := hs i hi
  by_cases hl : n ≤ 3*(limb t i).card
  · exact ⟨v,limb t i,hlimb,mem_Icc.mpr (by omega)⟩
  have hu' : U ∪ limb t i ∈ F :=
    mem_filter.mpr ⟨mem_univ _,hc.union hlimb,by have := card_union_le U (limb t i); omega⟩
  have hlt : U.card < (U ∪ limb t i).card := card_lt_card
    ((ssubset_iff_of_subset subset_union_left).mpr ⟨j,mem_union_right _ hij,hj'⟩)
  exact (hlt.not_ge (hmax _ hu')).elim

end
end MayerRatios.Graft
