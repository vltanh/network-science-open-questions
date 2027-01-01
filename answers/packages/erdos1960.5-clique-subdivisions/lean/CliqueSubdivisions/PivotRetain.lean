module

public import CliqueSubdivisions.PivotLaw
public import CliqueSubdivisions.SimplicityAssignment

/-! Choose a set of high vertices to protect. On deletion of a chain with
unmarked ends, retain paired branch stubs of residual degree zero or at least
two. A cubic loop requires deleting the remaining chain at that vertex. -/

@[expose] public section

namespace CliqueSubdivisions.Pivot

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Arms Simplicity

variable {m s D : ℕ} {v : Word s m} {W : Finset (Fin s)}
    {q : Slot m → Slot m} {i j : Slot m} {G : Finset (Slot m)}

structure Pairs (v : Word s m) (q : Slot m → Slot m) : Prop where
  back : Function.Involutive q
  inside : ∀ i ∈ branches v, q i ∈ branches v
  free : ∀ i ∈ branches v, q i ≠ i

lemma pairs_kernel (v : Word s m) (π : Shuffle m) : Pairs v (kernel v π) :=
  ⟨kernel_back _ _, fun _ => kernel_inside π, fun _ => kernel_ne π⟩

def stubs (v : Word s m) (W : Finset (Fin s)) := W.biUnion (fibre v)

@[simp] lemma mem_stubs : i ∈ stubs v W ↔ v i ∈ W := by simp [stubs]

/-- Stubs at the chosen vertices and at their neighbours in the kernel. -/
def marked (v : Word s m) (q : Slot m → Slot m) (W : Finset (Fin s)) :=
  (stubs v W).biUnion (fun a => insert a (fibre v (v (q a))))

lemma mem_marked (h : v i ∈ W) : i ∈ marked v q W :=
  mem_biUnion.mpr ⟨i,mem_stubs.mpr h,mem_insert_self _ _⟩

lemma marked_near (hp : Pairs v q) (he : v j = v i) (h : v (q i) ∈ W) :
    j ∈ marked v q W :=
  mem_biUnion.mpr ⟨q i,mem_stubs.mpr h,mem_insert_of_mem
    (mem_fibre.mpr (he.trans (congrArg v (hp.back _).symm)))⟩

lemma high_branch (h : 3 ≤ freq v (v i)) : i ∈ branches v :=
  mem_filter.mpr ⟨mem_univ _, (show freq v (v i) ≠ 2 by omega)⟩

lemma marked_subset (hp : Pairs v q) (hW : ∀ x ∈ W, 3 ≤ freq v x) :
    marked v q W ⊆ branches v := by
  intro i hi
  obtain ⟨j,hj,hij⟩ := mem_biUnion.mp hi
  have hj' := high_branch (hW _ (mem_stubs.mp hj))
  rcases mem_insert.mp hij with rfl|he
  · exact hj'
  exact same_branch (hp.inside _ hj') (mem_fibre.mp he)

lemma marked_card (hm : ∀ x, freq v x ≤ D) (q : Slot m → Slot m)
    (W : Finset (Fin s)) : (marked v q W).card ≤ W.card * D * (D+1) := by
  have hs : (stubs v W).card ≤ W.card * D := by
    refine card_biUnion_le.trans ((sum_le_sum fun x _ => hm x).trans_eq ?_)
    rw [sum_const,smul_eq_mul]
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i ∈ stubs v W, (D+1) :=
      sum_le_sum fun i _ => (card_insert_le _ _).trans (Nat.add_le_add_right (hm _) 1)
    _ = (stubs v W).card * (D+1) := by rw [sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hs

lemma branch_degree (h : ∀ x, 2 ≤ freq v x) (hi : i ∈ branches v) :
    3 ≤ (fibre v (v i)).card := by
  have h' : 2 ≤ (fibre v (v i)).card := h _
  have hn := (mem_filter.mp hi).2
  omega

/-- Paired branch stubs retaining every stub at the protected vertices. -/
structure Stable (v : Word s m) (q : Slot m → Slot m) (W : Finset (Fin s))
    (G : Finset (Slot m)) : Prop where
  sub : G ⊆ branches v
  closed : ∀ i ∈ G, q i ∈ G
  keep : ∀ i, v i ∈ W → i ∈ G
  many : ∀ i ∈ G, 2 ≤ ((fibre v (v i)) ∩ G).card

lemma stable_all (hp : Pairs v q) (h : ∀ x, 2 ≤ freq v x) (hW : ∀ x ∈ W, 3 ≤ freq v x) :
    Stable v q W (branches v) := by
  refine ⟨Subset.rfl,hp.inside,fun _ hi => high_branch (hW _ hi),?_⟩
  intro i hi
  rw [inter_eq_left.mpr (show fibre v (v i) ⊆ branches v from
    fun _ he => same_branch hi (mem_fibre.mp he))]
  exact (show 2 ≤ 3 by decide).trans (branch_degree h hi)

lemma many_after {T A : Finset (Slot m)} (hi : i ∈ branches v)
    (h : T.card + 2 ≤ (fibre v (v i)).card) (ht : ∀ j ∈ A, v j = v i → j ∈ T) :
    2 ≤ (fibre v (v i) ∩ (branches v \ A)).card := by
  have hd := card_le_card_sdiff_add_card (s := fibre v (v i)) (t := T)
  refine le_trans (show 2 ≤ (fibre v (v i) \ T).card by omega) (card_le_card ?_)
  intro j hj
  obtain ⟨he,hn⟩ := mem_sdiff.mp hj
  exact mem_inter.mpr ⟨he,mem_sdiff.mpr ⟨same_branch hi (mem_fibre.mp he),
    fun ha => hn (ht j ha (mem_fibre.mp he))⟩⟩

lemma avoid_pair (hp : Pairs v q) (h : ∀ x, 2 ≤ freq v x) (hW : ∀ x ∈ W, 3 ≤ freq v x)
    (ha : i ∈ branches v) (h₁ : i ∉ marked v q W) (h₂ : q i ∉ marked v q W)
    (hgood : v i = v (q i) → (fibre v (v i)).card ≠ 3) :
    Stable v q W (branches v \ {i,q i}) := by
  refine ⟨sdiff_subset,?_,?_,?_⟩
  · intro j hj
    obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
    refine mem_sdiff.mpr ⟨hp.inside _ hj,?_⟩
    simp only [mem_insert,mem_singleton] at hn ⊢
    rintro (he | he)
    · exact hn (Or.inr ((hp.back _).symm.trans (congrArg q he)))
    exact hn (Or.inl (hp.back.injective he))
  · intro j hj
    refine mem_sdiff.mpr ⟨high_branch (hW _ hj),?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl | rfl)
    · exact h₁ (mem_marked hj)
    exact h₂ (mem_marked hj)
  intro j hj
  have hb := (mem_sdiff.mp hj).1
  have hd := branch_degree h hb
  by_cases he : v i = v j
  · by_cases he' : v (q i) = v j
    · refine many_after (T := {i,q i}) hb ?_ (fun _ h' _ => h')
      have hn := hgood (he.trans he'.symm)
      rw [card_pair (hp.free _ ha).symm,← he]
      rw [← he] at hd
      omega
    refine many_after (T := {i}) hb (by rw [card_singleton];exact hd) ?_
    intro a ha' hx
    rcases mem_insert.mp ha' with rfl|ha''
    · exact mem_singleton_self _
    rw [mem_singleton.mp ha''] at hx
    exact (he' hx).elim
  refine many_after (T := {q i}) hb (by rw [card_singleton];exact hd) ?_
  intro a ha' hx
  exact (mem_insert.mp ha').resolve_left fun h' => he ((congrArg v h'.symm).trans hx)

lemma stable_avoid (hp : Pairs v q) (h : ∀ x, 2 ≤ freq v x) (hW : ∀ x ∈ W, 3 ≤ freq v x)
    (ha : i ∈ branches v) (h₁ : i ∉ marked v q W) (h₂ : q i ∉ marked v q W) :
    ∃ G, Stable v q W G ∧ i ∉ G := by
  by_cases hg : v i = v (q i) → (fibre v (v i)).card ≠ 3
  · exact ⟨_,avoid_pair hp h hW ha h₁ h₂ hg,by simp⟩
  push Not at hg
  obtain ⟨he,hc⟩ := hg
  let F := fibre v (v i)
  refine ⟨branches v \ (F ∪ F.image q),⟨sdiff_subset,?_,?_,?_⟩,by simp [F]⟩
  · intro j hj
    obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
    refine mem_sdiff.mpr ⟨hp.inside _ hj,?_⟩
    intro hq
    rcases mem_union.mp hq with h'|h'
    · exact hn (mem_union_right _ (mem_image.mpr ⟨q j,h',hp.back j⟩))
    obtain ⟨a,ha',he'⟩ := mem_image.mp h'
    exact hn (mem_union_left _ ((hp.back.injective he') ▸ ha'))
  · intro j hj
    refine mem_sdiff.mpr ⟨high_branch (hW _ hj),?_⟩
    intro hn
    rcases mem_union.mp hn with h'|h'
    · exact h₁ (mem_marked (by rw [← mem_fibre.mp h']; exact hj))
    obtain ⟨a,ha',rfl⟩ := mem_image.mp h'
    exact h₁ (marked_near hp (mem_fibre.mp ha').symm hj)
  intro j hj
  have hb := (mem_sdiff.mp hj).1
  have hne : v j ≠ v i := fun h' =>
    (mem_sdiff.mp hj).2 (mem_union_left _ (mem_fibre.mpr h'))
  let T := (F \ {i,q i}).image q
  have hT : T.card ≤ 1 := by
    have hsb : ({i,q i} : Finset (Slot m)) ⊆ F := by simp [insert_subset_iff,F,he]
    refine card_image_le.trans ?_
    rw [card_sdiff_of_subset hsb,card_pair (hp.free _ ha).symm]
    change (fibre v (v i)).card - 2 ≤ 1
    omega
  refine many_after (T := T) hb (le_trans (by omega : T.card+2 ≤ 3) (branch_degree h hb)) ?_
  intro a ha' h'
  rcases mem_union.mp ha' with ha''|ha''
  · exact (hne (h'.symm.trans (mem_fibre.mp ha''))).elim
  obtain ⟨b,hb',rfl⟩ := mem_image.mp ha''
  refine mem_image.mpr ⟨b,mem_sdiff.mpr ⟨hb',?_⟩,rfl⟩
  simp only [mem_insert,mem_singleton]
  rintro (rfl|rfl)
  · exact hne (h'.symm.trans he.symm)
  rw [hp.back] at h'
  exact hne h'.symm

end

end CliqueSubdivisions.Pivot
