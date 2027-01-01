module

public import CliqueSubdivisions.TagProduct

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions
namespace Arrival

namespace Product

variable {Ω : Type} {n m : ℕ}

/-- Edge labels decompose into old edges and the star of the last vertex. -/
def parts (n : ℕ) : Fin (n.choose 2) ⊕ Fin n ≃ Fin ((n+1).choose 2) :=
  Equiv.ofBijective (Sum.elim oldLabel starLabel)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro (a|a) (b|b) h
      · exact congrArg Sum.inl (oldLabel_injective _ h)
      · exact (labels_ne _ _ h).elim
      · exact (labels_ne _ _ h.symm).elim
      · exact congrArg Sum.inr (starLabel_injective _ h),
      by simp [Fintype.card_sum, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]⟩)

def splitTags (Ω : Type) (n : ℕ) :
    Tags Ω (n+1) ≃ Tags Ω n × (Fin n → Ω) :=
  ((parts n).symm.arrowCongr (Equiv.refl Ω)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

def incident (x : Tags Ω (n+1)) (v : Fin n) := x (starLabel v)

lemma split_tags (x : Tags Ω (n+1)) :
    splitTags Ω n x = (restrictTags x, incident x) := rfl

lemma split_weight (w : Ω → ℝ) (x : Tags Ω (n+1)) :
    tagWeight w x = tagWeight w (restrictTags x) * weight w (incident x) := by
  unfold tagWeight
  rw [← (parts n).prod_comp (fun e => w (x e)), Fintype.prod_sum_type]
  rfl

lemma split_seen [Fintype Ω] (cut : Fin (m+1) → Ω → Prop) (x : Tags Ω (n+1)) (i : Fin (m+1)) :
    seen cut x i = attachVertex (seen cut (restrictTags x) i) (view (cut i) (incident x)) := by
  ext e
  constructor
  · intro he
    have hc := (mem_filter.mp he).2
    obtain ⟨a, rfl⟩ := (parts n).surjective e
    cases a with
    | inl a =>
      exact mem_union_left _ (mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hc⟩,rfl⟩)
    | inr a =>
      exact mem_union_right _ (mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hc⟩,rfl⟩)
  intro he
  rw [seen, mem_filter]
  refine ⟨mem_univ _, ?_⟩
  rcases mem_union.mp he with hl | hr
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hl
    exact (mem_filter.mp ha).2
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
  exact (mem_filter.mp ha).2

lemma split_prob [Fintype Ω] (w : Ω → ℝ) (E : Tags Ω n → (Fin n → Ω) → Prop) :
    prob (tagWeight w) (fun x => E (restrictTags x) (incident x)) =
      ∑ x, tagWeight w x * prob (weight w) (E x) := by
  calc
    _ = ∑ t : Tags Ω n × (Fin n → Ω),
        if E t.1 t.2 then tagWeight w t.1 * weight w t.2 else 0 := by
      apply Fintype.sum_equiv (splitTags Ω n)
      intro x
      rw [split_tags, split_weight]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      rw [prob, mul_sum]
      apply sum_congr rfl
      intro z _
      split_ifs <;> simp

lemma static_view {cut : Fin (m+1) → Ω → Prop}
    (hc : ∀ i j, i ≤ j → ∀ a, cut i a → cut j a)
    {z : Fin n → Ω} (he : view (cut 0) z = view (cut (Fin.last m)) z)
    (i : Fin (m+1)) : view (cut i) z = view (cut 0) z := by
  have hmono : Monotone (fun j => view (cut j) z) := by
    intro a b hab e h
    exact mem_filter.mpr ⟨mem_univ _,hc a b hab _ (mem_filter.mp h).2⟩
  exact le_antisymm ((hmono (Fin.le_last i)).trans_eq he.symm) (hmono (Fin.zero_le _))

end Product

end Arrival
end CliqueSubdivisions
