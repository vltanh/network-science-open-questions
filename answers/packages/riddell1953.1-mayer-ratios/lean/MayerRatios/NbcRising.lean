module

public import MayerRatios.NbcToggle

@[expose] public section

namespace MayerRatios.Nbc

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {ι : Type} {c : Option ι → ℝ} {t : Tree ι} {u v a b : Option ι}

/-- Coordinates increase away from the root. -/
def Rising (c : Option ι → ℝ) (t : Tree ι) : Prop :=
  ∀ j, c (t.parent j) < c (some j)

/-- Follow the parent chain to the first coordinate at most the cutoff.
The root terminates the chain even when above the cutoff. -/
private def descend (t : Tree ι) (c : Option ι → ℝ) (cutoff : ℝ) :
    ℕ → Option ι → Option ι
  | 0, w => w
  | _+1, none => none
  | n+1, some j =>
    if c (some j) ≤ cutoff then some j else descend t c cutoff n (t.parent j)

private def ancestor (t : Tree ι) (c : Option ι → ℝ) (cutoff : ℝ) (w : Option ι) :=
  descend t c cutoff (t.level w) w

private lemma ancestor_le (t : Tree ι) {B : ℝ} (hu : c u ≤ B) :
    ancestor t c B u = u := by
  cases u with
  | none => rfl
  | some j =>
    rw [ancestor,Tree.level_some,t.level_step,descend,ite_eq_left hu]

private lemma ancestor_gt (t : Tree ι) {B : ℝ} {j : ι} (hu : B < c (some j)) :
    ancestor t c B (some j) = ancestor t c B (t.parent j) := by
  rw [ancestor,Tree.level_some,t.level_step,descend,ite_eq_right (not_le.mpr hu)]
  rfl

private lemma parent_side (h : Rising c t) (hab : c a < c b) (j : ι)
    (hk : edgeKey c s(a,b) < edgeKey c s(some j,t.parent j)) :
    (c a < c (ancestor t c (c b) (some j))) ↔
      (c a < c (ancestor t c (c b) (t.parent j))) := by
  rcases le_or_gt (c (some j)) (c b) with hj|hj
  · rw [key_mk hab.le,Sym2.eq_swap (a := some j),key_mk (h j).le] at hk
    have hlow : c a < c (t.parent j) := by
      rcases Prod.Lex.lt_iff.mp hk with h₁|⟨_,h₂⟩
      · exact h₁
      · exact (not_lt.mpr hj h₂).elim
    rw [ancestor_le t hj,ancestor_le t ((h j).le.trans hj)]
    exact iff_of_true (hlow.trans (h j)) hlow
  · rw [ancestor_gt t hj]

variable [Fintype ι] {H : Finset (Sym2 (Option ι))}

private lemma same_side (h : Rising c t) (hab : c a < c b)
    (e : (graph (higher c t.mandatory s(a,b))).Adj u v) :
    (c a < c (ancestor t c (c b) u)) ↔ (c a < c (ancestor t c (c b) v)) := by
  obtain ⟨hm,hk⟩ := mem_filter.mp (adj_iff.mp e).1
  obtain ⟨j,_,he⟩ := mem_image.mp hm
  rw [← he] at hk
  have hp := parent_side h hab j hk
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hp
  · exact hp.symm

private lemma same_side_walk (h : Rising c t) (hab : c a < c b)
    (w : (graph (higher c t.mandatory s(a,b))).Walk u v) :
    (c a < c (ancestor t c (c b) u)) ↔ (c a < c (ancestor t c (c b) v)) := by
  induction w with
  | nil => rfl
  | cons e w ih => exact (same_side h hab e).trans ih

/-- A higher-edge path would put the endpoints on the same side of the lower coordinate. -/
lemma Rising.inactive (h : Rising c t) (hc : Function.Injective c)
    {e : Sym2 (Option ι)} (he : ¬e.IsDiag) : ¬Active c t.mandatory e := by
  obtain ⟨a,b,hab,rfl⟩ := key_exists c e
  have hlt := hab.lt_of_ne (hc.ne (mt Sym2.mk_isDiag_iff.mpr he))
  intro ha
  obtain ⟨w⟩ := active_iff.mp ha
  have hf := same_side_walk h hlt w
  rw [ancestor_le t hab,ancestor_le t (le_refl (c b))] at hf
  exact (lt_irrefl _) (hf.mpr hlt)

lemma mandatory_loopless (t : Tree ι) : Loopless t.mandatory := by
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact fun h => t.parent_label_ne i (Sym2.mk_isDiag_iff.mp h).symm

lemma interval_self (t : Tree ι) (p : ι → ℝ) :
    t.inInterval p (graph t.mandatory) := by
  rw [Tree.inInterval,(mandatory_loopless t).edges]
  exact ⟨Subset.refl _,subset_union_left⟩

lemma mandatory_injective : Function.Injective (Tree.mandatory (ι := ι)) := by
  intro t s h
  have hs := interval_self s (fun _ => 0)
  rw [← h] at hs
  exact (interval_self t _).unique hs

def eligible (c : Option ι → ℝ) (H : Finset (Sym2 (Option ι))) : Finset (Tree ι) :=
  univ.filter (fun t => Rising c t ∧ t.mandatory ⊆ H)

lemma eligible_iff : t ∈ eligible c H ↔ Rising c t ∧ t.mandatory ⊆ H := by
  simp [eligible]

lemma eligible_survive (hc : Function.Injective c) (hh : Loopless H) :
    (eligible c H).image Tree.mandatory ⊆ survivors c H := by
  intro F hf
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hf
  obtain ⟨hr,hs⟩ := eligible_iff.mp ht
  exact survives_iff.mpr ⟨hs,(interval_self t (fun _ => 0)).connected,
    fun _ he => hr.inactive hc (hh _ he)⟩

lemma eligible_le (hc : Function.Injective c) (hh : Loopless H) :
    #(eligible c H) ≤ #(survivors c H) := by
  simpa only [card_image_of_injective _ mandatory_injective] using
    card_le_card (eligible_survive hc hh)

end
end MayerRatios.Nbc
