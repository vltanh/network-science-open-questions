module

public import CliqueSubdivisions.ArmsChain

@[expose] public section

namespace CliqueSubdivisions.Pivot.Moment

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Arms

variable {I Ω : Type} {τ p : I → I} {i j : I}

section

variable [Fintype I]

/-- Slots at the ends of successive edges before the first fixed point of the seam. -/
def visited (p τ : I → I) (i : I) := univ.filter fun x => ∃ n, Chain p τ n i x

def extent (p τ : I → I) (i : I) : ℝ := (visited p τ i).card

lemma extent_nonneg (p τ : I → I) (i : I) : 0 ≤ extent p τ i := Nat.cast_nonneg _

lemma stop (h : τ (p i) = p i) : extent p τ i ≤ 1 := by
  have hs : visited p τ i ⊆ {p i} := by
    intro x hx
    obtain ⟨_,n,hn⟩ := mem_filter.mp hx
    cases hn with
    | edge => exact mem_singleton_self _
    | cons he _ => exact (he h).elim
  unfold extent
  exact_mod_cast (card_le_card hs).trans_eq (card_singleton _)

lemma step (p τ : I → I) (i : I) :
    extent p τ i ≤ 1 + extent p τ (τ (p i)) := by
  have hs : visited p τ i ⊆ insert (p i) (visited p τ (τ (p i))) := by
    intro x hx
    obtain ⟨_,n,hn⟩ := mem_filter.mp hx
    cases hn with
    | edge => exact mem_insert_self _ _
    | cons _ ht => exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,_,ht⟩)
  rw [add_comm]
  unfold extent
  exact_mod_cast (card_le_card hs).trans (card_insert_le _ _)

end

variable [DecidableEq I] {H : Finset Ω} {R B : Finset I} {P : Ω → I → I} {A : ℝ}

/-- On reaching the current slot, the other unmatched slots are closed under the seam.
The same set of terminal slots survives every continuation. -/
structure State (P : Ω → I → I) (τ : I → I) (H : Finset Ω) (R B : Finset I)
    (i : I) (A : ℝ) : Prop where
  law : Law P H R
  inv : Function.Involutive τ
  here : i ∈ R
  closed : ∀ j ∈ R.erase i, τ j ∈ R.erase i
  fixed : ∀ j ∈ R.erase i, τ j = j ↔ j ∈ B
  sub : B ⊆ R.erase i
  pos : 0 < B.card
  upper : ((R.erase i).card:ℝ) ≤ A*B.card

lemma State.next (h : State P τ H R B i A) (hj : j ∈ R.erase i) (hn : j ∉ B) :
    State P τ (child P H i j) (rest R i j) B (τ j) A := by
  have hne : τ j ≠ j := mt (h.fixed j hj).mp hn
  have hs : (rest R i j).erase (τ j) ⊆ R.erase i :=
    (erase_subset _ _).trans (erase_subset _ _)
  refine ⟨h.law.child_law h.here hj,h.inv,mem_erase.mpr ⟨hne,h.closed j hj⟩,?_,
    fun k hk => h.fixed k (hs hk),?_,h.pos,(Nat.cast_le.mpr (card_le_card hs)).trans h.upper⟩
  · intro k hk
    obtain ⟨hkt,hkj,hk⟩ := (mem_erase.mp hk).imp_right mem_erase.mp
    exact mem_erase.mpr ⟨h.inv.injective.ne hkj,mem_erase.mpr
      ⟨fun he => hkt ((h.inv k).symm.trans (congrArg τ he)),h.closed k hk⟩⟩
  intro k hk
  refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨fun e => hn (e ▸ hk),h.sub hk⟩⟩
  rintro rfl
  exact hne (((h.fixed _ (h.sub hk)).mpr hk).symm.trans (h.inv j))

lemma State.sum_bound (h : State P τ H R B i A) (Z : Ω → ℝ) {a t c : ℝ}
    (hc : ∀ j ∈ R.erase i, (∑ ω ∈ child P H i j, Z ω) ≤
      (child P H i j).card * (a+t-(if j ∈ B then t else 0)))
    (hu : (R.erase i).card * (a+t) - B.card * t ≤ (R.erase i).card * c) :
    ∑ ω ∈ H, Z ω ≤ H.card*c := by
  have hn : 0 < (R.erase i).card := h.pos.trans_le (card_le_card h.sub)
  rw [← sum_fiberwise_of_maps_to (g := fun ω => P ω i) (t := R.erase i)
    (fun ω hω => mem_erase.mpr ⟨h.law.different ω hω i h.here,h.law.inside ω hω i h.here⟩)]
  refine (sum_le_sum hc).trans ?_
  rw [sum_congr rfl (g := fun j => ((H.card:ℝ)/(R.erase i).card) *
    (a+t-(if j ∈ B then t else 0))) (fun j hj => by rw [h.law.child_card h.here hj]),
    ← mul_sum,sum_sub_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr h.sub,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]

end

end CliqueSubdivisions.Pivot.Moment
