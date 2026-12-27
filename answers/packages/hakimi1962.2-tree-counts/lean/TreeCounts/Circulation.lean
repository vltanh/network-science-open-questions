module

public import TreeCounts.Bounds
public import Mathlib.Data.Fintype.Prod

@[expose] public section

open Finset
open scoped Classical

namespace TreeCounts

variable {W : Type*} [Fintype W] {F B : W → W → ℝ}

def Conserved (F : W → W → ℝ) : Prop := ∀ i, ∑ j, F i j = ∑ j, F j i

lemma potential (h : Conserved F) (q : W → ℝ) :
    (∑ i, ∑ j, F i j * (q i - q j)) = 0 := by
  simp only [mul_sub,sum_sub_distrib]
  rw [sub_eq_zero, sum_comm (f := fun i j => F i j * q j)]
  simp only [← sum_mul,h _]

lemma cycle_states (h : Conserved F) (hf : ∀ i j, 0 ≤ F i j) (hb : ∀ i j, 0 ≤ B i j)
    {a b : W} (he : (∑ i, ∑ j, B i j) < F a b) :
    ∃ S : Finset W, S.Nonempty ∧ ∀ i ∈ S, ∃ j ∈ S, B i j < F i j := by
  let R (i j : W) := B i j < F i j
  let P (i : W) := Relation.ReflTransGen R i a
  have h0 : P a := .refl
  have hab : R a b := by
    exact ((single_le_sum (f := B a) (fun _ _ => hb _ _) (mem_univ b)).trans
      (single_le_sum (f := fun i => ∑ j, B i j)
        (fun i _ => sum_nonneg fun _ _ => hb _ _) (mem_univ a))).trans_lt he
  have h1 : P b := by
    by_contra hc
    let q (i : W) : ℝ := if P i then 1 else 0
    let D (i j : W) := B i j + F i j * (q i - q j)
    have hd (i j : W) : 0 ≤ D i j := by
      have hr : P j → ¬P i → F i j ≤ B i j := by
        intro hj hi
        exact le_of_not_gt fun hh => hi (Relation.ReflTransGen.head hh hj)
      by_cases hi : P i <;> by_cases hj : P j <;>
        simp [D,q,hi,hj] <;> first | linarith [hf i j,hb i j] | linarith [hr hj hi]
    have ht := (single_le_sum (f := D a) (fun _ _ => hd _ _) (mem_univ b)).trans
      (single_le_sum (f := fun i => ∑ j, D i j)
        (fun i _ => sum_nonneg fun _ _ => hd _ _) (mem_univ a))
    unfold D at ht
    simp only [sum_add_distrib,potential h q,add_zero] at ht
    simp only [q, h0, hc,↓reduceIte] at ht
    linarith [hb a b]
  refine ⟨univ.filter P,⟨a,mem_filter.mpr ⟨mem_univ _,h0⟩⟩,?_⟩
  intro i hi
  have hp : P i := (mem_filter.mp hi).2
  rcases Relation.ReflTransGen.cases_head hp with rfl|⟨j,hij,hj⟩
  · exact ⟨b,mem_filter.mpr ⟨mem_univ _,h1⟩,hab⟩
  exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,hij⟩

/-- An induced digraph with no sink contains a nonempty
zero-one subcirculation using only edges above their cutoffs. -/
lemma circulation (hw : ∃ S : Finset W, S.Nonempty ∧ ∀ i ∈ S, ∃ j ∈ S, B i j < F i j) :
    ∃ H : W → W → ℝ, Conserved H ∧ (∀ i j, H i j = 0 ∨ (H i j = 1 ∧ B i j < F i j)) ∧
      ∃ i j, H i j = 1 := by
  obtain ⟨S,hs,hr⟩ := hw
  let good (T : Finset W) := T.Nonempty ∧ ∀ i ∈ T, ∃ j ∈ T, B i j < F i j
  let L := (univ : Finset W).powerset.filter good
  have mem (T : Finset W) : T ∈ L ↔ good T := by simp [L]
  obtain ⟨T,hm,hmin⟩ := exists_min_image L card ⟨S,(mem S).mpr ⟨hs,hr⟩⟩
  obtain ⟨hn,hg⟩ := (mem T).mp hm
  have hw (i : W) : ∃ j, i ∈ T → j ∈ T ∧ B i j < F i j := by
    by_cases hi : i ∈ T
    · obtain ⟨j,hj,hij⟩ := hg i hi
      exact ⟨j,fun _ => ⟨hj,hij⟩⟩
    exact ⟨i,fun h => (hi h).elim⟩
  choose f hF using hw
  have hi : T.image f ⊆ T := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (hF i hi).1
  have him : T.image f = T := by
    apply eq_of_subset_of_card_le hi
    apply hmin
    refine (mem _).mpr ⟨hn.image f,?_⟩
    intro i hi'
    exact ⟨f i,mem_image_of_mem _ (hi hi'), (hF i (hi hi')).2⟩
  have hinj := card_image_iff.mp (congrArg card him)
  let H (i j : W) : ℝ := if i ∈ T then (if f i = j then 1 else 0) else 0
  refine ⟨H,?_,?_,?_⟩
  · intro i
    have hr' : (∑ j, H j i) = if i ∈ T then 1 else 0 := by
      simp only [H,sum_ite_mem,univ_inter]
      rw [← sum_image (f := fun j => if j = i then (1:ℝ) else 0) hinj,him]
      simp
    rw [hr']
    by_cases h : i ∈ T <;> simp [H,h]
  · intro i j
    by_cases hi : i ∈ T
    · by_cases hj : f i = j
      · subst j
        exact .inr ⟨by simp [H,hi], (hF i hi).2⟩
      simp [H,hi,hj]
    simp [H,hi]
  obtain ⟨i,hi⟩ := hn
  exact ⟨i,f i,by simp [H,hi]⟩

end TreeCounts
