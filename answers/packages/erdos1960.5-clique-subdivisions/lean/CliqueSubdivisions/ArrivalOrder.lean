module

public import CliqueSubdivisions.Tagged
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

namespace CliqueSubdivisions.Arrival.Transfer

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

variable {Ω : Type} {n m : ℕ}

/-- Sorting by the number of missed observations realizes a nested family
as prefixes of one edge ordering. -/
lemma nested_order (S : Fin (m+1) → EdgeSet n) (hS : Monotone S) :
    ∃ σ : Ordering n, ∀ i, reveal σ (S i).card = S i := by
  let rank (e : Fin (n.choose 2)) := (univ.filter fun i => e ∉ S i).card
  have hr (i : Fin (m+1)) (e : Fin (n.choose 2)) : rank e ≤ i.val ↔ e ∈ S i := by
    constructor
    · intro he
      by_contra hn
      have hl : (Iic i).card ≤ rank e := by
        apply card_le_card
        intro j hj
        exact mem_filter.mpr ⟨mem_univ _,fun h => hn (hS (mem_Iic.mp hj) h)⟩
      rw [Fin.card_Iic] at hl
      omega
    intro he
    rw [← Fin.card_Iio]
    apply card_le_card
    intro j hj
    exact mem_Iio.mpr (lt_of_not_ge fun h => (mem_filter.mp hj).2 (hS h he))
  let σ := Tuple.sort rank
  have hσ : Monotone (rank ∘ σ) := Tuple.monotone_sort rank
  refine ⟨σ,fun i => ?_⟩
  have he : (univ.filter fun j => (rank ∘ σ) j ≤ i.val).image σ = S i := by
    ext e
    obtain ⟨j,rfl⟩ := σ.surjective e
    simp only [mem_image,mem_filter,mem_univ,true_and,σ.injective.eq_iff,exists_eq_right,
      Function.comp_apply,hr]
  rw [reveal,← he,card_image_of_injective _ σ.injective]
  apply congrArg (image σ)
  exact filter_congr fun j _ => Tuple.lt_card_le_iff_apply_le_of_monotone hσ

def coupled (w : Ω → ℝ) (x : Tags Ω n × Ordering n) := tagWeight w x.1 * uniformOrder x.2

lemma nonneg {w : Ω → ℝ} (hp : ∀ a, 0 ≤ w a) (x : Tags Ω n × Ordering n) : 0 ≤ coupled w x :=
  mul_nonneg (prod_nonneg fun _ _ => hp _) (uniform_nonneg _)

private def move (Ω : Type) (π : Ordering n) : Equiv.Perm (Tags Ω n) :=
  π.arrowCongr (Equiv.refl Ω)

private lemma seen_move (cut : Fin (m+1) → Ω → Prop) (π : Ordering n) (x : Tags Ω n) :
    seen cut (move Ω π x) = fun i => (seen cut x i).image π := by
  funext i
  ext e
  obtain ⟨j,rfl⟩ := π.surjective e
  simp only [seen,mem_filter,mem_univ,true_and,mem_image,π.injective.eq_iff,exists_eq_right]
  change cut i (x (π.symm (π j))) ↔ cut i (x j)
  rw [π.symm_apply_apply]

variable [Fintype Ω]

lemma marginal_order (w : Ω → ℝ) (hw : ∑ a, w a = 1) (E : Ordering n → Prop) :
    prob (coupled w) (fun x => E x.2) = prob uniformOrder E := by
  rw [prob,Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro π _
  by_cases h : E π
  · simp only [h,ite_true,coupled,← sum_mul,tag_sum _ _ hw,one_mul]
  simp [h]

lemma marginal_tags (w : Ω → ℝ) (E : Tags Ω n → Prop) :
    prob (coupled w) (fun x => E x.1) = prob (tagWeight w) E := by
  rw [prob,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  by_cases h : E x
  · simp only [h,ite_true,coupled,← mul_sum,uniform_sum,mul_one]
  simp [h]

private lemma permute_tags (w : Ω → ℝ) (cut : Fin (m+1) → Ω → Prop)
    (E : (Fin (m+1) → EdgeSet n) → Prop) (π : Ordering n) :
    prob (tagWeight w) (fun x => E (fun i => (seen cut x i).image π)) =
      prob (tagWeight w) (fun x => E (seen cut x)) := by
  apply Fintype.sum_equiv (move Ω π)
  intro x
  have hw : tagWeight w (move Ω π x) = tagWeight w x := π.symm.prod_comp (fun e => w (x e))
  simp only [seen_move,hw]

lemma joint (w : Ω → ℝ) (cut : Fin (m+1) → Ω → Prop)
    (hc : ∀ i j, i ≤ j → ∀ a, cut i a → cut j a)
    (E : (Fin (m+1) → EdgeSet n) → Prop) :
    prob (coupled w) (fun x => E (fun i => reveal x.2 (seen cut x.1 i).card)) =
      prob (tagWeight w) (fun x => E (seen cut x)) := by
  symm
  calc
    _ = ∑ π : Ordering n, uniformOrder π *
        prob (tagWeight w) (fun x => E (fun i => (seen cut x i).image π)) := by
      simp_rw [permute_tags]
      rw [← sum_mul,uniform_sum,one_mul]
    _ = _ := by
      unfold prob
      simp_rw [mul_sum]
      rw [sum_comm,Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      have hs : Monotone (seen cut x) := by
        intro i j hij e he
        exact mem_filter.mpr ⟨mem_univ _,hc i j hij _ (mem_filter.mp he).2⟩
      obtain ⟨σ,hσ⟩ := nested_order _ hs
      apply Fintype.sum_equiv (Equiv.mulRight σ)
      intro π
      change uniformOrder π * (if E (fun i => (seen cut x i).image π) then tagWeight w x else 0) =
        if E (fun i => reveal (π*σ) (seen cut x i).card)
          then tagWeight w x * uniformOrder (π*σ) else 0
      simp only [reveal_mul,hσ,uniformOrder,mul_ite,mul_zero,mul_comm]

end

end CliqueSubdivisions.Arrival.Transfer
