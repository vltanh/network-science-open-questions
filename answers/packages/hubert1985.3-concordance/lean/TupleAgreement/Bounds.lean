module

public import TupleAgreement.Estimate

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TupleAgreement

private theorem normalized {I : Type} [Fintype I] [Nonempty I]
    (H : Finset I) (J R S : I → ℚ) (a b N : ℚ) (ha : 0 < a) (hb : 0 < b) (hn : 0 < N)
    (ht : N * (∑ i ∈ H, J i) = Fintype.card I * a * b) (hr : ∑ i ∈ H, R i = 0)
    (hi : ∀ i ∈ H, J i ≤ min a b ∧ J i * S i = R i ∧ -1 ≤ S i ∧ S i ≤ 1) :
    H.Nonempty ∧ max a b / N - 1 ≤ (∑ i ∈ H, S i) / (#H:ℚ) ∧
    (∑ i ∈ H, S i) / (#H:ℚ) ≤ 1 - max a b / N := by
  have hI : (0:ℚ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hH : H.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty, mul_zero] at ht
    exact (mul_pos (mul_pos hI ha) hb).ne ht
  have hL : (0:ℚ) < #H := by exact_mod_cast card_pos.mpr hH
  have hc : 0 < min a b := lt_min ha hb
  have hprod : min a b * max a b = a * b := by
    rcases le_total a b with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,mul_comm]
  have transfer (s : ℚ) (h : ∑ i ∈ H, J i ≤ min a b * s) :
      (#H:ℚ) * max a b ≤ N * s := by
    apply le_of_mul_le_mul_left _ hc
    have hk : (#H:ℚ) ≤ Fintype.card I := by exact_mod_cast card_le_univ H
    calc
      _ = (#H:ℚ) * (a * b) := by rw [← hprod]; ring
      _ ≤ (Fintype.card I : ℚ) * (a * b) :=
        mul_le_mul_of_nonneg_right hk (mul_pos ha hb).le
      _ = N * ∑ i ∈ H, J i := by rw [ht,mul_assoc]
      _ ≤ N * (min a b * s) := mul_le_mul_of_nonneg_left h hn.le
      _ = _ := by ring
  have plus : (∑ i ∈ H, (J i + R i)) ≤ ∑ i ∈ H, min a b * (1 + S i) := by
    apply sum_le_sum
    intro i h
    obtain ⟨h1,h2,h3,_⟩ := hi i h
    rw [← h2]
    linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 + S i by linarith)]
  have minus : (∑ i ∈ H, (J i - R i)) ≤ ∑ i ∈ H, min a b * (1 - S i) := by
    apply sum_le_sum
    intro i h
    obtain ⟨h1,h2,_,h3⟩ := hi i h
    rw [← h2]
    linarith only [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h3)]
  rw [sum_add_distrib,hr,add_zero,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,
      mul_one] at plus
  rw [sum_sub_distrib,hr,sub_zero,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,
      mul_one] at minus
  refine ⟨hH,?_,?_⟩
  · field_simp
    linarith only [transfer _ plus]
  · field_simp
    linarith only [transfer _ minus]

/-- The permutation mean conditional on a nonempty joint window, `thm:bound`. -/
theorem biasBound {X A B : Type} [Fintype X] {m : ℕ} (hm : 1 ≤ m)
    (hn : m + 2 ≤ Fintype.card X) {u : X → A} {v : X → B} (hu : proper u) (hv : proper v) :
    let H := (univ : Finset (Equiv.Perm X)).filter fun π : Equiv.Perm X => (window m u (v ∘ π) .joint).Nonempty
    let μ := (∑ π ∈ H, index m u (v ∘ π) .joint) / (#H:ℚ)
    let t := (↑(max #(active m u) #(active m v)):ℚ) / Fintype.card (Panel X m)
    H.Nonempty ∧ t - 1 ≤ μ ∧ μ ≤ 1 - t := by
  let H := univ.filter fun π : Equiv.Perm X => (window m u (v ∘ π) .joint).Nonempty
  let J := fun π : Equiv.Perm X => (#(window m u (v ∘ π) .joint):ℚ)
  let R := fun π : Equiv.Perm X => raw m u (v ∘ π)
  have out (π : Equiv.Perm X) (hπ : π ∉ H) : J π = 0 ∧ R π = 0 := by
    have h : ¬ (window m u (v ∘ π) .joint).Nonempty :=
      fun h => hπ (mem_filter.mpr ⟨mem_univ _,h⟩)
    refine ⟨by simp [J, not_nonempty_iff_eq_empty.mp h], ?_⟩
    apply sum_eq_zero
    intro p _
    exact by_contra fun h0 => h ⟨p,(joint _ _ _).2 h0⟩
  have ha := positiveActive hm hn hu
  have hb := positiveActive hm hn hv
  dsimp only
  rw [Nat.cast_max]
  refine normalized H J R _ _ _ _ (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast ha.trans_le (card_le_univ _)) ?_ ?_ ?_
  · rw [sum_subset (subset_univ H) (fun π _ h => (out π h).1)]
    exact meanSupport m u v
  · rw [sum_subset (subset_univ H) (fun π _ h => (out π h).2)]
    exact centered m u v
  intro π h
  have hp := (mem_filter.mp h).2
  have hJ : 0 < J π := by unfold J; exact_mod_cast card_pos.mpr hp
  refine ⟨le_min ?_ ?_, mul_div_cancel₀ _ hJ.ne', (conditional m u (v ∘ π) .joint hp).2⟩
  · unfold J
    exact_mod_cast (card_le_card inter_subset_left :
       #(active m u ∩ active m (v ∘ π)) ≤ #(active m u))
  · unfold J
    rw [← invariant m v π]
    exact_mod_cast (card_le_card inter_subset_right :
       #(active m u ∩ active m (v ∘ π)) ≤ #(active m (v ∘ π)))

end TupleAgreement
