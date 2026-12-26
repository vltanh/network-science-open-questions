module

public import RamseyScan.Bounds
public import RamseyScan.Witness

public section

namespace RamseyScan

open Finset

theorem clock_injective {α : Type} [Fintype α] (ω : Sample α) :
    Function.Injective (clock ω) := by
  intro u v he
  have recover (z : α) : clock ω z % stride α = ((Fintype.equivFin α) (ω.2.2 z)).val := by
    have h : ((Fintype.equivFin α) (ω.2.2 z)).val < stride α :=
      ((Fintype.equivFin α) (ω.2.2 z)).isLt.trans (Nat.lt_succ_self _)
    rw [clock,add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]
  exact ω.2.2.injective ((Fintype.equivFin α).injective
    (Fin.ext (by rw [← recover,← recover,he])))

theorem Regular.permanent {n k a L₀ L r : ℕ} {ω : Sample (Pair n)}
    (h : Regular k a L₀ L r ω) :
    Permanent (target n k a) (clock ω) (2 * stride (Pair n)) := by
  intro i F hF
  have hp := h.1 _ _ hF
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #(F.filter fun v =>
    2 * stride (Pair n) ≤ clock ω v) by omega)
  exact ⟨v,mem_filter.mp hv⟩

theorem markWeight_pos {α : Type} [Fintype α] (p e l : ℝ)
    (hp : 0 < p) (hp' : p < 1) (he : 0 < e) (hl : 0 < l) (hs : e+l < 1)
    (ω : Sample α) : 0 < markWeight p e l ω := by
  apply mul_pos
  · apply prod_pos
    intro v _
    split
    · exact hp
    · exact sub_pos.mpr hp'
  · apply prod_pos
    intro v _
    split
    · exact he
    split
    · exact hl
    · linarith

theorem positive_count {n k a h L₀ L r : ℕ} (ω : Sample (Pair n)) (hh : 2 ≤ h)
    (bad : ¬ Avoids n k a) :
    0 < count k a h L₀ L r ω := by
  classical
  unfold count
  split
  next he =>
    unfold Avoids at bad
    push Not at bad
    obtain ⟨c,hc⟩ := bad (scan (target n k a) ω.1 (clock ω) (2 * stride (Pair n)))
    obtain ⟨w,hw⟩ := witness _ _ _ (stride (Pair n)) _ _ c
      (clock_injective ω) (by omega) hh he.permanent hc
    exact card_pos.mpr ⟨(c,w),mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  next => exact Nat.one_pos

theorem finite_bound (n k a h L₀ L r : ℕ) (p e l : ℝ)
    (hh : 2 ≤ h) (hp : 0 < p) (hp' : p < 1)
    (he : 0 < e) (hl : 0 < l) (hs : e+l < 1)
    (ha : average n k a h L₀ L r p e l < 1) :
    Avoids n k a := by
  have positive (ω : Sample (Pair n)) := markWeight_pos p e l hp hp' he hl hs ω
  have nonempty : (univ : Finset (Sample (Pair n))).Nonempty :=
    ⟨⟨fun _ => false,fun _ => 0,Equiv.refl _⟩,mem_univ _⟩
  have pos := sum_pos (fun ω _ => positive ω) nonempty
  rw [average,div_lt_iff₀ pos,one_mul] at ha
  by_contra bad
  apply ha.not_ge
  apply sum_le_sum
  intro ω _
  apply le_mul_of_one_le_right (positive ω).le
  exact_mod_cast positive_count (L₀ := L₀) (L := L) (r := r) ω hh bad

/-- Restricting an avoiding colouring along the natural initial segment. -/
theorem Avoids.restrict {n m k a : ℕ} (h : Avoids m k a) (le : n ≤ m) :
    Avoids n k a := by
  obtain ⟨x,hx⟩ := h
  let f := Fin.castLEEmb le
  let lift (e : Pair n) : Pair m :=
    ⟨e.val.map f,mem_powersetCard.mpr
      ⟨subset_univ _,(card_map f).trans (mem_powersetCard.mp e.property).2⟩⟩
  refine ⟨fun v => x (lift v),?_⟩
  intro i F hF hm
  obtain ⟨U,hU,rfl⟩ := mem_image.mp hF
  have hsize := (mem_powersetCard.mp hU).2
  apply hx i (pairs (U.map f)) (mem_image.mpr ⟨U.map f,
    mem_powersetCard.mpr ⟨subset_univ _,(card_map f).trans hsize⟩,rfl⟩)
  intro v hv
  obtain ⟨V,hV,he⟩ := subset_map_iff.mp (mem_filter.mp hv).2
  have h2 : #V = 2 := by
    rw [← card_map f,← he]
    exact (mem_powersetCard.mp v.property).2
  let e : Pair n := ⟨V,mem_powersetCard.mpr ⟨subset_univ _,h2⟩⟩
  have hev : v = lift e := Subtype.ext he
  rw [hev]
  exact hm e (mem_filter.mpr ⟨mem_univ _,hV⟩)

end RamseyScan
