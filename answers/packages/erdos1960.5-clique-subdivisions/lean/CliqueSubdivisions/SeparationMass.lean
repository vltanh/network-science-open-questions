module

public import CliqueSubdivisions.SeparationWalk

@[expose] public section

namespace CliqueSubdivisions.Separation

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Arms Simplicity

variable {s m : ℕ} {v : Word s m}

lemma cover_mass {α β : Type} (H : Finset α) (T : Finset β) (E : α → Prop)
    (F : β → α → Prop) (h : ∀ ω ∈ H, E ω → ∃ i ∈ T, F i ω) :
    mass H E ≤ ∑ i ∈ T, mass H (F i) := by
  unfold mass
  rw [← Nat.cast_sum]
  apply Nat.cast_le.mpr
  refine (card_le_card (t := T.biUnion fun i => H.filter (F i)) ?_).trans card_biUnion_le
  intro ω hω
  obtain ⟨hω,hE⟩ := (@mem_filter α _ (fun _ => Classical.propDecidable _) _ _).mp hω
  obtain ⟨i,hi,hF⟩ := h ω hω hE
  exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hω,hF⟩⟩

lemma onward_card (v : Word s m) (R : Finset (Slot m)) (i j : Slot m) :
    ((onward v R i j).card:ℝ) ≤ (freq v (v j):ℝ) - 1 := by
  let A := univ.filter fun k => v k = v j
  have hj : j ∈ A := by simp [A]
  have hs : onward v R i j ⊆ A.erase j := by
    intro k hk
    obtain ⟨hk,he⟩ := mem_filter.mp hk
    exact mem_erase.mpr ⟨(rest_iff.mp hk).1,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have h : (onward v R i j).card + 1 ≤ freq v (v j) :=
    (Nat.succ_le_succ (card_le_card hs)).trans_eq (card_erase_add_one hj)
  exact le_sub_iff_add_le.mpr (by exact_mod_cast h)

lemma excess_slots (v : Word s m) :
    (∑ j, ((freq v (v j):ℝ)-2)) = excess v := by
  rw [← sum_fiberwise univ v]
  apply sum_congr rfl
  intro i _
  rw [sum_congr rfl (g := fun _ => (freq v i:ℝ)-2)
    (fun j hj => by rw [(mem_filter.mp hj).2]),sum_const,nsmul_eq_mul]
  rfl

lemma excess_nonneg (hd : ∀ x, 2 ≤ freq v x) : 0 ≤ excess v := by
  rw [← excess_slots]
  exact sum_nonneg fun _ _ => sub_nonneg.mpr (by exact_mod_cast hd _)

lemma onward_sum (hd : ∀ x, 2 ≤ freq v x) (R : Finset (Slot m)) (i : Slot m) :
    (∑ j ∈ R.erase i, ((onward v R i j).card:ℝ)) ≤ (R.erase i).card + excess v := by
  calc
    _ ≤ ∑ j ∈ R.erase i, ((1:ℝ) + ((freq v (v j):ℝ)-2)) := by
      exact sum_le_sum fun j _ => (onward_card v R i j).trans_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← excess_slots]
      exact add_le_add_right (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => sub_nonneg.mpr (by exact_mod_cast hd _))) _

lemma follow_mass (hd : ∀ x, 2 ≤ freq v x) {y : Fin s} {D : ℕ} (hy : freq v y ≤ D)
    {L : ℝ} (hl : 0 < L) (t : ℕ) {H : Finset (Shuffle m)} {R : Finset (Slot m)}
    (h : Law mate H R) {i : Slot m} (hi : i ∈ R) (hR : L + 2*t ≤ (R.card:ℝ)-1) :
    mass H (fun π => follow v π y t R i) ≤
      H.card * ((D:ℝ)/L * (1 + excess v / L)^t) := by
  induction t generalizing H R i with
  | zero =>
    have he : ((R.erase i).card:ℝ) + 1 = R.card := by exact_mod_cast card_erase_add_one hi
    have hc : L ≤ ((R.erase i).card:ℝ) := by simpa [← he] using hR
    have hn : 0 < (R.erase i).card := Nat.cast_pos.mp (hl.trans_le hc)
    rw [pow_zero,mul_one]
    refine h.bound hi hn _ (fun j => bit (v j = y)) ?_ ?_
    · intro j hj
      by_cases h' : v j = y
      · rw [bit_yes h',mul_one]
        exact mass_le _ _
      rw [bit_no h',mul_zero]
      refine le_of_eq (mass_zero ?_)
      intro π hπ
      rw [follow,(child_iff.mp hπ).2]
      exact h'
    have hc' : ((R.erase i).filter (fun j => v j = y)).card ≤ freq v y :=
      card_le_card (filter_subset_filter _ (subset_univ _))
    rw [show (∑ j ∈ R.erase i, bit (v j = y)) =
      (∑ j ∈ R.erase i, if v j = y then (1:ℝ) else 0) by
        apply sum_congr rfl
        intro j _
        by_cases hj : v j = y <;> simp [bit,hj],sum_boole]
    refine (Nat.cast_le.mpr (hc'.trans hy)).trans ?_
    rw [← mul_div_assoc,le_div_iff₀ hl]
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
  | succ t ih =>
    let B := (D:ℝ)/L * (1 + excess v / L)^t
    have hp := excess_nonneg hd
    have hB : 0 ≤ B := by unfold B; positivity
    have he : ((R.erase i).card:ℝ) + 1 = R.card := by exact_mod_cast card_erase_add_one hi
    have hc : L ≤ ((R.erase i).card:ℝ) := by
      push_cast at hR
      linarith only [hR,he,Nat.cast_nonneg (α := ℝ) t]
    have hn : 0 < (R.erase i).card := Nat.cast_pos.mp (hl.trans_le hc)
    refine h.bound hi hn _ (fun j => ((onward v R i j).card:ℝ) * B) ?_ ?_
    · intro j hj
      let E (k : Slot m) := fun π => follow v π y t (rest R i j) k
      refine (cover_mass _ (onward v R i j) _ E ?_).trans ?_
      · intro π hπ hπ'
        rw [follow,(child_iff.mp hπ).2] at hπ'
        exact hπ'
      have hor : L + 2*t ≤ ((rest R i j).card:ℝ)-1 := by
        have hrc : ((rest R i j).card:ℝ) + 2 = R.card := by exact_mod_cast rest_card hi hj
        push_cast at hR
        linarith only [hR,hrc]
      calc
        _ ≤ ∑ _ ∈ onward v R i j, ((child mate H i j).card:ℝ) * B := by
          exact sum_le_sum fun k hk => ih (h.child_law hi hj) (mem_filter.mp hk).1 hor
        _ = _ := by rw [sum_const,nsmul_eq_mul,mul_left_comm]
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right (onward_sum hd R i) hB).trans ?_
    have hq : excess v ≤ ((R.erase i).card:ℝ) * (excess v / L) := by
      rw [← mul_div_assoc,le_div_iff₀ hl]
      exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right hc hp)
    calc
      _ ≤ ((R.erase i).card + ((R.erase i).card:ℝ) * (excess v / L)) * B :=
        mul_le_mul_of_nonneg_right (add_le_add_right hq _) hB
      _ = _ := by unfold B; rw [pow_succ]; ring

end

end CliqueSubdivisions.Separation
