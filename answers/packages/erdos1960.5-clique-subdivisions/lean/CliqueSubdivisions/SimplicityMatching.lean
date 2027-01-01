module

public import CliqueSubdivisions.Defs

@[expose] public section

namespace CliqueSubdivisions.Simplicity

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {m : ℕ}

abbrev Slot (m : ℕ) := Fin m × Bool
abbrev Shuffle (m : ℕ) := Equiv.Perm (Slot m)

def slots (m : ℕ) : ℝ := Fintype.card (Slot m)

lemma slots_eq (m : ℕ) : slots m = 2 * m := by
  simp [slots, Slot, Fintype.card_prod, mul_comm]

def turn (i : Slot m) : Slot m := (i.1, !i.2)

@[simp] lemma turn_turn (i : Slot m) : turn (turn i) = i := by simp [turn]

lemma turn_ne (i : Slot m) : turn i ≠ i := by
  rintro h
  have hi := congrArg Prod.snd h
  simp [turn] at hi

/-- The mate of each half-edge in the pairing read off a uniform shuffle. -/
def mate (π : Shuffle m) (i : Slot m) := π.symm (turn (π i))

@[simp] lemma mate_mate (π : Shuffle m) (i : Slot m) : mate π (mate π i) = i := by
  simp [mate]

lemma mate_ne (π : Shuffle m) (i : Slot m) : mate π i ≠ i := by
  intro h
  exact turn_ne (π i) (by simpa [mate] using congrArg π h)

lemma mate_inj (π : Shuffle m) : Function.Injective (mate π) :=
  Function.LeftInverse.injective (g := mate π) (mate_mate π)

def avg (f : Shuffle m → ℝ) := (∑ π, f π) / Fintype.card (Shuffle m)

def bit (P : Prop) : ℝ := if P then 1 else 0

@[simp] lemma bit_yes {P : Prop} (h : P) : bit P = 1 := ite_eq_left h
@[simp] lemma bit_no {P : Prop} (h : ¬ P) : bit P = 0 := ite_eq_right h

lemma bit_nonneg (P : Prop) : 0 ≤ bit P := by unfold bit; split <;> norm_num

lemma bit_one (P : Prop) : bit P ≤ 1 := by unfold bit; split <;> norm_num

lemma bit_mono {P Q : Prop} (h : P → Q) : bit P ≤ bit Q := by
  by_cases hp : P
  · rw [bit_yes hp, bit_yes (h hp)]
  rw [bit_no hp]
  exact bit_nonneg _

lemma avg_mono {f g : Shuffle m → ℝ} (h : ∀ π, f π ≤ g π) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun π _ => h π) (by positivity)

lemma avg_const (r : ℝ) : avg (m := m) (fun _ => r) = r := by
  have hc : (Fintype.card (Shuffle m) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Shuffle m)).ne'
  simp [avg, mul_div_cancel_left₀ _ hc]

lemma avg_add (f g : Shuffle m → ℝ) : avg (fun π => f π + g π) = avg f + avg g := by
  simp only [avg, sum_add_distrib, add_div]

lemma avg_sub (f g : Shuffle m → ℝ) : avg (fun π => f π - g π) = avg f - avg g := by
  simp only [avg, sum_sub_distrib, sub_div]

lemma avg_mul (r : ℝ) (f : Shuffle m → ℝ) : avg (fun π => r * f π) = r * avg f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

lemma avg_sum {ι : Type} (s : Finset ι) (f : ι → Shuffle m → ℝ) :
    avg (fun π => ∑ i ∈ s, f i π) = ∑ i ∈ s, avg (f i) := by
  unfold avg
  rw [sum_comm]
  simp only [div_eq_mul_inv, sum_mul]

lemma avg_bit_nonneg (P : Shuffle m → Prop) : 0 ≤ avg (fun π => bit (P π)) :=
  (avg_const 0).symm.le.trans (avg_mono fun _ => bit_nonneg _)

lemma avg_bit_one (P : Shuffle m → Prop) : avg (fun π => bit (P π)) ≤ 1 :=
  (avg_mono (g := fun _ => 1) fun _ => bit_one _).trans_eq (avg_const 1)

private lemma avg_swap (f : Shuffle m → ℝ) (j k : Slot m) :
    avg (fun π => f (π * Equiv.swap j k)) = avg f := by
  unfold avg
  apply congrArg (· / _)
  exact Fintype.sum_equiv (Equiv.mulRight (Equiv.swap j k)) _ _ fun _ => rfl

private lemma mate_swap (π : Shuffle m) (i j k l : Slot m) :
    mate (π * Equiv.swap j k) i = l ↔ mate π (Equiv.swap j k i) = Equiv.swap j k l := by
  change (Equiv.swap j k).symm (π.symm (turn (π (Equiv.swap j k i)))) = l ↔ _
  rw [Equiv.symm_apply_eq]
  rfl

private lemma same_one (i j k : Slot m) (hj : j ≠ i) (hk : k ≠ i) :
    avg (fun π => bit (mate π i = j)) = avg (fun π => bit (mate π i = k)) := by
  rw [← avg_swap (fun π => bit (mate π i = j)) j k]
  simp only [mate_swap, Equiv.swap_apply_of_ne_of_ne hj.symm hk.symm, Equiv.swap_apply_left]

lemma single_bound (hN : 64 ≤ slots m) (i j : Slot m) :
    avg (fun π => bit (mate π i = j)) ≤ 1 / (slots m - 1) := by
  have hn : 0 < slots m - 1 := by linarith
  by_cases hij : j = i
  · subst j
    simp only [bit_no (mate_ne _ _), avg_const]
    positivity
  let B := univ.erase i
  have hc : (B.card : ℝ) = slots m - 1 := by
    have h : 1 ≤ Fintype.card (Slot m) := Fintype.card_pos_iff.mpr ⟨i⟩
    unfold B slots
    rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub h, Nat.cast_one]
  rw [le_div_iff₀ hn, mul_comm, ← hc, ← nsmul_eq_mul, ← sum_const]
  refine le_trans (le_of_eq (sum_congr rfl fun k hk => same_one i j k hij
    (mem_erase.mp hk).1)) ?_
  rw [← avg_sum]
  refine (avg_mono (g := fun _ => 1) ?_).trans_eq (avg_const 1)
  intro π
  rw [sum_eq_single (mate π i)]
  · exact bit_one _
  · intro k _ hk; exact bit_no hk.symm
  · intro hnB; exact (mate_ne π i (by simpa [B] using hnB)).elim

private lemma same_two {i j k : Slot m} {l t : Slot m}
    (hli : l ≠ i) (hlj : l ≠ j) (hlk : l ≠ k)
    (hti : t ≠ i) (htj : t ≠ j) (htk : t ≠ k) :
    avg (fun π => bit (mate π i = j ∧ mate π k = l)) =
    avg (fun π => bit (mate π i = j ∧ mate π k = t)) := by
  rw [← avg_swap (fun π => bit (mate π i = j ∧ mate π k = l)) l t]
  simp only [mate_swap, Equiv.swap_apply_of_ne_of_ne hli.symm hti.symm,
    Equiv.swap_apply_of_ne_of_ne hlj.symm htj.symm,
    Equiv.swap_apply_of_ne_of_ne hlk.symm htk.symm, Equiv.swap_apply_left]

lemma double_bound (hN : 64 ≤ slots m) (i k j l : Slot m) (hik : i ≠ k) (hjk : j ≠ k) :
    avg (fun π => bit (mate π i = j ∧ mate π k = l)) ≤ 1 / (slots m - 1) / (slots m - 3) := by
  have hn : 0 < slots m - 3 := by linarith
  have hn' : 0 < slots m - 1 := by linarith
  by_cases h : ∃ π, mate π i = j ∧ mate π k = l
  · obtain ⟨ρ,rfl,rfl⟩ := h
    have hji := mate_ne ρ i
    have hli : mate ρ k ≠ i := fun he => hjk (by rw [← he, mate_mate])
    have hlj : mate ρ k ≠ mate ρ i := fun he => hik ((mate_inj ρ he).symm)
    have hlk := mate_ne ρ k
    let B := ((univ.erase i).erase (mate ρ i)).erase k
    have hcard : 3 ≤ Fintype.card (Slot m) := by
      unfold slots at hN
      exact_mod_cast (show (3:ℝ) ≤ Fintype.card (Slot m) by linarith)
    have hc : (B.card : ℝ) = slots m - 3 := by
      unfold B slots
      rw [card_erase_of_mem (by simp [hik.symm, hjk.symm]),
        card_erase_of_mem (by simp [hji]), card_erase_of_mem (mem_univ _), card_univ,
        Nat.sub_sub, Nat.sub_sub, Nat.cast_sub hcard]
      norm_num
    rw [le_div_iff₀ hn, mul_comm, ← hc, ← nsmul_eq_mul, ← sum_const]
    refine le_trans (le_of_eq (sum_congr rfl fun t ht => same_two hli hlj hlk
      (mem_erase.mp (mem_erase.mp (mem_erase.mp ht).2).2).1
      (mem_erase.mp (mem_erase.mp ht).2).1 (mem_erase.mp ht).1)) ?_
    rw [← avg_sum]
    refine le_trans (avg_mono ?_) (single_bound hN i (mate ρ i))
    intro π
    unfold bit
    by_cases he : mate π i = mate ρ i
    · simp only [he, true_and, ite_true, sum_ite_eq]
      split <;> norm_num
    simp [he]
  have h' (π : Shuffle m) : ¬ (mate π i = j ∧ mate π k = l) := fun he => h ⟨π,he⟩
  simp only [bit_no (h' _), avg_const]
  positivity

end

end CliqueSubdivisions.Simplicity
