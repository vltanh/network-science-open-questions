module

public import CliqueSubdivisions.Routing

/-! A coefficient ratio from a degree increment at a single labelled vertex. -/

@[expose] public section

namespace CliqueSubdivisions

open Finset
open scoped BigOperators Classical

noncomputable section

variable {s R : ℕ}


private def change (R : ℕ) (i : Fin s) :
    (Fin s → Fin (R+2)) ≃ (Fin s → Fin (R+2)) :=
  Equiv.piCongrRight (fun j : Fin s => if j = i then Equiv.swap 0 1 else Equiv.refl _)

private theorem change_here (x : Fin s → Fin (R+2)) (i : Fin s) :
    change R i x i = Equiv.swap 0 1 (x i) := by
  simp [change,Equiv.piCongrRight_apply,Pi.map]

private theorem change_away (x : Fin s → Fin (R+2)) {i j : Fin s} (h : j ≠ i) :
    change R i x j = x j := by
  simp [change,Equiv.piCongrRight_apply,Pi.map,h]

private def term (v : ℕ) (x : Fin s → Fin (R+2)) : ℝ :=
  if (∑ i, (x i).val) = v then ∏ i, coeff (x i).val else 0

private theorem positive_product (x : Fin s → Fin (R+2)) :
    0 ≤ ∏ i, coeff (x i).val := by
  apply prod_nonneg
  intro i _
  unfold coeff
  positivity

private theorem change_factor (v : ℕ) (x : Fin s → Fin (R+2)) (i : Fin s) :
    (if x i = 0 then (1 : ℝ) else 0) * term v x =
      3 * ((if change R i x i = 1 then (1 : ℝ) else 0) * term (v+1) (change R i x)) := by
  have he : change R i x i = 1 ↔ x i = 0 := by
    rw [change_here,Equiv.swap_apply_eq_iff,Equiv.swap_apply_right]
  by_cases hi : x i = 0
  · have h1 := he.mpr hi
    have hs : (∑ j, (change R i x j).val) = (∑ j, (x j).val) + 1 := by
      rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add univ
        (fun j => (x j).val) (mem_univ i),h1,hi,Fin.val_one,Fin.val_zero,add_zero]
      congr 1
      exact sum_congr rfl fun j hj => congrArg Fin.val (change_away x (mem_erase.mp hj).1)
    have hp : (∏ j, coeff (x j).val) = 3 * ∏ j, coeff (change R i x j).val := by
      have heq : (∏ j ∈ univ.erase i, coeff (change R i x j).val) =
          ∏ j ∈ univ.erase i, coeff (x j).val :=
        prod_congr rfl fun j hj => by rw [change_away x (mem_erase.mp hj).1]
      rw [← prod_erase_mul univ (fun j => coeff (x j).val) (mem_univ i),
          ← prod_erase_mul univ (fun j => coeff (change R i x j).val) (mem_univ i),
          heq,hi,h1,Fin.val_one,Fin.val_zero]
      norm_num [coeff,Nat.factorial]
      ring
    simp only [term,ite_eq_left hi,ite_eq_left h1,one_mul,hs,Nat.add_right_cancel_iff]
    split <;> simp [hp]
  · simp [hi,he]

private theorem zero_lower (v : ℕ) (x : Fin s → Fin (R+2)) :
    ((s : ℝ) - v) * term v x ≤
      ∑ i, (if x i = 0 then (1 : ℝ) else 0) * term v x := by
  rw [← sum_mul]
  unfold term
  split
  · rename_i hv
    apply mul_le_mul_of_nonneg_right _ (positive_product x)
    have hh : (∑ _i : Fin s, (1 : ℝ)) ≤
        ∑ i, ((if x i = 0 then (1 : ℝ) else 0) + (x i).val) := by
      apply sum_le_sum
      intro i _
      by_cases hi : x i = 0
      · simp [hi]
      · simp only [ite_eq_right hi,zero_add]
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (show (x i).val ≠ 0 from fun he => hi (Fin.ext he))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
        sum_add_distrib,← Nat.cast_sum,hv] at hh
    exact sub_le_iff_le_add.mpr hh
  · simp

private theorem one_upper (v : ℕ) (x : Fin s → Fin (R+2)) :
    (∑ i, (if x i = 1 then (1 : ℝ) else 0) * term v x) ≤ (v : ℝ) * term v x := by
  rw [← sum_mul]
  unfold term
  split
  · rename_i hv
    apply mul_le_mul_of_nonneg_right _ (positive_product x)
    rw [← hv,Nat.cast_sum]
    apply sum_le_sum
    intro i _
    split
    · rename_i hi
      simp [hi]
    · exact Nat.cast_nonneg _
  · simp

/-- The coefficient ratio for every cutoff R+1 on the degree surplus. -/
theorem weight_ratio (s R v : ℕ) :
    ((s : ℝ) - v) * weight s R v ≤ 3 * ((v : ℝ)+1) * weight s R (v+1) := by
  let W := Fin s → Fin (R+2)
  change ((s : ℝ) - v) * (∑ x : W, term v x) ≤
      3 * ((v : ℝ)+1) * ∑ x : W, term (v+1) x
  rw [mul_sum]
  calc
    _ ≤ ∑ x : W, ∑ i, (if x i = 0 then (1 : ℝ) else 0) * term v x :=
      sum_le_sum fun _ _ => zero_lower _ _
    _ = 3 * ∑ x : W, ∑ i, (if x i = 1 then (1 : ℝ) else 0) * term (v+1) x := by
      rw [sum_comm, sum_comm (f := fun (x : W) i =>
          (if x i = 1 then (1 : ℝ) else 0) * term (v+1) x),mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      exact Fintype.sum_equiv (change R i) _ _ fun x => change_factor v x i
    _ ≤ 3 * ∑ x : W, ((v+1 : ℕ) : ℝ) * term (v+1) x :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => one_upper _ _) (by norm_num)
    _ = _ := by rw [← mul_sum,Nat.cast_add,Nat.cast_one,mul_assoc]

theorem weight_nonneg (s R u : ℕ) : 0 ≤ weight s R u := by
  unfold weight
  apply sum_nonneg
  intro x _
  split
  · exact positive_product x
  · exact le_rfl

/-- Iteration up to a fixed positive upper bound on the total surplus. -/
theorem weight_iteration (s R u j : ℕ) (hu : u < s) (hj : j ≤ u) :
    weight s R (u-j) ≤ (3 * (u : ℝ) / (s-u : ℝ)) ^ j * weight s R u := by
  have hp : 0 < (s : ℝ) - u := sub_pos.mpr (by exact_mod_cast hu)
  induction j with
  | zero => simp
  | succ j ih =>
    let v := u-(j+1)
    have hv : v+1 = u-j := by unfold v; omega
    have h1 : (v : ℝ) + 1 ≤ u := by exact_mod_cast (show v+1 ≤ u by omega)
    have h2 : (s : ℝ) - u ≤ (s : ℝ) - v := by linarith
    have h3 : weight s R v ≤ (3 * (u : ℝ) / (s-u : ℝ)) * weight s R (u-j) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm]
      calc
        _ ≤ ((s : ℝ) - v) * weight s R v :=
          mul_le_mul_of_nonneg_right h2 (weight_nonneg _ _ _)
        _ ≤ _ := weight_ratio s R v
        _ ≤ _ := by
          rw [hv]
          exact mul_le_mul_of_nonneg_right (by linarith) (weight_nonneg _ _ _)
    rw [pow_succ',mul_assoc]
    exact h3.trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))

end

end CliqueSubdivisions
