module

public import FringeLaw.Offspring

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace FringeLaw

variable {n : ℕ}

lemma total_bound (x : State n) : (n : ℝ) / 7 ≤ total x := by
  calc
    _ = ∑ _ : Fin n, (1 / 7 : ℝ) := by simp; ring
    _ ≤ _ := sum_le_sum fun i _ => (rateBounds (x i)).1

lemma denom_pos (x : State n) : 0 < 1 + total x := by
  linarith [total_bound x, Nat.cast_nonneg (α := ℝ) n]

lemma stock_nonneg (x : State n) : 0 ≤ stock x := by
  apply sum_nonneg
  intro i _
  cases x i with
  | zero => norm_num [credit]
  | succ k => rw [credit]; exact mul_nonneg (by positivity) (level_pos k).le

lemma transfer_mono (x : State n) {f g : State (n+1) → ℝ} (h : ∀ y, f y ≤ g y) :
    transfer x f ≤ transfer x g :=
  div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h (jump x i)) (rate_pos (x i)).le)
    (denom_pos x).le

lemma add_credit (x : State n) (i : Fin n) :
    stock (jump x i) = 1 / 4 + (stock x - credit (x i) + credit (x i + 1)) := by
  unfold stock jump
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, credit.eq_1]
  have eq : (fun j => credit (Function.update x i (x i + 1) j)) =
      Function.update (fun j => credit (x j)) i (credit (x i + 1)) := by
    funext j
    by_cases h : j = i <;> simp [h]
  rw [eq, sum_update_of_mem (mem_univ i), ← sum_erase_add _ _ (mem_univ i)]
  simp [sdiff_singleton_eq_erase]
  ring

/-- A birth creates a unit of reward and the residual credit of the updated state. See `lem:jump`. -/
theorem oneJump {n : ℕ} (x : State n) :
    transfer x (fun y => 1 + 4 / 3 * stock y) = 4 / 3 * stock x := by
  rw [transfer, div_eq_iff (denom_pos x).ne']
  calc
    _ = ∑ i, (4 / 3 * credit (x i) + (4 / 3 * stock x) * rate (x i)) := by
      apply sum_congr rfl
      intro i _
      rw [add_credit]
      linarith [creditRule (x i)]
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      unfold stock total
      ring

lemma transfer_sum (m : ℕ) (x : State n) :
    (∑ j ∈ range m, survival (j+1) x) =
      transfer x (fun y => ∑ j ∈ range m, survival j y) := by
  simp only [survival, transfer, div_eq_mul_inv, ← sum_mul, mul_sum]
  rw [sum_comm]

/-- The truncated mean size is bounded by the available credit. See `thm:horizon`. -/
theorem horizon (m : ℕ) {n : ℕ} (x : State n) :
    ∑ k ∈ range m, survival k x ≤ 1 + 4 / 3 * stock x := by
  induction m generalizing n with
  | zero =>
    simp
    linarith [stock_nonneg x]
  | succ m ih =>
    rw [sum_range_succ', survival, transfer_sum]
    have hh : transfer x (fun y => ∑ k ∈ range m, survival k y) ≤
        transfer x (fun y => 1 + 4 / 3 * stock y) := transfer_mono x fun y => ih y
    rw [oneJump] at hh
    linarith

lemma transfer_sub (x : State n) (g f : State (n+1) → ℝ) :
    transfer x (fun y => g y - f y) = transfer x g - transfer x f := by
  simp only [transfer, mul_sub, sum_sub_distrib, sub_div]

lemma transfer_scale (x : State n) (c : ℝ) (g : State (n+1) → ℝ) :
    transfer x (fun y => c * g y) = c * transfer x g := by
  simp only [transfer, ← mul_div_assoc, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- The probability of stopping after the specified births is bounded by the surviving mass. See `thm:hazard`. -/
theorem hazard (k : ℕ) {n : ℕ} (x : State n) :
    0 ≤ survival k x - survival (k+1) x ∧
    ((n : ℝ) + k) * (survival k x - survival (k+1) x) ≤ 7 * survival k x := by
  induction k generalizing n with
  | zero =>
    simp only [survival, transfer, mul_one, Nat.cast_zero, add_zero]
    change 0 ≤ 1 - total x / (1 + total x) ∧ (n : ℝ) * (1 - total x / (1 + total x)) ≤ 7
    have hp := denom_pos x
    have e : 1 - total x / (1 + total x) = 1 / (1 + total x) := by
      field_simp
      ring
    rw [e, ← mul_div_assoc, mul_one, div_le_iff₀ hp]
    exact ⟨by positivity, by linarith [total_bound x]⟩
  | succ k ih =>
    let f := fun y : State (n+1) => survival k y
    let g := fun y : State (n+1) => survival (k+1) y
    change 0 ≤ transfer x f - transfer x g ∧
      ((n : ℝ) + (↑(k+1) : ℝ)) * (transfer x f - transfer x g) ≤ 7 * transfer x f
    constructor
    · exact sub_nonneg.mpr (transfer_mono x fun y => sub_nonneg.mp (ih y).1)
    · rw [← transfer_sub, ← transfer_scale, ← transfer_scale]
      apply transfer_mono
      intro y
      dsimp [f, g]
      convert (ih y).2 using 2
      push_cast
      ring

end FringeLaw
