module

public import HallTables.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace HallTables


open scoped BigOperators

variable {q : ℕ}

private lemma trimmed (x : Point q) (j : Fin q) (k : ℕ) (h : k ≤ x j) :
    mass (trim x j k) + k = mass x := by
  have e : ∑ i ∈ univ.erase j, trim x j k i = ∑ i ∈ univ.erase j, x i :=
    sum_congr rfl fun i hi => Function.update_of_ne (mem_erase.mp hi).1 _ _
  unfold mass
  rw [← sum_erase_add univ _ (mem_univ j),← sum_erase_add univ x (mem_univ j),e]
  simp [trim,add_assoc,Nat.sub_add_cancel h]

/-- The finite alphabet Newton recursion collapses to the degree indicator. See `lem:newton`. -/
theorem newton {q : ℕ} (H : ℕ → Point q → ℚ) (recurrence : Newton H)
    (r : ℕ) (x : Point q) :
    H r x = if mass x = r then 1 else 0 := by
  induction r using Nat.strong_induction_on generalizing x with
  | ind r ih =>
    cases r with
    | zero => exact recurrence.1 x
    | succ r =>
      have hpos : (r:ℚ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
      apply mul_left_cancel₀ hpos
      rw [recurrence.2]
      by_cases hm : mass x = r+1
      · rw [ite_eq_left hm,mul_one]
        calc
          _ = ∑ j, (x j : ℚ) := by
            apply sum_congr rfl
            intro j _
            have le : x j ≤ mass x := single_le_sum (f:=x) (fun _ _ => Nat.zero_le _) (mem_univ j)
            calc
              _ = ∑ _ ∈ range (x j), (1:ℚ) := by
                apply sum_congr rfl
                intro k hk
                have lt := mem_range.mp hk
                have eq := trimmed x j (k+1) lt
                rw [ite_eq_left (by omega),ih _ (by omega),ite_eq_left (by omega)]
              _ = _ := by simp
          _ = _ := by unfold mass at hm; exact_mod_cast hm
      · rw [ite_eq_right hm,mul_zero]
        refine sum_eq_zero fun j _ => sum_eq_zero fun k hk => ?_
        have eq := trimmed x j (k+1) (mem_range.mp hk)
        split
        · rw [ih _ (by omega),ite_eq_right (by omega)]
        · rfl

end HallTables
