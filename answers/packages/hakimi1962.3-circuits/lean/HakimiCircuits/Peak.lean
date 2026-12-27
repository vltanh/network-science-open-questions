module

public import HakimiCircuits.Matrix
public import Mathlib.Tactic.IntervalCases

@[expose] public section

open Finset
open scoped Classical

namespace HakimiCircuits

/-- Largest product at a fixed sum. -/
def peak : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | n+5 => 3*peak (n+2)

theorem peak_three {m : ℕ} (hm : 2 ≤ m) : peak (m+3) = 3*peak m := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hm
  rw [ha,add_comm 2 a]
  rfl

theorem peak_positive (m : ℕ) : 1 ≤ peak m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m ≤ 4
    · interval_cases m <;> decide
    have e : m = m-3+3 := by omega
    have hh := ih (m-3) (by omega)
    rw [e,peak_three (by omega)]
    omega

def GoodStep (a b : ℕ) : Prop :=
  a*peak b ≤ peak (a+b) ∧
    (9*(a*peak b) > 8*peak (a+b) →
      a*peak b = peak (a+b) ∧ a ≤ 4 ∧ b ≠ 1 ∧ (a+b ≥ 2 → 2 ≤ a))

theorem small_step (a b : ℕ) (ha : a ≤ 4) : GoodStep a b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases hb : b ≤ 4
    · interval_cases b <;> interval_cases a <;> unfold GoodStep <;> decide
    have e : b = b-3+3 := by omega
    have hh := ih (b-3) (by omega)
    unfold GoodStep at *
    rw [e,← add_assoc a,peak_three (by omega),peak_three (by omega),mul_left_comm a]
    omega

theorem peak_step (a b : ℕ) : GoodStep a b := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases ha : a ≤ 4
    · exact small_step a b ha
    have e : a+b = a-3+b+3 := by omega
    have hu := (ih (a-3) (by omega)).1
    have he : a*peak b = (a-3)*peak b + 3*peak b := by
      rw [← add_mul,Nat.sub_add_cancel (by omega)]
    have hl : 2*peak b ≤ (a-3)*peak b := Nat.mul_le_mul_right _ (by omega)
    unfold GoodStep
    rw [e,peak_three (by omega),he]
    omega

theorem peak_ge (m : ℕ) : m ≤ peak m := by
  simpa [peak] using (peak_step m 0).1

theorem peak_list (L : List ℕ) : L.prod ≤ peak L.sum ∧
    (9*L.prod > 8*peak L.sum → L.prod = peak L.sum) := by
  induction L with
  | nil => simp [peak]
  | cons a L ih =>
    simp only [List.sum_cons,List.prod_cons]
    have ha := (peak_step a L.sum).1
    have h := Nat.mul_le_mul_left a ih.1
    refine ⟨le_trans h ha,?_⟩
    intro hp
    have hstep := ((peak_step a L.sum).2 (by omega)).1
    have hl : L.prod = peak L.sum := by
      apply ih.2
      by_contra! hn
      have hq := Nat.mul_le_mul_left a hn
      nlinarith
    rw [hl,hstep]

theorem peak_partition (m : ℕ) :
    ∃ L : List ℕ, L.sum = m ∧ L.prod = peak m ∧ ∀ x ∈ L, 1 ≤ x := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hz : m=0
    · subst m; exact ⟨[],by simp [peak]⟩
    by_cases hl : m ≤ 4
    · refine ⟨[m],by simp,?_,by simp; omega⟩
      interval_cases m <;> simp_all [peak]
    obtain ⟨L,hs,hp,ha⟩ := ih (m-3) (by omega)
    refine ⟨3::L,by simp [hs];omega,?_,?_⟩
    · simp only [List.prod_cons,hp]
      exact ((peak_three (m:=m-3) (by omega)).symm.trans
        (congrArg peak (by omega)))
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · decide
      · exact ha x h

theorem two_peak (m : ℕ) : 4*m ≤ 3*peak (m+1) := by
  by_cases h : m ≤ 2
  · interval_cases m <;> decide
  have h₁ := (peak_step 2 (m-1)).1
  rw [show 2+(m-1) = m+1 by omega] at h₁
  have h₂ := peak_ge (m-1)
  omega

def TopStep (a b : ℕ) : Prop :=
  8*(a*peak b) > 7 * peak (a+b) →
    (a*peak b = peak (a+b) ∨ 9*(a*peak b) = 8*peak (a+b)) ∧
    a ≤ 4 ∧ b ≠ 1 ∧ (a+b ≥ 2 → 2 ≤ a)

theorem top_step_small (a b : ℕ) (ha : a ≤ 4) : TopStep a b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases hb : b ≤ 4
    · interval_cases b <;> interval_cases a <;> unfold TopStep <;> decide
    have e : b = b-3+3 := by omega
    have hh := ih (b-3) (by omega)
    unfold TopStep at *
    rw [e,← add_assoc a,peak_three (by omega),peak_three (by omega),mul_left_comm a]
    omega

theorem top_step (a b : ℕ) : TopStep a b := by
  by_cases ha : a ≤ 4
  · exact top_step_small a b ha
  have e : a+b = a-3+b+3 := by omega
  have hu := (peak_step (a-3) b).1
  have he : a*peak b = (a-3)*peak b + 3*peak b := by
    rw [← add_mul,Nat.sub_add_cancel (by omega)]
  have hl : 2*peak b ≤ (a-3)*peak b := Nat.mul_le_mul_right _ (by omega)
  unfold TopStep
  rw [e,peak_three (by omega),he]
  omega

end HakimiCircuits
