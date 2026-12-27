module

public import LevelGrowth.Powers

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace LevelGrowth

variable {α σ : Type}

private def HasExponent (q : ℕ) (A x : ℝ) : Prop :=
  ∃ c, Realizes q c ∧
    Tendsto (fun n : ℕ => (c n : ℝ) / ((q : ℝ) ^ n * (n : ℝ) ^ x)) atTop (𝓝 A)

private theorem raise (q : ℕ) (A x : ℝ) (h : HasExponent q A x) :
    HasExponent q A (x + 1) := by
  obtain ⟨c, hc, ht⟩ := h
  have hp : Realizes q (fun n => c n * (n + 1)) := by
    simpa using product q 1 c _ hc (linear 1)
  refine ⟨_, hp, ?_⟩
  have h₁ : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 1) := by
    simpa using ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1).const_add 1
  have h₂ := ht.mul h₁
  rw [mul_one] at h₂
  refine h₂.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hne : (n : ℝ) ≠ 0 := by positivity
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.rpow_add_one hne]
  rw [show (1 : ℝ) + 1 / n = (n + 1) / (n : ℝ) by field_simp]
  rw [div_mul_div_comm, mul_assoc]

private theorem raiseMany (q : ℕ) (A β : ℝ) (h : HasExponent q A β) (m : ℕ) :
    HasExponent q A (β + m) := by
  induction m with
  | zero => simpa using h
  | succ m ih => simpa only [Nat.cast_succ, ← add_assoc] using raise q A _ ih

/-- Prescribed exponential base, exponent and amplitude. See `thm:growth`. -/
theorem growth (q : ℕ) (hq : 2 ≤ q) (A γ : ℝ) (hA : 0 < A) (hγ : 1 < γ) :
    ∃ (α : Type) (_ : Fintype α) (T : WordTree α), T.SubCayley ∧ T.Fertile q ∧
      Tendsto (fun n : ℕ => ((T.level n).card : ℝ) /
        ((q : ℝ) ^ n * (n : ℝ) ^ (γ - 1))) atTop (𝓝 A) := by
  let m := ⌈γ - 1⌉₊ - 1
  let β := γ - 1 - m
  have hp : 0 < γ - 1 := sub_pos.mpr hγ
  have hme : (m : ℝ) = ⌈γ - 1⌉₊ - (1 : ℝ) := by
    rw [show m = ⌈γ - 1⌉₊ - 1 by rfl, Nat.cast_sub (Nat.ceil_pos.mpr hp), Nat.cast_one]
  have hβ : 0 < β := by
    dsimp only [β]
    linarith [Nat.ceil_lt_add_one hp.le]
  have h₁ : β ≤ 1 := by
    dsimp only [β]
    linarith [Nat.le_ceil (γ - 1)]
  have hh := raiseMany q A β (fractional q hq A β hA hβ h₁) m
  rw [show β + m = γ - 1 from sub_add_cancel _ _] at hh
  obtain ⟨c, ⟨α, ha, T, hs, hf, hc⟩, ht⟩ := hh
  exact ⟨α, ha, T, hs, hf, by simpa only [hc] using ht⟩

end LevelGrowth
