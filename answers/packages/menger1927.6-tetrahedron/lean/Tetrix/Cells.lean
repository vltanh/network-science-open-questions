module

public import Tetrix.Defs

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace Tetrix


theorem radius_pos (k : ℕ) : 0 < radius k := by unfold radius; positivity

theorem half (k : ℕ) : radius (k+1) = radius k / 2 := by
  rw [radius, pow_succ, radius]
  ring

theorem append (k : ℕ) (u : Address) (i : Letter) :
    offset (k+1) u i = offset k u i + if u k = i then radius (k+1) else 0 :=
  Finset.sum_range_succ _ _

theorem mass (k : ℕ) (u : Address) : (∑ i, offset k u i) = 1 - radius k := by
  induction k with
  | zero => simp [offset, radius]
  | succ k ih =>
    simp only [append, Finset.sum_add_distrib, ih, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [half]
    ring

theorem shift (k : ℕ) (u : Address) (i : Letter) :
    offset (k+1) u i = (offset k (u ∘ Nat.succ) i + if u 0 = i then 1 else 0) / 2 := by
  induction k with
  | zero =>
    rw [append]
    simp [offset, radius]
    split <;> ring
  | succ k ih =>
    rw [append, ih, append, half (k+1), comp_apply]
    by_cases h : u (k+1) = i <;> simp only [Nat.succ_eq_add_one,h,ite_true,ite_false] <;> ring

def prepend (i : Letter) (u : Address) : Address
  | 0 => i
  | k+1 => u k

/-- The retained sets follow the corner construction from the standard simplex. See `prop:construction`. -/
theorem construction (k : ℕ) :
    stage 0 = {x : Point | (∑ i, x i) = 1 ∧ ∀ i, 0 ≤ x i} ∧
      stage (k+1) = ⋃ i, corner i '' stage k := by
  constructor
  · ext x
    simp [stage, cell, offset]
  ext x
  rw [stage, mem_iUnion, mem_iUnion]
  constructor
  · rintro ⟨u, su, h⟩
    let y : Point := fun j => 2 * x j - if u 0 = j then 1 else 0
    refine ⟨u 0, y, mem_iUnion.mpr ⟨u ∘ Nat.succ, ?_, ?_⟩, ?_⟩
    · simp [y, Finset.sum_sub_distrib, ← Finset.mul_sum, su]
      norm_num
    · intro i
      have t := h i
      rw [shift] at t
      dsimp [y]
      linarith
    · funext i
      simp [corner, y]
  · rintro ⟨i, y, hy, rfl⟩
    obtain ⟨u, su, b⟩ := mem_iUnion.mp hy
    refine ⟨prepend i u, ?_, ?_⟩
    · simp [corner, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, su]
      norm_num
    · intro j
      rw [shift]
      exact div_le_div_of_nonneg_right (add_le_add_left (b j) _) (by norm_num)

end Tetrix
