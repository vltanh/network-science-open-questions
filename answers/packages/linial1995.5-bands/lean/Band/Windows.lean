module

public import Band.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Band

variable {V : Type} [Fintype V]

private theorem nonneg (m u z : ℕ) : 0 ≤ window m u z :=
  sum_nonneg fun _ _ => by unfold hit; split <;> norm_num

private theorem unique (m u z : ℕ) : window m u z ≤ 1 := by
  unfold window hit
  by_cases hz : z ≤ u
  · simp_rw [show ∀ i, u = z+i ↔ u-z = i from fun i => by omega]
    rw [sum_ite_eq]
    split <;> norm_num
  · simp [show ∀ i, u ≠ z+i from fun i => by omega]

private theorem mass (m k u z : ℕ) :
    ∑ i ∈ range m, window k u (z+i) ≤ (k:ℝ) := by
  unfold window
  rw [sum_comm]
  calc
    _ ≤ ∑ _j ∈ range k, (1:ℝ) := by
      apply sum_le_sum
      intro j _
      simp_rw [show ∀ i, z+i+j = z+j+i from fun i => by omega]
      exact unique m u (z+j)
    _ = _ := by simp

private theorem ends (m u h z : ℕ) :
    window m u z - window m (u+h) z =
      window h (u+h) (z+m) - window h (u+h) z := by
  have h₁ : window (h+m) (u+h) z = window h (u+h) z + window m u z := by
    unfold window
    rw [sum_range_add]
    simp [hit, show ∀ i, z+(h+i) = z+i+h from fun i => by omega]
  have h₂ : window (h+m) (u+h) z =
      window m (u+h) z + window h (u+h) (z+m) := by
    unfold window
    rw [Nat.add_comm h m, sum_range_add]
    simp [Nat.add_assoc]
  linarith

private theorem pairBound (m k u v z t : ℕ) :
    ∑ i ∈ range m, |window k u (z+i) - window k v (t+i)| ≤ 2 * (k:ℝ) := by
  calc
    _ ≤ ∑ i ∈ range m, (window k u (z+i) + window k v (t+i)) := by
      apply sum_le_sum
      intro i _
      exact abs_sub _ _ |>.trans (by rw [abs_of_nonneg (nonneg _ _ _),
        abs_of_nonneg (nonneg _ _ _)])
    _ ≤ _ := by rw [sum_add_distrib]; linarith [mass m k u z, mass m k v t]

/-- Translation of a finite uniform window costs at most twice the shift. See `lem:window`. -/
theorem cancellation (m u h z : ℕ) :
    variation m u (u+h) z ≤ 2 * (m:ℝ) ∧ variation m u (u+h) z ≤ 2 * (h:ℝ) := by
  refine ⟨pairBound m m u (u+h) z z, ?_⟩
  unfold variation
  simp_rw [ends m u h, show ∀ i, z+i+m = z+m+i from fun i => by omega]
  exact pairBound m h (u+h) (u+h) (z+m) z

end Band
