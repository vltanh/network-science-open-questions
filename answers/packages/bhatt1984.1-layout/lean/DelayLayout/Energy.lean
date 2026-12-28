module

public import DelayLayout.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DelayLayout

variable {X I : Type}

private theorem centered (p : Profile X) (k : ℕ) (x : X) :
    contrast p k x = (∑ a, (p.u k (p.move k a x))^2) - 4 * (p.u (k+1) x)^2 := by
  simp only [contrast, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    p.mean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private theorem stepEnergy [Fintype X] (p : Profile X) (k : ℕ) :
    ∑ x, contrast p k x = 4 * (energy p k - energy p (k+1)) := by
  simp_rw [centered]
  rw [sum_sub_distrib, sum_comm]
  have h (a : Fin 4) : ∑ x, (p.u k (p.move k a x))^2 = energy p k :=
    Equiv.sum_comp _ (fun x => (p.u k x)^2)
  simp_rw [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  unfold energy
  push_cast
  ring

/-- Telescope the squared changes at translated points. `lem:telescope` -/
theorem telescope {X : Type} [Fintype X] (p : Profile X) (P : ℕ) :
    ∑ k ∈ range P, ∑ x, contrast p k x = 4 * (energy p 0 - energy p P) := by
  simp_rw [stepEnergy]
  rw [← mul_sum, sum_range_sub']

theorem nonnegative [Fintype I] (b : Tests X I) (x : X) (k : ℕ) :
    0 ≤ score b x k := by
  exact sum_nonneg fun i _ => mul_nonneg (b.nonneg i)
    (sum_nonneg fun _ _ => sq_nonneg _)

private theorem initial [Fintype X] (p : Profile X) :
    energy p 0 ≤ Fintype.card X := by
  have h : energy p 0 ≤ ∑ _ : X, (1 : ℝ) := by
    apply sum_le_sum
    intro x _
    have b := abs_le.mp (p.bound x)
    nlinarith
  simpa using h

private theorem profileSum [Fintype X] (p : Profile X) (t : ℕ → Equiv.Perm X) (P : ℕ) :
    ∑ x, ∑ k ∈ range P, contrast p k (t k x) ≤ 4 * (Fintype.card X : ℝ) := by
  rw [sum_comm]
  have h (k : ℕ) : ∑ x, contrast p k (t k x) = ∑ x, contrast p k x :=
    Equiv.sum_comp _ (contrast p k)
  simp_rw [h]
  rw [telescope]
  have hP : 0 ≤ energy p P := sum_nonneg fun _ _ => sq_nonneg _
  linarith [initial p]

/-- Bound all translated tests over the chosen starts. `thm:budget` -/
theorem budget {X I : Type} [Fintype X] [Fintype I] (b : Tests X I)
    (F : Finset X) (P : ℕ) :
    ∑ x ∈ F, ∑ k ∈ range P, score b x k ≤
      4 * (Fintype.card X : ℝ) * ∑ i, b.weight i := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ F)
    (fun x _ _ => sum_nonneg fun k _ => nonnegative b x k)) ?_
  unfold score
  simp_rw [sum_comm (s := range P) (t := (univ : Finset I))]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro i _
  simp_rw [← mul_sum]
  rw [mul_comm (4 * _)]
  exact mul_le_mul_of_nonneg_left (profileSum _ (b.shift i) P) (b.nonneg i)

end DelayLayout
