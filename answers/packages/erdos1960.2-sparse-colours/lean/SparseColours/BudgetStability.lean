module

public import SparseColours.StageSquare

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

open Real (sqrt)
variable {V : Type} [Fintype V] {L Γ : ℕ}

lemma budget_step {j L : ℕ} {y D : ℝ} (hD : 0 ≤ D)
    (h : (j+1:ℝ) * y^2 ≤ L * D) :
    y ≤ (2 * sqrt D) * sqrt L * (sqrt (j+1) - sqrt j) := by
  have hh : sqrt (j+1) * y ≤ sqrt D * sqrt L := by
    rw [← Real.sqrt_mul hD]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (by positivity),mul_comm D]
    exact h
  have h0 : sqrt (j+1) > 0 := Real.sqrt_pos.mpr (by positivity)
  have h₁ : sqrt j ≤ sqrt (j+1) := Real.sqrt_le_sqrt (by linarith)
  have h₂ : (1:ℝ) ≤ 2 * sqrt (j+1) * (sqrt (j+1) - sqrt j) := by
    linarith only [Real.sq_sqrt (show 0 ≤ (j:ℝ)+1 by positivity),Real.sq_sqrt (Nat.cast_nonneg j),
      mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₁)]
  apply le_of_mul_le_mul_left _ h0
  linarith only [hh,mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ sqrt D * sqrt L by positivity)]

theorem budget_stability (Γ : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r s L : ℕ, r ≤ s → L ≤ Γ * Fintype.card V →
      avg (fun ω : Fin L → Pair V =>
        total (feasible q s) 0 ω - total (feasible q r) 0 ω) ≤
        K * Real.sqrt L * (Real.sqrt s - Real.sqrt r) := by
  obtain ⟨t,ht,he⟩ := exponential_occupation Γ
  let D := 4/t^2
  have hD : 0 < D := by unfold D; positivity
  refine ⟨2*sqrt D,by positivity,?_⟩
  intro V _ hn q _ hq r s L hrs hl
  let _ := pair_nonempty hn
  let M := fun j => avg (fun ω : Fin L → Pair V => total (feasible q j) 0 ω)
  have hh (j : ℕ) :
      M (j+1) - M j ≤ 2 * sqrt D * sqrt L * (sqrt (j+1) - sqrt j) := by
    apply budget_step hD.le
    unfold M
    rw [← avg_sub]
    refine (mul_le_mul_of_nonneg_left (jensen_sq _) (by positivity)).trans ?_
    cases L with
    | zero =>
      have hz (r : ℕ) : feasible q r (0 : Graph V) = 1 := by
        have h := opt_le q (0 : Graph V) (fun _ => 0)
        simp [cost] at h
        simp [feasible,h]
      simp [total,history,hz]
    | succ L =>
      rw [Nat.cast_succ]
      exact (stage_second q hn j L).trans (mul_le_mul_of_nonneg_left
        (second ht (f := fun ω : Fin L → Pair V => total (activity q j) 0 ω)
          (fun _ => sum_nonneg fun _ _ => activity_nonneg _ _ _)
          (he hn q hq j L (by omega))) (by positivity))
  rw [avg_sub]
  change M s - M r ≤ _
  induction s,hrs using Nat.le_induction with
  | base => simp
  | succ s _ ih =>
    rw [Nat.cast_succ]
    linarith only [ih,hh s]

end SparseColours.Occ
