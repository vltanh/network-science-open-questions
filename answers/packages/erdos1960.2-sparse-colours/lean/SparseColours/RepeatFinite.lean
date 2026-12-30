module

public import SparseColours.RepeatInterpolate
public import SparseColours.RepeatedLaw

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Repeated

open SparseColours.Occ

variable {n m : ℕ} (q : ℕ) [NeZero q] (r : ℕ)

lemma sum_next (n j m : ℕ) :
    ∑ i ∈ range m, nextMass q n r (i-j) ≤ (j:ℝ)+1 := by
  have h₀ : drawSurvival q n r 0 ≤ 1 := by
    simp only [drawSurvival,draws,feasible]
    split <;> norm_num
  have hh (i : ℕ) : 0 ≤ drawSurvival q n r i := draws_nonneg (feasible_nonneg _ _) _ _
  induction j generalizing m with
  | zero =>
    simp only [Nat.sub_zero,nextMass,sum_range_sub',Nat.cast_zero,zero_add]
    linarith only [h₀,hh m]
  | succ j ih =>
    cases m with
    | zero => simp; positivity
    | succ m =>
      rw [sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub,Nat.zero_sub,Nat.cast_succ]
      have hz : nextMass q n r 0 ≤ 1 := by
        rw [nextMass]
        linarith only [h₀, hh 1]
      exact add_le_add (ih m) hz

theorem finite_comparison : FiniteComparison := by
  intro Γ
  let D := 8 * (Γ:ℝ)^2 * penalty Γ
  have hp : 0 < penalty Γ := Real.exp_pos _
  have hD : 0 ≤ D := by unfold D; positivity
  let C := Real.exp (4*Γ) * 6
  have hC : 0 < C := by unfold C; positivity
  refine ⟨D * (2*C+5)+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*(2*Γ)+4)] with n hn'
  have hn : 2 ≤ n := by omega
  have hN : 2*(Γ*n) < n.choose 2 := by
    rw [← mul_assoc]
    exact many_edges (by omega)
  intro q _ hq r
  constructor
  · intro k d h
    have hu : masses q n r (k+d) ≤ C / Real.sqrt n + C / Real.sqrt n := by
      exact add_le_add
        (next_upper q r hq (by omega) (Γ:=Γ) (by omega))
        (next_upper q (r-1) hq (by omega) (Γ:=Γ) (by omega))
    refine (mass_error q r hn hN h).trans ((mul_le_mul_of_nonneg_left hu hD).trans ?_)
    rw [← add_div,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    linarith only [hD]
  · have ht (m : ℕ) (hm : m ∈ range (Γ*n+1)) :
        |failureProb (Fin n) q r m - drawFailure q n r m| ≤ D * masses q n r m := by
      have hi := mass_error q r hn hN (k:=0) (d:=m) (by rw [mem_range] at hm; omega)
      rw [mixed_base,Nat.zero_add] at hi
      rwa [drawFailure,show failureProb (Fin n) q r m - (1 - drawSurvival q n r m) =
        drawSurvival q n r m - (1 - failureProb (Fin n) q r m) by ring]
    refine (sum_le_sum ht).trans ?_
    rw [← mul_sum]
    have hs : ∑ m ∈ range (Γ*n+1), masses q n r m ≤ 5 := by
      simp only [masses,sum_add_distrib]
      have he := add_le_add (sum_next q r n 1 (Γ*n+1)) (sum_next q (r-1) n 2 (Γ*n+1))
      norm_num at he
      exact he
    exact (mul_le_mul_of_nonneg_left hs hD).trans
      (by linarith only [mul_nonneg hD hC.le])

theorem comparison : SamplingLaw := sampling_law finite_comparison

end SparseColours.Repeated
