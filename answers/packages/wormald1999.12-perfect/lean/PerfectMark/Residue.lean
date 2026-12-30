module

public import PerfectMark.Hazard

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PerfectMark



/-- A weighted Poisson mass and the mass with a distinguished point have exponential sums. See `lem:weight`. -/
theorem weightedPoisson (m t : ℝ) :
    HasSum (fun k : ℕ => mass m k * t^k) (Real.exp (m*(t-1))) ∧
    HasSum (fun k : ℕ => mass m (k+1) * (k+1 : ℝ) * t^k) (m*Real.exp (m*(t-1))) := by
  have hS : HasSum (fun k : ℕ => (m*t)^k / k.factorial) (Real.exp (m*t)) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [NormedSpace.expSeries_apply_eq_div] using
      (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (m*t))
  have hP : HasSum (fun k : ℕ => mass m k * t^k) (Real.exp (m*(t-1))) := by
    rw [show m*(t-1) = -m + m*t by ring,Real.exp_add]
    apply (hS.mul_left _).congr_fun
    intro k
    simp only [mass,mul_pow]
    ring
  refine ⟨hP,(hP.mul_left m).congr_fun ?_⟩
  intro k
  simp only [mass, Nat.factorial_succ, Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
  have h : (0 : ℝ) < k.factorial := by positivity
  field_simp

/-- Replacing scalar weights costs a sum over distinguished positions. See `lem:prod`. -/
theorem atom {I : Type} [Fintype I] (x y b : I → ℝ) (c : ℝ)
    (hb : ∀ i, |x i| ≤ b i) (hy : ∀ i, |y i| ≤ b i)
    (hc : ∀ i, |x i-y i| ≤ c) :
    |(∏ i, x i) - ∏ i, y i| ≤ ∑ i, c * ∏ j ∈ univ.erase i, b j := by
  classical
  suffices H : ∀ s : Finset I,
      |(∏ i ∈ s, x i) - ∏ i ∈ s, y i| ≤ ∑ i ∈ s, c * ∏ j ∈ s.erase i, b j from
    H univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha,erase_insert ha]
    rw [show x a * (∏ i ∈ s, x i) - y a * (∏ i ∈ s, y i) =
      (x a-y a)* (∏ i ∈ s, x i) + y a*((∏ i ∈ s, x i)-(∏ i ∈ s, y i)) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    apply add_le_add
    · refine mul_le_mul (hc a) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hc a))
      rw [Finset.abs_prod]
      exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hb i
    · refine (mul_le_mul (hy a) ih (abs_nonneg _) ((abs_nonneg _).trans (hy a))).trans ?_
      rw [Finset.mul_sum]
      refine sum_le_sum fun i hi => ?_
      have hn : i ≠ a := by intro h; subst i; contradiction
      rw [Finset.erase_insert_of_ne hn.symm,prod_insert (by simp [ha])]
      exact le_of_eq (by ring)

end PerfectMark
