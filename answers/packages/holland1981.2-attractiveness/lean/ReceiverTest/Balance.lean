module

public import ReceiverTest.SwapEstimate

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

open Transport

/-- Simultaneous swaps move forbidden mass off the excluded positions while controlling relative errors. See `lem:balance`. -/
theorem balanceForbidden {n : ℕ} (F : Fin n → Fin n → Prop)
    (u v : Fin n → ℝ) (T h : ℝ) (hh : 0 < h) (ht : 12*h ≤ T)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (su : ∑ i, u i = T) (sv : ∑ j, v j = T)
    (hf : ∀ i, (∑ j, if F i j then v j else 0) ≤ h)
    (hg : ∀ j, (∑ i, if F i j then u i else 0) ≤ h) :
    ∃ y : Fin n → Fin n → ℝ,
      (∀ i, ∑ j, y i j = u i) ∧ (∀ j, ∑ i, y i j = v j) ∧
      (∀ i j, 0 ≤ y i j) ∧ (∀ i j, F i j → y i j = 0) ∧
      ∀ i j, ¬ F i j →
        |y i j - u i*v j/T| ≤ 4*h/T * (u i*v j/T) := by
  have hT : 0 < T := by linarith
  let z := fun i j => u i*v j/T
  have hz : ∀ i j, 0 ≤ z i j := fun i j => div_nonneg (mul_nonneg (hu i) (hv j)) hT.le
  have hrow (i) : ∑ j, z i j = u i := by
    unfold z
    rw [← sum_div, ← mul_sum, sv, mul_div_cancel_right₀ _ hT.ne']
  have hcol (j) : ∑ i, z i j = v j := by
    unfold z
    rw [← sum_div, ← sum_mul, su, mul_div_cancel_left₀ _ hT.ne']
  have hzT : ∑ i, ∑ j, z i j = T := by simp only [hrow, su]
  have hs : ∑ i, ∑ j, masked F z i j ≤ h := by
    calc
      _ ≤ ∑ i, u i*h/T := by
        refine sum_le_sum fun i _ => ?_
        calc
          _ = u i*(∑ j, if F i j then v j else 0)/T := by
            simp only [mul_sum, sum_div, masked, z, mul_ite, mul_zero, ite_div, zero_div]
          _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hf i) (hu i)) hT.le
      _ = _ := by rw [← sum_div, ← sum_mul, su, mul_div_cancel_left₀ _ hT.ne']
  have hr (i) : (∑ a, ∑ b, if F i b then z a b else 0) ≤ h := by
    rw [sum_comm]
    apply le_trans _ (hf i)
    refine sum_le_sum fun b _ => ?_
    by_cases he : F i b <;> simp [he, hcol]
  have hc (j) : (∑ a, ∑ b, if F a j then z a b else 0) ≤ h := by
    apply le_trans _ (hg j)
    refine sum_le_sum fun a _ => ?_
    by_cases he : F a j <;> simp [he, hrow]
  have hd (i j) : T/2 ≤ donors F z i j :=
    donor_bound F z i j hz hzT ht hs (hr i) (hc j)
  have hb (i j) (hij : ¬ F i j) :=
    exchange_bounds F z i j hij hh ht hz (fun a b => by unfold z; ring) hd hs (hr i) (hc j)
  have he (i j) (hij : F i j) :=
    exchange_forbidden F z i j hij (by linarith [hd i j])
  refine ⟨exchange z (moves F z),fun i => (exchange_rows _ _ _).trans (hrow i),
    fun j => (exchange_cols _ _ _).trans (hcol j),?_,he,fun i j hij => (hb i j hij).2⟩
  intro i j
  by_cases hij : F i j
  · exact (he i j hij).symm.le
  · exact (hb i j hij).1

end ReceiverTest
