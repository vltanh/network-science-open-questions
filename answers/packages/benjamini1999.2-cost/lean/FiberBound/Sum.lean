module

public import FiberBound.Piece

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

variable {V : Type}

/-- Equation (14) `eq:projected`.
Cancel outgoing and incoming charges over the occupied tree. -/
theorem projected {I : Type} (S : Finset I) (k : ℕ) (u : ℝ)
    (m c x f : I → ℕ) (hk : 2 ≤ k) (hu : 0 ≤ u) (hu' : u < 1)
    (ha : ∀ i ∈ S, admissible k (m i) (c i) (x i) (f i))
    (hr : ∃ i ∈ S, x i = 0)
    (hf : ∑ i ∈ S, (f i : ℝ) = ∑ i ∈ S, if x i = k then (1:ℝ) else 0) :
    ∑ i ∈ S, (x i : ℝ) * c i < ∑ i ∈ S, budget k u (m i) := by
  have h := fun i hi => piece _ _ _ _ _ _ hk hu hu' (ha i hi)
  obtain ⟨i, hi, hx⟩ := hr
  have hv := sum_lt_sum (fun j hj => (h j hj).1) ⟨i, hi, (h i hi).2 hx⟩
  unfold load at hv
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hf, mul_sum] at hv
  simp only [mul_ite, mul_one, mul_zero, add_sub_cancel_right] at hv
  exact hv

/-- Equation (15) `eq:singleBudget`.
The single-set budget is bounded by the target rate times the piece size. -/
theorem singleBudget (k m : ℕ) (hk : 2 ≤ k) (hm : m ≤ k+1) :
    budget k ((k:ℝ)^2/(k^2+1)) m ≤ single k * m := by
  have hk₀ : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hd : (0:ℝ) < (k:ℝ)^2+1 := by positivity
  unfold budget single
  split
  · rename_i h
    rw [h, Nat.cast_add, Nat.cast_one]
    apply le_of_eq
    field_simp
    ring
  · rename_i h
    have hm' : (m:ℝ) ≤ k := by exact_mod_cast (show m ≤ k by omega)
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg (α := ℝ) k)]

/-- Equation (16) `eq:singleBall`.
The ball edge counts converge to the claimed density. -/
theorem singleBall (k : ℝ) (hk : 2 ≤ k) :
    Filter.Tendsto (fun n : ℕ => k^2*(k*n+1)/((k^2+1)*n+2*k))
      Filter.atTop (nhds (single k)) := by
  have hk₀ : 0 < k := by linarith
  have hd : Filter.Tendsto (fun n : ℕ => (k^2+1)*n+2*k) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.mpr
    intro b
    obtain ⟨m, hm⟩ := exists_nat_ge b
    filter_upwards [Filter.eventually_ge_atTop m] with n hn
    have hv : (m:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_nonneg (sq_nonneg k) (Nat.cast_nonneg (α := ℝ) n)]
  have h := (tendsto_const_nhds (x := k^2-2*k*single k)).div_atTop hd
  have h' := (tendsto_const_nhds (x := single k)).add h
  rw [add_zero] at h'
  apply h'.congr'
  apply Filter.Eventually.of_forall
  intro n
  unfold single
  field_simp
  ring

end FiberBound
