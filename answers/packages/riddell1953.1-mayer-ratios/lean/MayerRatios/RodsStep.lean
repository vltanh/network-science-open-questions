module

public import MayerRatios.RodsStepIntegral
public import MayerRatios.FiniteBulk

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Grid

lemma vacuum (μ : Measure Axis) [IsFiniteMeasure μ] (m : ℕ) (w : ℕ → ℝ) (a : Axis → ℕ)
    (N : ℕ) : discrete μ m w a N 0 = 1 := by
  have h (u : Fin 0 → ℕ) : prefixWeight m w N u = 1 := by
    rw [prefix_eq,ite_eq_left (fun i => Fin.elim0 i)]
    exact prod_eq_one fun e _ => Fin.elim0 e.out.1
  simp [discrete,h,integral_const,Measure.real_def]

lemma empty (μ : Measure Axis) [IsFiniteMeasure μ] (m : ℕ) (w : ℕ → ℝ) (a : Axis → ℕ)
    (z : ℂ) : partition μ m w a z 0 = 1 := by
  rw [partition,tsum_eq_single 0]
  · simp [vacuum]
  intro r hr
  have he (u : Fin r → ℕ) : prefixWeight m w 0 u = 0 := by
    rw [prefix_eq,ite_eq_right (fun h => Nat.not_lt_zero _ (h ⟨0,Nat.pos_of_ne_zero hr⟩))]
  simp [discrete,he]

end Grid

/-- The finite grid partition function satisfies the delayed recurrence for any site masses. -/
theorem gridStep {μ : Measure Axis} [IsFiniteMeasure μ] {m : ℕ} {w : ℕ → ℝ}
    (hw : Concave.Weights (m+1) w) (ht : ∑ i ∈ range (m+1), w i = 1)
    {a : Axis → ℕ} (ha : Measurable a) (z : ℂ) :
    Evolution m w (fun i => μ.real {x | a x = i}) z (partition μ m w a z) := by
  have hs (N : ℕ) : HasSum (fun r => (discrete μ m w a N r : ℂ) * z^r)
      (partition μ m w a z N) :=
    (Finite.gas_summable _ _ (Grid.discrete_range (μ := μ) hw ht ha N) z).hasSum
  refine ⟨Grid.empty μ m w a z,fun N => ?_⟩
  have hl : HasSum (fun r => ∑ k ∈ range (m+1), (w k : ℂ) *
      ((discrete μ m w a (N-m-k) r : ℂ) * z^r))
      (lag m w (partition μ m w a z) N) :=
    hasSum_sum fun k _ => (hs (N-m-k)).mul_left (w k : ℂ)
  apply sub_eq_iff_eq_add'.mp
  refine ((hs (N+1)).sub (hs N)).unique ?_
  rw [← hasSum_nat_add_iff' 1,sum_range_one,Grid.vacuum,Grid.vacuum,sub_self,sub_zero]
  refine ((hl.mul_left z).mul_left _).congr_fun fun r => ?_
  rw [← sub_mul,← Complex.ofReal_sub,Grid.step μ hw ht ha,Complex.ofReal_mul,
    Complex.ofReal_sum,pow_succ]
  simp only [mul_sum,sum_mul,Complex.ofReal_mul]
  exact sum_congr rfl fun _ _ => by ring

end
end MayerRatios.Rods
