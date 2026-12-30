module

public import MayerRatios.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace MayerRatios.Jacobi.Rod

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- Integration over the unit interval commutes with finite rectangular sums. -/
lemma integral_double {ι κ : Type} (s : Finset ι) (t : Finset κ) (f : ι → κ → ℝ → ℝ)
    (hc : ∀ i j, ContinuousOn (f i j) (Set.Icc 0 1)) :
    (∫ x in (0:ℝ)..1, ∑ i ∈ s, ∑ j ∈ t, f i j x) =
      ∑ i ∈ s, ∑ j ∈ t, ∫ x in (0:ℝ)..1, f i j x := by
  rw [intervalIntegral.integral_finsetSum (f := fun i x => ∑ j ∈ t, f i j x)]
  · refine sum_congr rfl fun i _ => ?_
    exact intervalIntegral.integral_finsetSum fun j _ =>
      ContinuousOn.intervalIntegrable_of_Icc zero_le_one (hc i j)
  · intro i _
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    exact continuousOn_finsetSum t fun j _ => hc i j

/-- Positivity on squares of a finite kernel. -/
def Positive {k : ℕ} (K : Fin k → Fin k → ℝ) :=
  ∀ c : Fin k → ℝ, 0 ≤ ∑ i, ∑ j, c i * c j * K i j

/-- The Schur product with this kernel preserves positivity on every initial block. -/
def Multiplier (A : ℕ → ℕ → ℝ) :=
  ∀ {k : ℕ} (K : Fin k → Fin k → ℝ), Positive K →
    Positive (fun i j => K i j * A i j)

lemma rank_one (w : ℝ) (hw : 0 ≤ w) (a : ℕ → ℝ) :
    Multiplier (fun i j => w * (a i * a j)) := by
  intro k K hK c
  convert mul_nonneg hw (hK (fun i => c i * a i)) using 1
  simp only [Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma integrate (f : ℕ → ℕ → ℝ → ℝ)
    (hc : ∀ i j, ContinuousOn (f i j) (Set.Icc 0 1))
    (hp : ∀ x ∈ Set.Icc (0 : ℝ) 1, Multiplier (fun i j => f i j x)) :
    Multiplier (fun i j => ∫ x in (0:ℝ)..1, f i j x) := by
  intro k K hK c
  have h := integral_double univ univ
    (fun (i j : Fin k) x => c i * c j * (K i j * f i j x))
    (fun i j => continuousOn_const.mul (continuousOn_const.mul (hc i j)))
  simp only [intervalIntegral.integral_const_mul] at h
  rw [← h]
  exact intervalIntegral.integral_nonneg zero_le_one fun x hx => hp x hx K hK c

lemma power_positive (A : ℕ → ℕ → ℝ) (hA : Multiplier A) (k n : ℕ) :
    Positive (fun i j : Fin k => A i j ^ n) := by
  induction n with
  | zero =>
    intro c
    have h := sq_nonneg (∑ i, c i)
    rw [sq, Finset.sum_mul] at h
    simpa only [pow_zero, mul_one, Finset.mul_sum] using h
  | succ n ih =>
    simp only [pow_succ]
    exact hA _ ih

lemma exp_positive (A : ℕ → ℕ → ℝ) (hA : Multiplier A) (k : ℕ) :
    Positive (fun i j : Fin k => Real.exp (A i j)) := by
  intro c
  have hs (i j : Fin k) : HasSum
      (fun n : ℕ => c i * c j * (A i j ^ n / n.factorial))
      (c i * c j * Real.exp (A i j)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (A i j)).mul_left (c i * c j)
  have h : HasSum
      (fun n : ℕ => ∑ i, ∑ j, c i * c j * (A i j ^ n / n.factorial))
      (∑ i, ∑ j, c i * c j * Real.exp (A i j)) := by
    apply hasSum_sum
    intro i _
    apply hasSum_sum
    exact fun j _ => hs i j
  rw [← h.tsum_eq]
  refine tsum_nonneg fun n => ?_
  simpa only [mul_div_assoc, Finset.sum_div] using
    div_nonneg (power_positive A hA k n c) (Nat.cast_nonneg (α := ℝ) n.factorial)

end
end MayerRatios.Jacobi.Rod
