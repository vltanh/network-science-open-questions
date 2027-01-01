module

public import ReceiverTest.CoupledLaw
public import ReceiverTest.LogSeries

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Matching

private lemma poisson_mean (x : ℝ) (hx : 0 < x) :
    Integrable (fun k : ℕ => (k:ℝ)) (poissonMeasure x.toNNReal) ∧
    (∫ k : ℕ, (k:ℝ) ∂poissonMeasure x.toNNReal) = x := by
  have h := prob_first x hx
  constructor
  · rw [integrable_poissonMeasure_iff,Real.coe_toNNReal _ hx.le]
    simp only [Real.norm_natCast]
    exact h.summable
  · rw [integral_poissonMeasure,Real.coe_toNNReal _ hx.le]
    simp only [smul_eq_mul]
    exact h.tsum_eq

private lemma binary_distance {Ω : Type} [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Bool) (Y : Ω → ℕ) (hi : Integrable (fun ω => (Y ω:ℝ)) μ) :
    Integrable (fun ω => |(if A ω then 1 else 0 : ℝ) - Y ω|) μ ∧
    (∫ ω, |(if A ω then 1 else 0 : ℝ) - Y ω| ∂μ) =
      (∫ ω, (Y ω:ℝ) ∂μ) - μ.real {ω | A ω = true} + 2*μ.real {ω | A ω = true ∧ Y ω = 0} := by
  let S := {ω | A ω = true}
  let T := {ω | A ω = true ∧ Y ω = 0}
  have hs := (Set.to_countable S).measurableSet
  have ht := (Set.to_countable T).measurableSet
  have he : (fun ω => |(if A ω then 1 else 0 : ℝ) - Y ω|) =
      fun ω => (Y ω:ℝ) - S.indicator (1 : Ω → ℝ) ω + 2 * T.indicator (1 : Ω → ℝ) ω := by
    funext ω
    by_cases h : A ω = true
    · cases hY : Y ω with
      | zero => norm_num [Set.indicator,S,T,h,hY]
      | succ k =>
        have h' : 1-(↑(k+1):ℝ) ≤ 0 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
        rw [ite_eq_left h,abs_of_nonpos h']
        simp [Set.indicator,S,T,h,hY]
    · simp [Set.indicator,S,T,h]
  have h₁ : Integrable (fun ω => (Y ω:ℝ) - S.indicator (1 : Ω → ℝ) ω) μ :=
    hi.sub ((integrable_const 1).indicator hs)
  have h₂ : Integrable (fun ω => 2*T.indicator (1 : Ω → ℝ) ω) μ := ((integrable_const (1:ℝ)).indicator (μ := μ) ht).const_mul 2
  rw [he]
  refine ⟨h₁.add h₂,?_⟩
  have hS : Integrable (S.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator hs
  rw [integral_add h₁ h₂,integral_sub hi hS,integral_const_mul,
    integral_indicator_one hs,integral_indicator_one ht]

variable {n : ℕ} (x : Fin n → ℝ) (b : ℝ)

lemma count_mean (i j : Fin n) (hi : 0 < x i) :
    Integrable (fun ω => (counts ω (i,j):ℝ)) (experiment x b) ∧
    (∫ ω, (counts ω (i,j):ℝ) ∂experiment x b) = x i := by
  have hm : HasLaw (fun ω => counts ω (i,j)) (poissonMeasure (x i).toNNReal) (experiment x b) :=
    (measurePreserving_eval (fun e : Sites n => poissonMeasure (x e.1).toNNReal) (i,j)).hasLaw.comp
      (show HasLaw counts (matrixLaw x) (experiment x b) from
        ⟨(measurable_of_countable _).aemeasurable,counts_law x b⟩)
  obtain ⟨h₁,h₂⟩ := poisson_mean (x i) hi
  exact ⟨hm.integrable_comp h₁,(hm.integral_comp h₁.aestronglyMeasurable).trans h₂⟩

def difference (i j : Fin n) (w : Draws n) :=
  |arc (observation x b w) i j - counts w (i,j)|

lemma discrepancy (hx : ∀ i, 0 < x i ∧ 0 < b) (i j : Fin n) (h : i ≠ j) :
    Integrable (difference x b i j) (experiment x b) ∧
    (∫ w, difference x b i j w ∂experiment x b) ≤
      x i - arcProb (x i) (x j) b +
      2*(max 0 (baseRate x b i j - chance (x i)) + mutualRate x b i * baseRate x b j i) := by
  obtain ⟨hi,hj⟩ := count_mean x b i j (hx i).1
  obtain ⟨he,hs⟩ := binary_distance (experiment x b) (fun w => observation x b w i j)
    (fun w => counts w (i,j)) hi
  unfold difference
  simp only [arc,ite_eq_right h]
  rw [hj,cell_arc x b hx i j h] at hs
  exact ⟨he,hs.trans_le (by linarith only [extra_arc x b hx i j h])⟩

lemma diagonal_error (hx : ∀ i, 0 < x i ∧ 0 < b) (i : Fin n) :
    Integrable (difference x b i i) (experiment x b) ∧
    (∫ w, difference x b i i w ∂experiment x b) = x i := by
  unfold difference
  simpa [arc] using count_mean x b i i (hx i).1

end Matching

end ReceiverTest
