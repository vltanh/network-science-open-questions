module

public import ReceiverTest.Scale
public import ReceiverTest.ThresholdNormal
public import ReceiverTest.ThresholdSmall

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

variable {P : Rows} [∀ n, IsProbabilityMeasure (P n)] {x : Odds} {k : ℕ → ℕ}

def referenceError (n : ℕ) :=
  kolmogorov (fun t => chiCDF (n-1) (n + Real.sqrt n*t)) (fun t => normalCDF (t/Real.sqrt 2))

def fittedError (x : Odds) (P : Rows) (v : ℝ) (n : ℕ) :=
  kolmogorov (fun t => receiverCDF (P n) (n * phi (degree x n) + Real.sqrt n*t))
    (fun t => normalCDF (t/Real.sqrt v))

def referenceGap (P : Rows) (n : ℕ) := kolmogorov (receiverCDF (P n)) (chiCDF (n-1))

lemma receiver_unit (n : ℕ) : unitValued (receiverCDF (P n)) :=
  unit_probability (P n) (fun t => {ω | receiverGain ω.1 ≤ t})

lemma reference_bound (n : ℕ) (t : ℝ) :
    |chiCDF (n-1) (n+Real.sqrt n*t) - normalCDF (t/Real.sqrt 2)| ≤ referenceError n :=
  kol_bound (F := fun a => chiCDF (n-1) (n+Real.sqrt n*a)) (G := fun a => normalCDF (a/Real.sqrt 2))
    (fun _ => chi_unit _ _) (fun _ => normal_unit _) _

lemma fitted_bound (x : Odds) (P : Rows) [∀ n, IsProbabilityMeasure (P n)] (v : ℝ)
    (n : ℕ) (t : ℝ) :
    |receiverCDF (P n) (n*phi (degree x n)+Real.sqrt n*t) -
      normalCDF (t/Real.sqrt v)| ≤ fittedError x P v n :=
  kol_bound (F := fun a => receiverCDF (P n) (n*phi (degree x n)+Real.sqrt n*a))
    (G := fun a => normalCDF (a/Real.sqrt v))
    (fun _ => receiver_unit _ _) (fun _ => normal_unit _) _

lemma gap_bound (P : Rows) [∀ n, IsProbabilityMeasure (P n)] (n : ℕ) (t : ℝ) :
    |receiverCDF (P n) t - chiCDF (n-1) t| ≤ referenceGap P n :=
  kol_bound (receiver_unit n) (chi_unit _) t

lemma standard_from_gap (hgap : Tendsto (referenceGap P) atTop (𝓝 0)) :
    Tendsto (fun n => receiverCDF (P n) n) atTop (𝓝 (1/2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hh : Tendsto (fun n => referenceGap P n + referenceError n) atTop (𝓝 0) := by
    simpa only [referenceError,zero_add] using hgap.add chiNormal
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
  apply Eventually.of_forall
  intro n
  have h := reference_bound n 0
  rw [mul_zero,add_zero,zero_div,normal_zero] at h
  rw [Real.norm_eq_abs]
  exact (abs_sub_le _ (chiCDF (n-1) n) _).trans (add_le_add (gap_bound P n n) h)

lemma forced_normal {v : ℝ} (hk : Tendsto k atTop atTop)
    (hfit : Tendsto (fun i => fittedError x P v (k i)) atTop (𝓝 0))
    (hgap : Tendsto (referenceGap P) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun i => normalCDF ((displacement x (k i)+t)/Real.sqrt 2))
      atTop (𝓝 (normalCDF (t/Real.sqrt v))) := by
  have hh : Tendsto (fun i => fittedError x P v (k i)+referenceGap P (k i)+referenceError (k i))
      atTop (𝓝 0) := by
    simpa only [referenceError,zero_add,Function.comp_def] using (hfit.add (hgap.comp hk)).add (chiNormal.comp hk)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
  apply Eventually.of_forall
  intro i
  let n := k i
  have h₁ := reference_bound n (displacement x n+t)
  rw [displacement_identity] at h₁
  have h₂ := gap_bound P n (n*phi (degree x n) + Real.sqrt n*t)
  have h₃ := fitted_bound x P v n t
  rw [Real.norm_eq_abs,abs_le]
  change - (fittedError x P v n + referenceGap P n + referenceError n) ≤
    normalCDF ((displacement x n+t)/Real.sqrt 2) - normalCDF (t/Real.sqrt v) ∧ _
  dsimp only [n] at *
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,
    (abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2]

lemma normal_agreement {v : ℝ} (hk : Tendsto k atTop atTop) (hv : 0 < v)
    (hfit : Tendsto (fun i => fittedError x P v (k i)) atTop (𝓝 0))
    (hgap : Tendsto (referenceGap P) atTop (𝓝 0)) :
    Tendsto (fun i => displacement x (k i)) atTop (𝓝 0) ∧ v = 2 := by
  have h₀ := forced_normal hk hfit hgap 0
  simp only [add_zero,zero_div] at h₀
  have ht : Tendsto (fun i => displacement x (k i)/Real.sqrt 2) atTop (𝓝 0) := by
    rw [tendsto_order]
    exact ⟨fun a ha => (h₀.eventually_const_lt (normal_strict ha)).mono
      fun _ h => normal_strict.lt_iff_lt.mp h,
      fun a ha => (h₀.eventually_lt_const (normal_strict ha)).mono
        fun _ h => normal_strict.lt_iff_lt.mp h⟩
  have hs : Tendsto (fun i => displacement x (k i)) atTop (𝓝 0) := by
    simpa only [div_mul_cancel₀ _ (by positivity : Real.sqrt 2 ≠ 0),zero_mul]
      using ht.mul_const (Real.sqrt 2)
  refine ⟨hs,?_⟩
  have h₁ := forced_normal hk hfit hgap 1
  have h₂ := (normal_cont.tendsto _).comp ((hs.add_const 1).div_const (Real.sqrt 2))
  have he := normal_strict.injective (tendsto_nhds_unique h₁ h₂)
  rw [zero_add,one_div,one_div,inv_inj,Real.sqrt_inj hv.le (by norm_num)] at he
  exact he

end ReceiverTest
