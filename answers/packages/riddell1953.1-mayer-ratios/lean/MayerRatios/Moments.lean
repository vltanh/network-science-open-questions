module

public import MayerRatios.Averaging

@[expose] public section

namespace MayerRatios.Tree

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {d : ℕ} {f : Space d → ℝ}

/-- The total one-leaf acceptance probability, summed over the possible parents. -/
def intensity (t : Tree ι) (f : Space d → ℝ) (z : ι → Draw d) :=
  ∑ q, ∫ y, t.insertFactor f z q y ∂draw f

lemma moment_one (t : Tree ι) (z : ι → Draw d) :
    (∑ p, avg f ((t.attach p).weight f) z) = t.weight f z * t.intensity f z := by
  simp only [intensity,avg,weight_attach,integral_const_mul,mul_sum]

private lemma two_at (t : Tree ι) (hf : Repulsive f) (z : ι → Draw d)
    (p q : Option ι) (w : Draw d) :
    (t.attach p).weight f (extend z w) * (∫ y, t.insertFactor f z q y ∂draw f) ≤
      avg f ((t.twice p q).weight f) (extend z w) +
      t.weight f z * ∫ y, t.insertFactor f z q y * t.clash f z p q w y ∂draw f := by
  rw [avg,← integral_const_mul,← integral_const_mul,
    ← integral_add ((t.twice p q).fixed_int hf _) ((t.clash_int hf z p q w).const_mul _)]
  refine integral_mono_ae ((t.factor_int hf z q).const_mul _)
    (((t.twice p q).fixed_int hf _).add ((t.clash_int hf z p q w).const_mul _)) ?_
  filter_upwards [no_tie (f := f) w] with y hy
  rw [weight_attach,mul_assoc]
  refine (t.two_factor hf z p q w y hy).trans (add_le_add_right ?_ _)
  apply mul_le_mul_of_nonneg_left _ (t.weight_range hf z).1
  rw [mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg (t.factor_range hf z q y).1
    (t.clash_range hf z p q w y).1) (t.factor_range hf z p w).2

private lemma one_at (t : Tree ι) (hf : Repulsive f) (z : ι → Draw d)
    (p : Option ι) (w : Draw d) :
    (t.attach p).weight f (extend z w) * t.intensity f z ≤
      (∑ q, avg f ((t.twice p q).weight f) (extend z w)) + 3*t.weight f z := by
  rw [intensity,mul_sum]
  refine le_trans (sum_le_sum fun q _ => t.two_at hf z p q w) ?_
  rw [sum_add_distrib, ← mul_sum,mul_comm (3:ℝ)]
  apply add_le_add_right
  by_cases hz : t.weight f z = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_left (t.clash_bound hf z hz p w) (t.weight_range hf z).1

private lemma avg_one (t : Tree ι) (hf : Repulsive f) (z : ι → Draw d) (p : Option ι) :
    avg f ((t.attach p).weight f) z * t.intensity f z ≤
      (∑ q, avg f (avg f ((t.twice p q).weight f)) z) + 3*t.weight f z := by
  have := draw_prob hf
  have hi := fun (q : Option ι) (_ : q ∈ univ) => (t.twice p q).avg_fixed_int hf z
  have h := integral_mono (((t.attach p).fixed_int hf z).mul_const (t.intensity f z))
    ((integrable_finsetSum _ hi).add (integrable_const _)) (t.one_at hf z p)
  simp only [Pi.add_apply] at h
  rw [integral_mul_const,integral_add (integrable_finsetSum _ hi) (integrable_const _),
    integral_finsetSum _ hi] at h
  simpa only [integral_const,probReal_univ,one_smul] using! h

lemma moment_two (t : Tree ι) (hf : Repulsive f) (z : ι → Draw d) :
    t.weight f z * (t.intensity f z)^2 ≤
      (∑ p, ∑ q, avg f (avg f ((t.twice p q).weight f)) z) +
        (Fintype.card (Option ι) : ℝ) * (3*t.weight f z) := by
  have h := sum_le_sum (s := univ) fun p _ => t.avg_one hf z p
  rw [← sum_mul,moment_one,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_assoc,← sq] at h
  exact h


/-- Integrate the nonnegative square of the centered insertion intensity. -/
lemma squares (t : Tree ι) (hf : Repulsive f) (x : ℝ) :
    2*x * (∑ p, (t.attach p).integralWeight f) ≤
      (x^2 + 3*(Fintype.card (Option ι) : ℝ)) * t.integralWeight f +
      ∑ p, ∑ q, (t.twice p q).integralWeight f := by
  let n : ℝ := Fintype.card (Option ι)
  have first (p : Option ι) (_ : p ∈ univ) := avg_int hf ((t.attach p).weight_int hf)
  have second (p q : Option ι) (_ : q ∈ univ) :=
    avg_int hf (avg_int hf ((t.twice p q).weight_int hf))
  have pair (p : Option ι) (_ : p ∈ univ) := integrable_finsetSum _ (second p)
  have h₁ := (integrable_finsetSum _ first).const_mul (2*x)
  have h₂ := (t.weight_int hf).const_mul (x^2+3*n)
  have h₃ := integrable_finsetSum _ pair
  have h := integral_mono h₁ (h₂.add h₃) (fun z => by
    simp only [Pi.add_apply,moment_one]
    have hh := t.moment_two hf z
    change _ ≤ _ + n * _ at hh
    linarith only [hh,mul_nonneg (t.weight_range hf z).1 (sq_nonneg (x-t.intensity f z))])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_finsetSum _ first, integral_add h₂ h₃, integral_const_mul,
    integral_finsetSum _ pair] at h
  simp_rw [integral_finsetSum _ (second _),avg_eq hf (avg_int hf (weight_int _ hf)),
    avg_eq hf (weight_int _ hf)] at h
  exact h

end
end MayerRatios.Tree
