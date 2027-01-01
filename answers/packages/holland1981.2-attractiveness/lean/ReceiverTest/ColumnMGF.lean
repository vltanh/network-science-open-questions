module

public import ReceiverTest.Poisson
public import Mathlib.Probability.Moments.Basic

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace ColumnCenter

variable {Ω : Type} [MeasurableSpace Ω]

def mgfEstimate (P : Measure Ω) (Z : Ω → ℝ) (a : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ 1 → Integrable (fun ω => Real.exp (t*Z ω)) P ∧
    mgf Z P t ≤ Real.exp (a*t^2)

private lemma exp_ineq {t : ℝ} (h : |t| ≤ 1) : Real.exp t - 1 - t ≤ t^2 := by
  have hp := Real.norm_exp_sub_one_sub_id_le (x := t) (by rwa [Real.norm_eq_abs])
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sq_abs] at hp
  exact (le_abs_self _).trans hp

lemma mgf_increase {P : Measure Ω} {Z : Ω → ℝ} {a b : ℝ}
    (h : mgfEstimate P Z a) (hab : a ≤ b) : mgfEstimate P Z b := by
  intro t ht
  exact ⟨(h t ht).1, (h t ht).2.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hab (sq_nonneg _)))⟩

lemma bernoulli_bound {P : Measure Ω} [IsProbabilityMeasure P] (X : Ω → ℝ)
    (p : ℝ) (hh : ∀ ω, X ω = 0 ∨ X ω = 1) (hi : Integrable X P)
    (he : (∫ ω, X ω ∂P) = p) : mgfEstimate P (fun ω => X ω-p) p := by
  have hp : 0 ≤ p := he ▸ integral_nonneg (fun ω => by rcases hh ω with h|h <;> simp [h])
  intro t ht
  have h₀ : (fun ω => Real.exp (t*(X ω-p))) =
      (fun ω => Real.exp (-(t*p)) * (1+(Real.exp t-1)*X ω)) := by
    funext ω
    rcases hh ω with h|h
    · simp [h]
    · rw [h, mul_sub, mul_one, mul_one, add_sub_cancel,sub_eq_neg_add,Real.exp_add]
  have h₁ : Integrable (fun ω => 1+(Real.exp t-1)*X ω) P :=
    (integrable_const 1).add (hi.const_mul _)
  unfold mgf
  rw [h₀]
  refine ⟨h₁.const_mul _,?_⟩
  rw [integral_const_mul,integral_add (integrable_const 1) (hi.const_mul _),integral_const_mul,he,
    integral_const,probReal_univ,one_smul]
  calc
    _ ≤ Real.exp (-(t*p)) * Real.exp ((Real.exp t-1)*p) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((Real.exp t-1)*p)])
        (Real.exp_pos _).le
    _ ≤ Real.exp (p*t^2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right (exp_ineq ht) hp])

private lemma poisson_mgf (d t : ℝ) (hd : 0 < d) :
    HasSum (fun k : ℕ => prob d k * Real.exp (t*((k:ℝ)-d)))
      (Real.exp (d*(Real.exp t - 1 - t))) := by
  have he := ((poissonMean (d*Real.exp t) (by positivity)).1).mul_left
    (Real.exp (d*(Real.exp t - 1 - t)))
  rw [mul_one] at he
  refine he.congr_fun fun k => ?_
  symm
  unfold prob
  rw [mul_pow,← Real.exp_natCast_mul]
  calc
    _ = d^k / (k.factorial:ℝ) * Real.exp
        (d*(Real.exp t-1-t) + -(d*Real.exp t) + (k:ℝ)*t) := by
          rw [Real.exp_add,Real.exp_add]; ring
    _ = _ := by
      rw [show d*(Real.exp t-1-t) + -(d*Real.exp t) + (k:ℝ)*t = -d+t*((k:ℝ)-d)
        by ring,Real.exp_add]
      ring

lemma poisson_bound {P : Measure Ω} (Y : Ω → ℕ) (d : ℝ)
    (hd : 0 < d) (hl : HasLaw Y (poissonMeasure d.toNNReal) P) :
    mgfEstimate P (fun ω => (Y ω:ℝ)-d) d := by
  intro t ht
  have h := poisson_mgf d t hd
  let F : ℕ → ℝ := fun k => Real.exp (t*((k:ℝ)-d))
  have hi : Integrable F (poissonMeasure d.toNNReal) := by
    rw [integrable_poissonMeasure_iff,Real.coe_toNNReal _ hd.le]
    simp only [F,Real.norm_eq_abs,Real.abs_exp]
    exact h.summable
  have he : (∫ k, F k ∂poissonMeasure d.toNNReal) = Real.exp (d*(Real.exp t - 1 - t)) := by
    rw [integral_poissonMeasure,Real.coe_toNNReal _ hd.le]
    simp only [smul_eq_mul,F]
    exact h.tsum_eq
  exact ⟨hl.integrable_comp hi, (hl.integral_comp hi.aestronglyMeasurable).trans_le
    (he.trans_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (exp_ineq ht) hd.le)))⟩

lemma sum_mgf_bound {ι : Type} [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) (a : ι → ℝ) (h : iIndepFun X P) (hm : ∀ i, Measurable (X i))
    (he : ∀ i, mgfEstimate P (X i) (a i)) (s : Finset ι) :
    mgfEstimate P (fun ω => ∑ i ∈ s, X i ω) (∑ i ∈ s, a i) := by
  intro t ht
  rw [show (fun ω => ∑ i ∈ s, X i ω) = ∑ i ∈ s, X i by
    funext ω; rw [Finset.sum_apply]]
  refine ⟨h.integrable_exp_mul_sum hm (fun i _ => (he i t ht).1),?_⟩
  rw [h.mgf_sum hm,sum_mul,Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg) (fun i _ => (he i t ht).2)

end ColumnCenter

end ReceiverTest
