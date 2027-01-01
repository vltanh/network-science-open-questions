module

public import ReceiverTest.TailControl
public import ReceiverTest.MatrixPoisson
public import ReceiverTest.CenteredMoments

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Margins

open Matching

private lemma poisson_sixth (d : ℝ) (hd : 0 < d) :
    Integrable (fun k : ℕ => ((k:ℝ)-d)^6) (poissonMeasure d.toNNReal) ∧
    (∫ k : ℕ, ((k:ℝ)-d)^6 ∂poissonMeasure d.toNNReal) = 15*d^3+25*d^2+d := by
  have h := (central_moments d hd).2.2
  constructor
  · rw [integrable_poissonMeasure_iff,Real.coe_toNNReal _ hd.le]
    have he (k : ℕ) : ‖((k:ℝ)-d)^6‖ = ((k:ℝ)-d)^6 := by
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    simp_rw [he]
    exact h.summable
  · rw [integral_poissonMeasure,Real.coe_toNNReal _ hd.le]
    simp only [smul_eq_mul]
    exact h.tsum_eq

lemma centered_sixth {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℕ) (d : ℝ) (hd : 0 < d) (hl : HasLaw Y (poissonMeasure d.toNNReal) P) :
    Integrable (fun ω => ((Y ω:ℝ)-d)^6) P ∧
    (∫ ω, ((Y ω:ℝ)-d)^6 ∂P) = 15*d^3+25*d^2+d := by
  obtain ⟨hi,he⟩ := poisson_sixth d hd
  exact ⟨hl.integrable_comp hi,(hl.integral_comp hi.aestronglyMeasurable).trans he⟩

private lemma bounded_sixth {d B : ℝ} (hd : 0 ≤ d) (hb : d ≤ B) (hB : 1 ≤ B) :
    15*d^3+25*d^2+d ≤ 41*B^3 := by
  linarith only [pow_le_pow_left₀ hd hb 3,pow_le_pow_left₀ hd hb 2,
    pow_le_pow_right₀ hB (by norm_num : 2 ≤ 3),le_self_pow₀ hB (by norm_num : (3:ℕ) ≠ 0),hb]

variable {n : ℕ}

lemma fluctuation_bound (R : Measure (CellRow n)) (x : Fin n → ℝ)
    (hl : R.map Prod.snd = matrixLaw x)
    (hn : 0 < n) (hx : ∀ i, 0 < x i) {B : ℝ} (hB : 1 ≤ B)
    (hu : ∀ i, n*x i ≤ B) (hv : ∑ i, x i ≤ B) :
    Integrable (fun ω => fluctuations x ω.2) R ∧
      (∫ ω, fluctuations x ω.2 ∂R) ≤ 82*B^3 := by
  have hm : HasLaw Prod.snd (matrixLaw x) R := ⟨measurable_snd.aemeasurable,hl⟩
  let d := ∑ i, x i
  have hp : 0 < (n:ℝ) := by positivity
  have hd : 0 < d := sum_pos (fun i _ => hx i) ⟨⟨0,hn⟩,mem_univ _⟩
  have hrow (i) := centered_sixth R (fun ω => rowSums ω.2 i) (n*x i) (mul_pos hp (hx i))
    ((matrix_rows x (fun k => (hx k).le) i).comp hm)
  have hcol (i) := centered_sixth R (fun ω => colSums ω.2 i) d hd
    ((matrix_cols x (fun k => (hx k).le) i).comp hm)
  let g := fun i (ω : CellRow n) => (rowDeviation x ω.2 i)^6 + (colDeviation x ω.2 i)^6
  have hi (i) : Integrable (g i) R := (hrow i).1.add (hcol i).1
  have hs (i) : (∫ ω, g i ω ∂R) ≤ 82*B^3 := by
    unfold g rowDeviation colDeviation
    rw [integral_add (hrow i).1 (hcol i).1,(hrow i).2,(hcol i).2]
    linarith only [bounded_sixth (mul_pos hp (hx i)).le (hu i) hB, bounded_sixth hd.le hv hB]
  refine ⟨(integrable_finsetSum univ (fun i _ => hi i)).div_const n,?_⟩
  change (∫ ω, (∑ i, g i ω)/n ∂R) ≤ _
  rw [integral_div,integral_finsetSum univ (fun i _ => hi i),div_le_iff₀ hp]
  simpa [mul_comm] using sum_le_sum (s := univ) (fun i _ => hs i)

end Margins

end ReceiverTest
