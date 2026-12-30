module

public import MayerRatios.ChordTest

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open MayerRatios.Tree Soft

namespace TreeBound

private lemma sum_loss {ι : Type} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    1 - ∏ i, p i ≤ ∑ i, (1-p i) := by
  suffices ∀ s : Finset ι, 1 - ∏ i ∈ s, p i ≤ ∑ i ∈ s, (1-p i) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    have h := prod_le_one₀ (s := s) (f := p) (fun i _ => (hp i).1) (fun i _ => (hp i).2)
    linarith only [ih,mul_nonneg (sub_nonneg.mpr (hp i).2) (sub_nonneg.mpr h)]

lemma miss {d n : ℕ} {f : Space d → ℝ} (hf : Repulsive f) (t : Tree (Fin n)) :
    1 - t.integralWeight f ≤ (n:ℝ)^2 * Real.sqrt (energy f / mass f ^ 3) := by
  have := sample_prob (Fin n) hf
  let loss := fun (e : Fin n × Fin n) (z : Fin n → Draw d) => 1 - t.pair f z e.1 e.2
  have hi (e) : Integrable (loss e) (sample (Fin n) f) :=
    (integrable_const 1).sub (unit_int (t.pair_meas hf e.1 e.2)
      (fun z => t.pair_range hf z e.1 e.2))
  have hu (z) : 1 - t.weight f z ≤ ∑ e, loss e z := by
    unfold Tree.weight
    simpa only [Fintype.prod_prod_type,loss] using
      sum_loss (fun e : Fin n × Fin n => t.pair f z e.1 e.2)
        (fun e => t.pair_range hf z e.1 e.2)
  have h := integral_mono ((integrable_const 1).sub (t.weight_int hf))
    (integrable_finsetSum _ (fun e _ => hi e)) hu
  simp only [Pi.sub_apply,integral_sub (integrable_const _) (t.weight_int hf),integral_const,
    measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,integral_finsetSum _ (fun e _ => hi e)] at h
  refine h.trans ((sum_le_sum fun e _ => pair_loss hf t e.1 e.2).trans ?_)
  simp [sq]

end TreeBound

/-- Loss relative to the Cayley value at each fixed order. -/
theorem cayleyLoss {d : ℕ} (_hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) (n : ℕ) :
    let A := (n+1:ℝ)^n / (n+1).factorial
    let T₄ := energy f / mass f ^ 3
    0 ≤ A - rooted f n ∧ A - rooted f n ≤ n^2 * Real.sqrt T₄ * A := by
  intro A T₄
  have ha : A = (∑ _t : Tree (Fin n), (1:ℝ)) / n.factorial := (free_count n).symm
  rw [ha,rooted,tsum_fintype,← sub_div,← sum_sub_distrib]
  constructor
  · exact div_nonneg (sum_nonneg fun t _ => sub_nonneg.mpr (t.integral_range hf).2)
      (by positivity)
  rw [← mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun t _ => ?_) (by positivity)
  rw [mul_one]
  exact TreeBound.miss hf t

end
end MayerRatios
