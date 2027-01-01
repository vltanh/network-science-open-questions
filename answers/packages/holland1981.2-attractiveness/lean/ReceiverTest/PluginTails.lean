module

public import ReceiverTest.SparseLimit
public import ReceiverTest.ProductBlocks

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Plugin

open Matching

lemma total_variance (n : ℕ) (d : ℝ) (hn : 0 < n) (hd : 0 < d) :
    Integrable (fun Y => ((∑ j, (Y j:ℝ))-n*d)^2) (poissonRow n d) ∧
    (∫ Y, ((∑ j, (Y j:ℝ))-n*d)^2 ∂poissonRow n d) = n*d := by
  have hp : 0 < n*d := by positivity
  have hi : Integrable (fun k : ℕ => ((k:ℝ)-n*d)^2)
      (poissonMeasure (n*d).toNNReal) := by
    rw [integrable_poissonMeasure_iff,Real.coe_toNNReal _ hp.le]
    simp only [Real.norm_eq_abs,abs_pow,sq_abs]
    exact (central_moments _ hp).1.summable
  have he : (∫ k : ℕ, ((k:ℝ)-n*d)^2 ∂poissonMeasure (n*d).toNNReal) = n*d := by
    rw [integral_poissonMeasure,Real.coe_toNNReal _ hp.le]
    simp only [smul_eq_mul]
    exact (central_moments _ hp).1.tsum_eq
  have h := total_law n d hd
  have h₁ := h.integrable_comp hi
  have h₂ := h.integral_comp hi.aestronglyMeasurable
  simp only [Function.comp_def,Nat.cast_sum] at h₁ h₂
  exact ⟨h₁,h₂.trans he⟩

lemma arc_error {n : ℕ} (ω : CellRow n) :
    |arcCount ω.1 - ∑ j, ((∑ i, ω.2 (i,j) : ℕ) : ℝ)| ≤ cellError ω := by
  simp only [arcCount,Nat.cast_sum]
  rw [sum_comm (f := fun i j => arc ω.1 i j),← sum_sub_distrib,cellError,sum_comm
    (f := fun i j => |arc ω.1 i j - ω.2 (i,j)|)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

def good (n d L N T : ℝ) : Prop :=
  |N-T| ≤ L*d ∧ (T-n*d)^2 ≤ L*(n*d)

lemma total_tails (x : Odds) (b : ℕ → ℝ) (R : CellRows)
    [∀ n, IsProbabilityMeasure (R n)] (hc : comparable x b) (hr : cellBounds x b R)
    (B : ℝ) (hB : 0 < B) (ε : ℝ) (he : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ n, 0 < n → degree x n ≤ B →
      (aggregate R n).real {ω | ¬ good n (degree x n) L (arcCount ω.1) (∑ j, (ω.2 j:ℝ))} < ε := by
  obtain ⟨K,hK,h⟩ := hr.2.2
  let L := (K*(1+B)+1)/ε+1
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L,hL,?_⟩
  intro n hn hdb
  let d := degree x n
  have hd : 0 < d := degree_pos hc hn
  let Q := aggregate R n
  have : IsProbabilityMeasure Q := map_probability (R n) _
  let T := fun ω : Row n => ∑ j, (ω.2 j:ℝ)
  let E := {ω : Row n | L*d < |arcCount ω.1 - T ω|}
  let F := {ω : Row n | L*(n*d) < (T ω-n*d)^2}
  have hm : Q.real E ≤ K*(1+B)/L := by
    dsimp only [Q]
    rw [aggregate,map_real]
    refine (markov_event (R n) _ cellError (L*d) (by positivity) (h n).1
      (fun ω => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
      (fun ω hω => (le_of_lt hω).trans (arc_error ω))).trans ?_
    apply (div_le_div_of_nonneg_right (h n).2 (by positivity : 0 ≤ L*d)).trans
    rw [div_le_div_iff₀ (by positivity) hL]
    change K*(d+d^2)*L ≤ K*(1+B)*(L*d)
    have hm' := mul_le_mul_of_nonneg_right (show d ≤ B from hdb)
      (by positivity : 0 ≤ K*L*d)
    linarith only [hm']
  have hf : Q.real F ≤ 1/L := by
    have hy := coupled_counts hr.1 n
    obtain ⟨hi,hv⟩ := total_variance n d hn hd
    have hi' : Integrable (fun ω => (T ω-n*d)^2) Q := hy.integrable_comp hi
    have hv' : (∫ ω, (T ω-n*d)^2 ∂Q) = n*d :=
      (hy.integral_comp hi.aestronglyMeasurable).trans hv
    refine (markov_event Q F _ (L*(n*d)) (by positivity) hi' (fun _ => sq_nonneg _)
      (fun _ hω => le_of_lt hω)).trans_eq ?_
    rw [hv']
    field_simp
  have hsub : {ω : Row n | ¬ good n (degree x n) L (arcCount ω.1) (∑ j, (ω.2 j:ℝ))} ⊆
      E ∪ F := by
    intro ω hω
    change ¬ (|arcCount ω.1-T ω| ≤ L*d ∧ (T ω-n*d)^2 ≤ L*(n*d)) at hω
    change L*d < |arcCount ω.1-T ω| ∨ L*(n*d) < (T ω-n*d)^2
    exact not_and_or.mp hω |>.imp lt_of_not_ge lt_of_not_ge
  apply (measureReal_mono hsub (μ := Q)).trans_lt
  apply (measureReal_union_le _ _).trans_lt
  apply (add_le_add hm hf).trans_lt
  rw [← add_div,div_lt_iff₀ hL]
  unfold L
  rw [mul_add ε,mul_div_cancel₀ _ he.ne']
  linarith

end Plugin

end ReceiverTest
