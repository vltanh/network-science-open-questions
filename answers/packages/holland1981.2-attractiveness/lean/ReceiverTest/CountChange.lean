module

public import ReceiverTest.FixedMutual
public import ReceiverTest.DirectedDraw

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Margins

variable {n : ℕ}

lemma gain_change (Y V : Fin n → ℕ) (hn : 0 < n)
    (hy : (∑ i, (Y i:ℝ)) ≤ (n:ℝ)^3) (hv : (∑ i, (V i:ℝ)) ≤ (n:ℝ)^3) :
    |gain V - gain Y| ≤ 14*(1+Real.log n)*∑ i, |(V i:ℝ)-Y i| := by
  let E := ∑ i, |(V i:ℝ)-Y i|
  have h₀ : 0 ≤ E := sum_nonneg fun _ _ => abs_nonneg _
  have hl := log_n hn
  have h₁ : |(∑ i, f (V i))-(∑ i, f (Y i))| ≤ (1+3*Real.log n)*E := by
    rw [← sum_sub_distrib]
    unfold E
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => f_perturb ?_ ?_)
    · exact (single_le_sum (fun i _ => Nat.cast_nonneg (V i)) (mem_univ i)).trans hv
    · exact (single_le_sum (fun i _ => Nat.cast_nonneg (Y i)) (mem_univ i)).trans hy
  have h₂ : |(∑ i, (V i:ℝ)) - (∑ i, (Y i:ℝ))| ≤ E := by
    rw [← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have h₃ : |f (∑ i, (V i:ℝ)) - f (∑ i, (Y i:ℝ))| ≤ (1+3*Real.log n)*E := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 1+3*Real.log n))
    rw [← Nat.cast_sum,← Nat.cast_sum]
    exact f_perturb (by simpa using hv) (by simpa using hy)
  have h₄ := mul_le_mul_of_nonneg_right (abs_le.mp h₂).1 hl
  have h₅ := mul_le_mul_of_nonneg_right (abs_le.mp h₂).2 hl
  unfold gain
  rw [abs_le]
  change -(14*(1+Real.log n)*E) ≤ _ ∧ _ ≤ 14*(1+Real.log n)*E
  constructor <;> linarith only [h₄,h₅,h₀,mul_nonneg hl h₀,(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₃).1,(abs_le.mp h₃).2]

def rowSums (Y : Matching.Sites n → ℕ) (i : Fin n) := ∑ j, Y (i,j)
def colSums (Y : Matching.Sites n → ℕ) (j : Fin n) := ∑ i, Y (i,j)

lemma mismatch_nonneg (ω : CellRow n) : 0 ≤ cellError ω :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

lemma column_error (ω : CellRow n) :
    ∑ i, |(columnTotals ω.1 i : ℝ) - colSums ω.2 i| ≤ cellError ω := by
  rw [cellError,sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [incoming_nat,incoming,colSums,Nat.cast_sum,← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

lemma row_error (ω : CellRow n) (i : Fin n) :
    |out ω.1 i - rowSums ω.2 i| ≤ cellError ω := by
  rw [out,rowSums,Nat.cast_sum,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (single_le_sum
    (f := fun i => ∑ j, |arc ω.1 i j - ω.2 (i,j)|)
    (fun i _ => sum_nonneg fun j _ => abs_nonneg _) (mem_univ i))

lemma margin_bounds (ω : CellRow n) {r : ℝ} (he : cellError ω ≤ r)
    (hu : ∀ i, (rowSums ω.2 i : ℝ) ≤ 2*r)
    (hv : ∀ j, (colSums ω.2 j : ℝ) ≤ 2*r) :
    validMargin ω.1 (3*r) := by
  intro i
  have hi := (abs_le.mp ((row_error ω i).trans he)).2
  have hj := (single_le_sum (f := fun j => |(columnTotals ω.1 j : ℝ)-colSums ω.2 j|)
    (fun _ _ => abs_nonneg _) (mem_univ i)).trans ((column_error ω).trans he)
  rw [incoming_nat] at hj
  change out ω.1 i ≤ _ ∧ incoming ω.1 i ≤ _
  constructor <;> linarith [(abs_le.mp hj).2,hu i,hv i]

end Margins

end ReceiverTest
