module

public import ReceiverTest.ProfileLower

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Margins

variable {n : ℕ} (A : Digraph n)

lemma weighted_log {x y : ℝ} (h : x ≠ 0 → y ≠ 0) :
    x * Real.log (x/y) = f x - x*Real.log y := by
  by_cases hx : x = 0
  · simp [hx,f]
  rw [Real.log_div hx (h hx),mul_sub,f]

private lemma incoming_pos (i : Fin n) (hi : 0 < incoming A i) : 0 < arcCount A := by
  rw [← sum_incoming]
  exact hi.trans_le (single_le_sum (fun i _ => in_nonneg A i) (mem_univ i))

lemma full_value :
    fullValue (out A) (incoming A) (arcCount A) ≤ fullSup A := by
  have h₁ : available (out A) (out A) := fun i => ⟨out_nonneg A i,id⟩
  have h₂ : available (incoming A) (fun j => incoming A j/arcCount A) :=
    fun j => ⟨div_nonneg (in_nonneg A j) (arcCount_nonneg A),
      fun h => div_pos h (incoming_pos A j h)⟩
  have h₃ (i) : incoming A i * Real.log (incoming A i/arcCount A) =
      f (incoming A i) - incoming A i * Real.log (arcCount A) :=
    weighted_log fun hi => (incoming_pos A i ((in_nonneg A i).lt_of_ne (Ne.symm hi))).ne'
  exact le_trans (by
    unfold fullValue objective
    simp only [h₃, sum_sub_distrib, ← sum_mul, ← sum_div, sum_incoming]
    have h₄ : arcCount A*(arcCount A/arcCount A) = arcCount A := by
      by_cases he : arcCount A = 0
      · simp [he]
      · rw [mul_div_cancel₀ _ he]
    rw [show (∑ i, out A i) = arcCount A by rfl,h₄]
    unfold f
    linarith) (lower_full A _ _ h₁ h₂)

lemma sender_value (hn : 0 < n) : senderValue (out A) (arcCount A) ≤ senderSup A := by
  have hp : 0 < (n:ℝ) := by positivity
  have h : available (out A) (fun i => out A i/n) :=
    fun i => ⟨div_nonneg (out_nonneg A i) hp.le,fun he => div_pos he hp⟩
  have h₁ (i) : out A i * Real.log (out A i/n) = f (out A i) - out A i*Real.log n :=
    weighted_log fun _ => hp.ne'
  refine le_trans ?_ (lower_sender A _ h)
  unfold senderValue objective
  simp only [h₁,sum_sub_distrib,← sum_div,← sum_mul,Real.log_one,mul_zero,sum_const_zero,add_zero,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,div_mul_cancel₀ _ hp.ne']
  exact le_rfl

def gain (Y : Fin n → ℕ) :=
  2*((∑ j, f (Y j)) - f (∑ j, (Y j:ℝ)) + (∑ j, (Y j:ℝ))*Real.log n)

lemma gain_eq {d : ℝ} (hn : 0 < n) (hd : 0 < d) (Y : Fin n → ℕ) :
    poissonGain d Y = gain Y := by
  have hp : 0 < (n:ℝ) := by positivity
  have h (x : ℝ) : D d x = 2*(f x - x * Real.log d - x + d) := by
    rw [D,weighted_log (fun _ => hd.ne')]
  unfold poissonGain poissonSum gain
  simp only [h,← mul_sum,sum_add_distrib,sum_sub_distrib,← sum_mul,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  rw [D,weighted_log (fun _ => (mul_pos hp hd).ne'),Real.log_mul hp.ne' hd.ne']
  ring

lemma gain_values :
    gain (columnTotals A) =
      2*(fullValue (out A) (incoming A) (arcCount A) - senderValue (out A) (arcCount A)) := by
  simp only [gain,incoming_nat,sum_incoming,fullValue,senderValue]
  ring

end Margins

end ReceiverTest
