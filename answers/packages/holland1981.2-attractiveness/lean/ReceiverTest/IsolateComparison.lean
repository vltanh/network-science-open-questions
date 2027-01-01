module

public import ReceiverTest.IsolatePenalty
public import ReceiverTest.IsolateLower

@[expose] public section

namespace ReceiverTest.Isolate

open Finset Margins MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical

noncomputable section

variable {n : ℕ} {A : Digraph n} {η B : ℝ}

lemma full_le (hm : mutualCount A = 0)
    (h : ∀ (r t : Fin n → ℝ) (a : ℝ),
      (∀ i, 0 < r i) → (∀ i, 0 < t i) → 0 < a →
      likelihood (out A) (incoming A) 0 r t a ≤ B) :
    fullSup A ≤ B := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨⟨u,v,ρ⟩,rfl⟩
  change likelihood (out A) (incoming A) (mutualCount A) (fun i => Real.exp (u i))
    (fun i => Real.exp (v i)) (Real.exp ρ) ≤ B
  rw [hm]
  exact h _ _ _ (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _) (Real.exp_pos _)

lemma sender_le (hm : mutualCount A = 0) (v : Fin n → ℝ)
    (h : ∀ (r : Fin n → ℝ) (a : ℝ), (∀ i, 0 < r i) → 0 < a →
      likelihood (out A) v 0 r (fun _ => 1) a ≤ B) :
    senderSup A ≤ B := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨⟨u,ρ⟩,rfl⟩
  change likelihood (out A) (incoming A) (mutualCount A) (fun i => Real.exp (u i))
    (fun _ => Real.exp 0) (Real.exp ρ) ≤ B
  have hh := h (fun i => Real.exp (u i)) (Real.exp ρ)
    (fun _ => Real.exp_pos _) (Real.exp_pos _)
  rw [hm,Real.exp_zero]
  simpa only [likelihood,Real.log_one,mul_zero] using hh

namespace Thin

variable (h : Thin A η)
include h

lemma full_upper : fullSup A ≤ fullValue (out A) (incoming A) (arcCount A) + 1/2 + 184*η := by
  apply full_le h.empty
  intro r t a hr ht ha
  refine (h.full.likelihood_bound r t a hr ht ha).trans ?_
  have hs : h.full.square ≤ 1+3*η := h.full.square_bound
  change fullValue (out A) (incoming A) (arcCount A) + h.full.square/2 + 182*η ≤ _
  linarith [h.ep]

lemma sender_upper : senderSup A ≤ senderValue (out A) (arcCount A) + 183*η := by
  apply sender_le h.empty (fun _ => arcCount A/n)
  intro r a hr ha
  refine (h.sender.likelihood_bound r (fun _ => 1) a hr (fun _ => one_pos) ha).trans ?_
  change fullValue (out A) (fun _ => arcCount A/n) (arcCount A) +
    h.sender.square/2 + 182*η ≤ _
  rw [uniform_value _ _ h.hn h.pos]
  linarith [h.sender_square]

lemma estimate {d : ℝ} (hd : 0 < d) :
    |receiverGain A - poissonGain d (columnTotals A) - 1| ≤ 512*η := by
  rw [gain_eq h.hn hd,gain_values]
  change |2*(fullSup A-senderSup A) - _ - 1| ≤ _
  rw [abs_le]
  constructor <;> linarith [h.full_lower,h.full_upper,h.sender_upper,sender_value A h.hn,h.ep]

end Thin

end

end ReceiverTest.Isolate
