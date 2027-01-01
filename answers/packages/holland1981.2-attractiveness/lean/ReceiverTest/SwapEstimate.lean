module

public import ReceiverTest.MassSwap

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Transport

variable {n : ℕ} (F : Fin n → Fin n → Prop) (z : Array2 n)

lemma moves_bounds (i j a b : Fin n) {T : ℝ} (hp : 0 < T)
    (hz : ∀ a b, 0 ≤ z a b) (hd : ∀ s t, T/2 ≤ donors F z s t) :
    0 ≤ moves F z i j a b ∧ moves F z i j a b ≤
      (if F i j then 2/T * (z i j*z a b) else 0) := by
  have h := hd i j
  have h₀ : 0 < donors F z i j := by linarith
  have hi := hz i j
  have ha := hz a b
  by_cases he : eligible F i j a b
  · rw [moves, ite_eq_left he, masked]
    split_ifs
    · refine ⟨by positivity, ?_⟩
      calc
        _ ≤ z i j / (T/2) * z a b :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hi (by positivity) h) ha
        _ = _ := by ring
    · simp
  · rw [moves, ite_eq_right he]
    split_ifs <;> constructor <;> positivity

private lemma sum_bounds {w z : Array2 n} {c h : ℝ} (hc : 0 ≤ c)
    (hw : ∀ i j, 0 ≤ w i j ∧ w i j ≤ c * z i j) (hs : ∑ i, ∑ j, z i j ≤ h) :
    0 ≤ ∑ i, ∑ j, w i j ∧ (∑ i, ∑ j, w i j) ≤ c*h := by
  refine ⟨sum_nonneg fun i _ => sum_nonneg fun j _ => (hw i j).1, ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hc)
  simp only [Finset.mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => (hw i j).2

lemma exchange_bounds (i j : Fin n) (hf : ¬F i j) {h T : ℝ}
    (hh : 0 < h) (ht : 12*h ≤ T) (hz : ∀ a b, 0 ≤ z a b)
    (hp : ∀ a b, z i b*z a j = z i j*z a b)
    (hd : ∀ s t, T/2 ≤ donors F z s t)
    (hs : ∑ a, ∑ b, masked F z a b ≤ h)
    (hr : (∑ a, ∑ b, if F i b then z a b else 0) ≤ h)
    (hc : (∑ a, ∑ b, if F a j then z a b else 0) ≤ h) :
    0 ≤ exchange z (moves F z) i j ∧
      |exchange z (moves F z) i j - z i j| ≤ 4*h/T * z i j := by
  have hT : 0 < T := by linarith
  have hi := hz i j
  let c := 2/T * z i j
  have h₀ : 0 ≤ c := by unfold c; positivity
  have h₁ : ∀ a b, 0 ≤ moves F z a b i j ∧
      moves F z a b i j ≤ c * masked F z a b := by
    intro a b
    obtain ⟨h',h''⟩ := moves_bounds F z a b i j hT hz hd
    refine ⟨h',h''.trans_eq ?_⟩
    unfold masked c
    split_ifs <;> ring
  have h₂ : ∀ a b, 0 ≤ moves F z i b a j ∧
      moves F z i b a j ≤ c * (if F i b then z a b else 0) := by
    intro a b
    obtain ⟨h',h''⟩ := moves_bounds F z i b a j hT hz hd
    refine ⟨h',h''.trans_eq ?_⟩
    unfold c
    rw [hp]
    split_ifs <;> ring
  have h₃ : ∀ a b, 0 ≤ moves F z a j i b ∧
      moves F z a j i b ≤ c * (if F a j then z a b else 0) := by
    intro a b
    obtain ⟨h',h''⟩ := moves_bounds F z a j i b hT hz hd
    refine ⟨h',h''.trans_eq ?_⟩
    unfold c
    rw [mul_comm (z a j), hp]
    split_ifs <;> ring
  obtain ⟨hs₁,hs₂⟩ := sum_bounds h₀ h₁ hs
  obtain ⟨hr₁,hr₂⟩ := sum_bounds h₀ h₂ hr
  obtain ⟨hc₁,hc₂⟩ := sum_bounds h₀ h₃ hc
  have hb : c*h ≤ z i j := by
    rw [show c*h = 2*h/T * z i j by unfold c;ring]
    exact mul_le_of_le_one_left hi ((div_le_one hT).mpr (by linarith))
  rw [exchange, moves_sum F z i j (by linarith [hd i j]), masked, ite_eq_right hf,
    show 4*h/T*z i j = 2*(c*h) by unfold c;ring, abs_le]
  exact ⟨by linarith,by linarith,by linarith⟩

end Transport

end ReceiverTest
