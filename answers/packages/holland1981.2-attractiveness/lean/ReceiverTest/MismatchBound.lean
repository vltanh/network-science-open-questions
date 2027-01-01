module

public import ReceiverTest.Mismatch

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Matching

private lemma chance_lower {x : ℝ} (hx : 0 < x) : x-x^2 ≤ chance x := by
  have h : Real.exp (-x) ≤ 1/(x+1) := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp x)
  have hp : x-x^2 ≤ 1-1/(x+1) := by
    rw [le_sub_comm,div_le_iff₀ (by positivity)]
    nlinarith [show 0 < x^3 by positivity]
  exact hp.trans (sub_le_sub_left h _)

private lemma rate_upper {x y b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) :
    arcProb x y b ≤ x*(1+b*y) := by
  unfold arcProb
  apply div_le_self (by positivity)
  linarith [show 0 ≤ b*x*y by positivity]

private lemma rate_lower {x y b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) :
    x-arcProb x y b ≤ x*(x+y+b*x*y) := by
  unfold arcProb
  have ht := show 0 ≤ b*x*y by positivity
  have h : x - x*(1+b*y)/(1+x+y+b*x*y) =
      (x*(x+y+b*x*y)-b*x*y)/(1+x+y+b*x*y) := by field_simp; ring
  rw [h]
  exact (div_le_div_of_nonneg_right (sub_le_self _ ht) (by positivity)).trans
    (div_le_self (by positivity) (by linarith))

def rateBound (C : ℝ) := 2+C^3 + 2*((1+C)+C*(1+C^3))

lemma mismatch_bound {n : ℕ} (x : Fin n → ℝ) (b : ℝ)
    (hx : ∀ i, 0 < x i ∧ 0 < b) {C B : ℝ} (hb : b ≤ C)
    (hm : ∀ i, x i ≤ B) (hs : B ≤ C^2)
    (i j : Fin n) (h : i ≠ j) :
    (∫ w, difference x b i j w ∂experiment x b) ≤ rateBound C * B^2 := by
  obtain ⟨hi,hb'⟩ := hx i
  have hB := hi.trans_le (hm i)
  have hC := hb'.trans_le hb
  have e₁ (i j) : baseRate x b i j ≤ x i*(1+b*B) := by
    have h₁ : 0 ≤ if i < j then x j else 0 := by split; exact (hx j).1.le; exact le_rfl
    have h₂ : (if i < j then x j else 0) ≤ B := by split; exact hm j; exact hB.le
    exact (rate_upper (hx i).1.le h₁ hb'.le).trans
      (mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left h₂ hb'.le]) (hx i).1.le)
  have h₁ : x i - arcProb (x i) (x j) b ≤ (2+C^3)*B^2 := by
    apply le_trans (rate_lower hi.le (hx j).1.le hb'.le)
    calc
      _ ≤ B*(B+B+C*C^2*B) := by
        have h₁ := (hx j).1
        have h₂ := (hm i).trans hs
        gcongr <;> apply hm
      _ = _ := by ring
  have h₂ : max 0 (baseRate x b i j-chance (x i)) ≤ (1+C)*B^2 := by
    refine max_le (by positivity) ?_
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul hb (hm i) hi.le hC.le) hB.le
    linarith only [h₁,e₁ i j,chance_lower hi,pow_le_pow_left₀ hi.le (hm i) 2]
  have h₃ : mutualRate x b i * baseRate x b j i ≤ C*(1+C^3)*B^2 := by
    have hr : mutualRate x b i ≤ C*B := (div_le_self (by positivity)
      (by linarith [mul_pos hb' hi])).trans (mul_le_mul hb (hm i) hi.le hC.le)
    have hs' : baseRate x b j i ≤ B*(1+C*C^2) := by
      refine (e₁ j i).trans ?_
      have hj := (hx j).1
      gcongr
      exact hm j
    exact (mul_le_mul hr hs' (base_prob x b hx j i).1 (by positivity)).trans_eq (by ring)
  apply le_trans (discrepancy x b hx i j h).2
  unfold rateBound
  linarith only [h₁,h₂,h₃]

end Matching

end ReceiverTest
