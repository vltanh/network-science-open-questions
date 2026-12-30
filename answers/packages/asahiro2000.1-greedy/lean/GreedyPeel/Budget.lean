module

public import GreedyPeel.Envelope

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace GreedyPeel



private theorem pairCountMono {x y : ℝ} (hx : 1 < x) (h : x ≤ y) :
    x*(x-1) ≤ y*(y-1) := by
  exact mul_le_mul h (by linarith) (by linarith) (by linarith)

/-- Total outside degree controls every insertion, allowing a changing outside set. See `thm:out`. -/
theorem outside (w C d p : ℕ → ℝ) (N : ℕ) (hc : charge w C d p N) :
    let B := (C 0 + ∑ t ∈ range N, p t)/(w 0*(w 0-1))
    C N ≤ w N*(w N-1)*B ∧ ∀ t < N, d t ≤ w N*B := by
  obtain ⟨hw, hC, hi⟩ := hc
  let B := fun t => (C 0 + ∑ u ∈ range t, p u)/(w 0*(w 0-1))
  have hp : 0 < w 0*(w 0-1) := mul_pos (by linarith) (by linarith)
  have hv : ∀ t ≤ N, w 0 ≤ w t ∧ 0 ≤ B t ∧ C t ≤ w t*(w t-1)*B t ∧
      ∀ u < t, d u ≤ w t*B t := by
    intro t
    induction t with
    | zero =>
      intro _
      have he : B 0 = C 0/(w 0*(w 0-1)) := by simp [B]
      rw [he,mul_div_cancel₀ _ hp.ne']
      exact ⟨le_rfl,div_nonneg hC hp.le,le_rfl,by simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨hw₁,hB₁,hC₁,hu₁⟩ := ih (by omega)
      obtain ⟨hp₁,hd₁,hor⟩ := hi t ht
      have ht₁ : 1 < w t := hw.trans_le hw₁
      have hd : d t ≤ w t*B t := by
        apply le_of_mul_le_mul_right _ (sub_pos.mpr ht₁)
        exact (hd₁.trans hC₁).trans_eq (by ring)
      have hw₂ : w t ≤ w (t+1) := by rcases hor with h | h <;> linarith [h.1]
      have hB : B (t+1) = B t + p t/(w 0*(w 0-1)) := by
        simp only [B, sum_range_succ]
        rw [← add_assoc, add_div]
      have hB₂ : B t ≤ B (t+1) := by
        rw [hB]
        exact le_add_of_nonneg_right (div_nonneg hp₁ hp.le)
      refine ⟨hw₁.trans hw₂,hB₁.trans hB₂,?_,?_⟩
      · rcases hor with h | h
        · refine h.2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hB₂
            (show 0 ≤ w (t+1)*(w (t+1)-1) by
              exact mul_nonneg (by linarith) (by linarith))))
          rw [h.1]
          linarith
        · rw [h.1,hB,mul_add]
          refine h.2.trans (add_le_add hC₁ ?_)
          rw [← mul_div_assoc,le_div_iff₀ hp]
          exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right
            (pairCountMono hw hw₁) hp₁)
      · intro u hu
        apply le_trans _ (mul_le_mul hw₂ hB₂ hB₁ (by linarith))
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with h|h
        · exact hu₁ u h
        · exact h ▸ hd
  exact (hv N le_rfl).2.2

/-- An outside set missing few vertices has an explicit restart error. See `lem:restart`. -/
theorem restart (m s w C b p : ℝ) (hm : 0 < m) (hs : 0 ≤ s)
    (hb : 0 ≤ b) (hp : 0 ≤ p) (hw : w = m-s) (hw' : m ≤ 2*w)
    (hw'' : m ≤ 3*(w-1)) (hc : C ≤ m*(m-1)*b+2*m) :
    (C+p)/(w*(w-1)) ≤ b + (12*m + 12*m*s*b + 6*p)/m^2 := by
  have hw₁ : 0 < w := by linarith
  have hw₂ : 0 < w-1 := by linarith
  have hw₃ : 0 < w*(w-1) := by positivity
  have hdiff : m*(m-1) - w*(w-1) ≤ 2*m*s := by
    rw [hw]
    nlinarith [sq_nonneg s]
  have hbound : m^2 ≤ 6*(w*(w-1)) := by
    nlinarith [mul_le_mul hw' hw'' hm.le (by positivity)]
  have haux : C+p ≤ w*(w-1)*b + (2*m + 2*m*s*b + p) := by
    linarith [mul_le_mul_of_nonneg_right hdiff hb]
  rw [div_le_iff₀ hw₃,add_mul]
  apply haux.trans
  rw [mul_comm _ b]
  apply add_le_add le_rfl
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hbound
    (show 0 ≤ 2*m + 2*m*s*b + p by positivity)]

end GreedyPeel
