module

public import ReceiverTest.CellTilt
public import ReceiverTest.CellTransport

@[expose] public section

namespace ReceiverTest.Dense

open Finset Score
open scoped Classical

noncomputable section

namespace Cell

def budget (c C : ℝ) : ℝ := 1 + massCost c C + 100000000*(K C + (K C)^2 + (K C)^4)

lemma budget_one {c C : ℝ} (hc : 0 < c) (hC : 1 ≤ C) : 1 ≤ budget c C := by
  have : 0 < C := zero_lt_one.trans_le hC
  unfold budget massCost factor cap K
  rw [add_assoc]
  exact le_add_of_nonneg_right (by positivity)

lemma Box.estimates {c C q x y b : ℝ} (h : Box c C q x y b) :
    Estimates (budget c C) q x y b := by
  have hq := h.hq
  have hk := h.Kpos
  have hm : 0 ≤ massCost c C := by
    have := h.Cpos
    exact mul_nonneg h.factor_pos.le (by unfold cap;positivity)
  have h₂ : 0 ≤ (K C)^2 := sq_nonneg _
  have h₄ : 0 ≤ (K C)^4 := by positivity
  have hg : 11664*K C ≤ budget c C := by unfold budget;linarith
  constructor
  · intro u v hu hv
    exact h.mass_bound (by unfold budget;linarith) hu hv
  · intro u v r hu hv hr
    exact (h.gradient_bound ⟨hu,hv,hr⟩).trans (by gcongr)
  · intro u v r hu hv hr
    exact (h.mu_error_bound ⟨hu,hv,hr⟩).trans (by gcongr)
  · intro u v r hu hv hr
    refine (h.cubic_bound ⟨hu,hv,hr⟩).trans ?_
    gcongr ?_ * _ * _
    unfold budget
    linarith
  · intro u v r hu hv hr
    have := (abs_nonneg _).trans hu
    refine (h.score_bound ⟨hu,hv,hr⟩).trans ?_
    gcongr ?_ * _ * _
    unfold budget
    linarith
  · intro u v r hu hv hr
    have := (abs_nonneg _).trans hu
    refine (h.poisson_bound ⟨hu,hv,hr⟩).trans ?_
    gcongr ?_ * _ * _
    unfold budget
    linarith
  · intro u v r hu hv hr
    have := (abs_nonneg _).trans hu
    refine (h.cross_bound ⟨hu,hv,hr⟩).trans ?_
    gcongr ?_ * _ * _
    unfold budget
    linarith
  intro u v r hu hv hr
  have := (abs_nonneg _).trans hu
  refine (h.transport_bound ⟨hu,hv,hr⟩).trans ?_
  gcongr ?_ * _ * _
  unfold budget
  linarith

end Cell

/-- Uniform bounds for a tilted dyad, its centered likelihood and the difference
between its nonlinear terms and those of the independent Poisson cells. -/
theorem cellEstimates (c C : ℝ) (hc : 0 < c) (hC : 1 ≤ C) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ q x y b : ℝ, 0 < q → q ≤ C → c*q ≤ x → x ≤ C*q →
      c*q ≤ y → y ≤ C*q → c ≤ b → b ≤ C → Estimates L q x y b := by
  refine ⟨Cell.budget c C,Cell.budget_one hc hC,?_⟩
  intro q x y b hq hqC hcx hx hcy hy hcb hb
  exact Cell.Box.estimates ⟨hc,hC,hq,hqC,hcx,hx,hcy,hy,hcb,hb⟩

end

end ReceiverTest.Dense
