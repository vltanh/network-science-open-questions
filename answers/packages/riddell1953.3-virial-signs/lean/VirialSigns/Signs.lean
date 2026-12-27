module

public import VirialSigns.Clique
public import VirialSigns.Caps

/-! Rational bounds after cancellation of the marked four-point integral. -/

@[expose] public section

namespace VirialSigns

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

/-- The clique coefficient cancels the full adjacent-cycle cost of M₄₂. -/
theorem cancellation (Y₁ Y₂ YF Y₅ A₀ P S Z H G E D dM M₄₂ M₄₃ M₄₄ K₀ gain loss : ℝ)
    (hgain : 0 ≤ gain)
    (hmark : loss ≤ 12*(M₄₂-YF) + 6*A₀)
    (hchord : A₀ ≤ Y₅/4)
    (hcomp : 12*dM + 2*K₀ ≤ 12*(S-2*(10477/573440)) + 12*E - 24*D +
        24*(X₂ Y₂ - 2*G + τ*(X₁ Y₁-H))) :
    12*YF - 3/2*Y₅ - 8*M₄₃ + 2*M₄₄ - 24*(X₂ Y₂ - 2*G)
      - 12*(P-2*(2789/71680)) + 24*(Z-2*(34439/860160)) - 8*(S-2*(10477/573440))
      - 12*E + 24*D - 24*τ*(X₁ Y₁-H)
    ≤ cutPart P S Z dM + gain - loss + 2*(6*M₄₂ - 4*M₄₃ + M₄₄ - K₀) := by
  unfold cutPart
  linarith only [hgain,hmark,hchord,hcomp]

theorem clique_certificate (Y R T M : ℝ)
    (hy : 0.079178 ≤ Y ∧ Y ≤ 0.079185)
    (hr : 0.020552 ≤ R ∧ R ≤ 0.020559)
    (ht : 2*R - p*Y ≤ T)
    (hm : T^2/Y - p*R + R^2/Y ≤ M) : 0.002288 < M := by
  have hy₀ : 0 < Y := by linarith only [hy.1]
  have ht₀ : 0.0163586875 ≤ T := by
    unfold p at ht
    linarith only [ht, hy.2, hr.1]
  have t := div_le_div₀ (sq_nonneg T) (pow_le_pow_left₀ (by norm_num) ht₀ 2) hy₀ hy.2
  have r := div_le_div₀ (sq_nonneg R) (pow_le_pow_left₀ (by norm_num) hr.1 2) hy₀ hy.2
  unfold p at hm
  linarith only [hm,t,r,hr.2]

theorem fifth_certificate (Y R T A Y₁ H : ℝ)
    (hy : 0.079178 ≤ Y ∧ Y ≤ 0.079185)
    (hr : 0.020552 ≤ R ∧ R ≤ 0.020559)
    (ht : 2*R - p*Y ≤ T ∧ T ≤ p^3-3*p*Y+3*R)
    (ha : 0.148719 ≤ A ∧ A ≤ 0.148735)
    (hy₁ : 0.043297 ≤ Y₁ ∧ Y₁ ≤ 0.043304)
    (hh : 0.003026 ≤ H ∧ H ≤ 0.003114) :
    0.082210 < contact₃ Y (third A Y₁ H T) ∧ contact₃ Y (third A Y₁ H T) < 0.084412 := by
  unfold contact₃ third X₁
  unfold p at *
  constructor
  · linarith only [ht.2,ha.1,hy₁.2,hh.1,hr.2]
  · linarith only [ht.1,ha.2,hy₁.1,hh.2,hr.1,hy.1]

theorem fourth_connected_certificate
    (Y R T Y₁ Y₂ YF YJ Y₅ A₀ P S Z H G E D dM M₄₂ M₄₃ M₄₄ K₀ gain loss : ℝ)
    (hy : 0.079178 ≤ Y ∧ Y ≤ 0.079185)
    (hr : 0.020552 ≤ R ∧ R ≤ 0.020559)
    (ht : 2*R - p*Y ≤ T ∧ T ≤ p^3-3*p*Y+3*R)
    (hm : T^2/Y - p*R + R^2/Y ≤ M₄₄)
    (hy₁ : Y₁ ≤ 0.043304) (hy₂ : Y₂ ≤ 0.025378)
    (hyF : 0.015318 ≤ YF) (hyJ : YJ ≤ 0.002310) (hy₅ : Y₅ ≤ 0.001048)
    (hp : P ≤ 0.065141) (hs : S ≤ 0.035443) (hz : 0.067645 ≤ Z)
    (hh : 0.003026 ≤ H) (hg : 0.000983 ≤ G) (he : E ≤ 0.001032) (hd : 0.001482 ≤ D)
    (hgain : 0 ≤ gain)
    (hmark : loss ≤ 12*(M₄₂-YF) + 6*A₀)
    (hchord : A₀ ≤ Y₅/4)
    (htrip : M₄₃ ≤ p*T+3*p*YJ)
    (hcomp : 12*dM + 2*K₀ ≤ 12*(S-2*(10477/573440)) + 12*E - 24*D +
        24*(X₂ Y₂ - 2*G + τ*(X₁ Y₁-H))) :
    0.09998 - 0.13844 <
      cutPart P S Z dM + gain - loss + 2*(6*M₄₂ - 4*M₄₃ + M₄₄ - K₀) := by
  have cm := clique_certificate Y R T M₄₄ hy hr ht.1 hm
  have ct : M₄₃ < 0.007780 := by
    unfold p at ht htrip
    linarith only [ht.2,htrip,hy.1,hr.2,hyJ]
  have block : 0.09998 < 12*YF - 3/2*Y₅ - 8*M₄₃ + 2*M₄₄ - 24*(X₂ Y₂ - 2*G) := by
    unfold X₂
    linarith only [cm,ct,hyF,hy₅,hy₂,hg]
  have cut : -0.13844 <
      -12*(P-2*(2789/71680)) + 24*(Z-2*(34439/860160)) - 8*(S-2*(10477/573440))
      - 12*E + 24*D - 24*τ*(X₁ Y₁-H) := by
    unfold τ X₁
    linarith only [hp,hz,hs,he,hd,hy₁,hh]
  apply lt_of_lt_of_le _ (cancellation Y₁ Y₂ YF Y₅ A₀ P S Z H G E D dM M₄₂ M₄₃ M₄₄ K₀
    gain loss hgain hmark hchord hcomp)
  linarith only [block,cut]

theorem fourth_contact_certificate (Y g₃ k₄ : ℝ)
    (hy : 0.079178 ≤ Y ∧ Y ≤ 0.079185)
    (h₃ : 0.082210 < g₃) (h₄ : 0.09998 - 0.13844 < k₄) :
    0.015 < contact₄ Y g₃ k₄ := by
  have e : 0 ≤ (0.045822-(1/8-Y))*(2*p^2-0.045822-(1/8-Y)) := by
    unfold p
    apply mul_nonneg <;> linarith only [hy.1]
  unfold contact₄
  unfold p at *
  linarith only [h₃,h₄,e]

/-- Numerical implication of the contact identities. The kernel is evaluated on
a finite measure of mass 5/16. The scalar hypotheses specify which estimates on
the other geometric diagrams are needed. -/
theorem virial_signs {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (W : α × α → ℝ) (hmeas : Measurable W) (hsym : ∀ x y, W (x,y) = W (y,x))
    (hbond : ∀ a, 0 ≤ W a ∧ W a ≤ 1) (hmass : mass μ = p)
    (Y₁ Y₂ YF YJ Y₅ A₀ A P S Z H G E D dM M₄₂ M₄₃ K₀ gain loss B₅ B₆ : ℝ)
    (hy : 0.079178 ≤ pair μ W ∧ pair μ W ≤ 0.079185)
    (hr : 0.020552 ≤ wedge μ W ∧ wedge μ W ≤ 0.020559)
    (hy₁ : 0.043297 ≤ Y₁ ∧ Y₁ ≤ 0.043304) (hy₂ : Y₂ ≤ 0.025378)
    (hyF : 0.015318 ≤ YF) (hyJ : YJ ≤ 0.002310) (hy₅ : Y₅ ≤ 0.001048)
    (ha : 0.148719 ≤ A ∧ A ≤ 0.148735)
    (hp : P ≤ 0.065141) (hs : S ≤ 0.035443) (hz : 0.067645 ≤ Z)
    (hh : 0.003026 ≤ H ∧ H ≤ 0.003114)
    (hg : 0.000983 ≤ G) (he : E ≤ 0.001032) (hd : 0.001482 ≤ D)
    (hgain : 0 ≤ gain)
    (hmark : loss ≤ 12*(M₄₂-YF) + 6*A₀)
    (hchord : A₀ ≤ Y₅/4)
    (htrip : M₄₃ ≤ p*triangle μ W+3*p*YJ)
    (hcomp : 12*dM + 2*K₀ ≤ 12*(S-2*(10477/573440)) + 12*E - 24*D +
        24*(X₂ Y₂ - 2*G + τ*(X₁ Y₁-H)))
    (h₅ : B₅ = 4/3 * contact₃ (pair μ W) (third A Y₁ H (triangle μ W)))
    (h₆ : B₆ = 2/3 * contact₄ (pair μ W) (3/4*B₅)
      (cutPart P S Z dM + gain - loss + 2*(6*M₄₂ - 4*M₄₃ + clique μ W - K₀))) :
    0.1096 < B₅ ∧ B₅ < 0.1126 ∧ 0.01 < B₆ := by
  have ht := triangle_bounds μ W hmeas hsym hbond
  have hm := clique_lower μ W hmeas hsym hbond (by linarith only [hy.1])
  rw [hmass] at ht hm
  have f := fifth_certificate (pair μ W) (wedge μ W) (triangle μ W) A Y₁ H hy hr ht ha hy₁ hh
  have k := fourth_connected_certificate (pair μ W) (wedge μ W) (triangle μ W)
    Y₁ Y₂ YF YJ Y₅ A₀ P S Z H G E D dM M₄₂ M₄₃ (clique μ W) K₀ gain loss
    hy hr ht hm hy₁.2 hy₂ hyF hyJ hy₅ hp hs hz hh.1 hg he hd hgain hmark hchord htrip hcomp
  have h4 := fourth_contact_certificate (pair μ W) (3/4*B₅) _ hy
    (by linarith only [f.1,h₅]) k
  exact ⟨by linarith only [f.1,h₅],by linarith only [f.2,h₅],by linarith only [h4,h₆]⟩

end

end VirialSigns
