module

public import ReceiverTest.CubicProduct
public import ReceiverTest.CubicLaw

@[expose] public section

namespace ReceiverTest.Cubic

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

noncomputable section

/-- The integrated square of the weighted cubic is controlled by the largest entry and
the trace of the projection. See `lem:cubic`. -/
theorem cubicMoment {E S Ω : Type} [Fintype E] [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : E → Ω → S)
    (p : E → S → ℝ) (H : E × S → E × S → ℝ) (a : ℝ)
    (hm : ∀ e, Measurable (X e)) (hi : iIndepFun X μ)
    (hl : ∀ e s, μ.real {ω | X e ω = s} = p e s)
    (hp : ∀ e s, 0 ≤ p e s) (h₁ : ∀ e, ∑ s, p e s = 1)
    (hs : ∀ i j, H i j = H j i) (hc : ∀ i e, ∑ s, p e s * H i (e,s) = 0)
    (hr : ∀ i k, (∑ j : E × S, p j.1 j.2 * H i j * H k j) = H i k)
    (ha : 0 < a) (ha₁ : a ≤ 1) (hb : ∀ i j, |H i j| ≤ a) :
    let F := fun (i : E × S) (ω : Ω) => ∑ e, H i (e,X e ω)
    let V := fun ω => ∑ i : E × S, p i.1 i.2 * F i ω ^ 3
    let T := ∑ i : E × S, p i.1 i.2 * H i i
    (∫ ω, V ω ^ 2 ∂μ) ≤ 300 * (a*T) + (a*T)^2 := by
  let D : Design E S := ⟨⟨p,hp,h₁⟩,H,a,hs,hc,hr,ha,ha₁,hb⟩
  exact (D.integral_eq hm hi hl (fun x => D.value x^2)).trans_le D.product_bound

end

end ReceiverTest.Cubic
