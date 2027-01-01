module

public import ReceiverTest.CubicResample

@[expose] public section

namespace ReceiverTest.Cubic

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

noncomputable section

variable {E S Ω : Type} [Fintype E] [Fintype S]
  [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : E → Ω → S}

/-- A statistic of the finite state vector is integrable under its original law. -/
lemma integrable_states (hm : ∀ e, Measurable (X e)) (g : (E → S) → ℝ) :
    Integrable (fun ω => g (fun e => X e ω)) μ := by
  have h : Measurable (fun ω e => X e ω) := measurable_pi_iff.mpr hm
  exact (Integrable.of_finite (f := g)).comp_measurable h

namespace Law

variable (L : Law E S)

lemma map_mass (hm : ∀ e, Measurable (X e)) (hi : iIndepFun X μ)
    (hl : ∀ e s, μ.real {ω | X e ω = s} = L.p e s) (x : E → S) :
    (μ.map (fun ω e => X e ω)).real {x} = L.mass x := by
  rw [hi.map_fun_eq_pi_map (fun e => (hm e).aemeasurable),measureReal_def,
    Measure.pi_singleton,ENNReal.toReal_prod]
  apply prod_congr rfl
  intro e _
  rw [Measure.map_apply (hm e) (measurableSet_singleton _)]
  exact hl e (x e)

lemma integral_eq (hm : ∀ e, Measurable (X e)) (hi : iIndepFun X μ)
    (hl : ∀ e s, μ.real {ω | X e ω = s} = L.p e s) (g : (E → S) → ℝ) :
    (∫ ω, g (fun e => X e ω) ∂μ) = avg L.mass g := by
  have h : Measurable (fun ω e => X e ω) := measurable_pi_iff.mpr hm
  rw [← integral_map h.aemeasurable (measurable_of_countable g).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  simp only [L.map_mass hm hi hl,smul_eq_mul,avg]

end Law

end

end ReceiverTest.Cubic
