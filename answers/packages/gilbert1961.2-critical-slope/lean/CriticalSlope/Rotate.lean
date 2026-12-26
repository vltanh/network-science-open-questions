module

public import CriticalSlope.Defs

public section

open MeasureTheory

namespace CriticalSlope

variable {I A : Type*} [DecidableEq I] [MeasurableSpace A]

abbrev Samples (I A : Type*) := (I → A) × (I → A) × (I → A)

noncomputable abbrev three (μ : Measure (I → A)) := μ.prod (μ.prod μ)

def exchange (s : Finset I) (p : (I → A) × (I → A)) : (I → A) × (I → A) :=
  (mix s p.2 p.1, mix s p.1 p.2)

/-- On coordinates outside the set, rotate the three independent samples. -/
def rotate (s : Finset I) (p : Samples I A) : Samples I A :=
  (mix s p.2.1 p.1, mix s p.2.2 p.2.1, mix s p.1 p.2.2)

variable [Fintype I] (ν : I → Measure A) [∀ i, IsProbabilityMeasure (ν i)]

theorem exchange_preserves (s : Finset I) :
    MeasurePreserving (exchange (A := A) s)
      ((Measure.pi ν).prod (Measure.pi ν)) ((Measure.pi ν).prod (Measure.pi ν)) := by
  let g : I → A × A → A × A := fun i => if i ∈ s then id else Prod.swap
  have each : ∀ i, MeasurePreserving (g i) ((ν i).prod (ν i)) ((ν i).prod (ν i)) := by
    intro i
    unfold g
    split
    · exact MeasurePreserving.id _
    · exact Measure.measurePreserving_swap
  have e := measurePreserving_arrowProdEquivProdArrow A A I ν ν
  have h := e.comp ((measurePreserving_pi _ _ each).comp e.symm)
  convert h using 1
  ext p i <;> by_cases hi : i ∈ s <;>
    simp [exchange, mix, hi, g, MeasurableEquiv.arrowProdEquivProdArrow,
      Equiv.arrowProdEquivProdArrow]

theorem rotate_preserves (s : Finset I) :
    MeasurePreserving (rotate (A := A) s)
      (three (Measure.pi ν)) (three (Measure.pi ν)) := by
  have h := exchange_preserves ν s
  have k := MeasurePreserving.id (Measure.pi ν)
  have r := measurePreserving_prodAssoc (Measure.pi ν) (Measure.pi ν) (Measure.pi ν)
  have joint := (k.prod h).comp (r.comp ((h.prod k).comp r.symm))
  unfold three
  convert joint using 1
  ext p i <;> by_cases hi : i ∈ s <;>
    simp [rotate, exchange, mix, hi, MeasurableEquiv.prodAssoc, Equiv.prodAssoc]

omit [MeasurableSpace A] [Fintype I] in
theorem rotate_agrees (s : Finset I) (p : Samples I A) : Agrees s p.1 (rotate s p).1 := by
  intro i hi
  simp [rotate, mix, hi]

omit [MeasurableSpace A] [Fintype I] in
theorem rotate_mix (s : Finset I) (p : Samples I A) :
    mix s (rotate s p).1 (rotate s p).2.1 = p.2.1 := by
  ext i
  by_cases h : i ∈ s <;> simp [mix, rotate, h]

omit [MeasurableSpace A] [Fintype I] in
theorem rotate_step (s : Finset I) (p : Samples I A) {i : I} (hi : i ∉ s) :
    mix (insert i s) (rotate s p).1 (rotate s p).2.1 = mix {i} p.2.1 p.2.2 := by
  ext j
  by_cases h : j = i
  · subst j
    simp [mix, rotate, hi]
  by_cases m : j ∈ s <;> simp [mix, rotate, h, m]

end CriticalSlope
