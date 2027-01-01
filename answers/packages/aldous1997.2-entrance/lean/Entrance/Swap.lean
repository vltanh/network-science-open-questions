module

public import Entrance.Copies
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

namespace Fluctuation

open Signs

variable {n : ℕ}

private def flipIndex (σ : Mask n) : Fin n ⊕ Fin n → Fin n ⊕ Fin n
  | .inl i => if σ i then .inl i else .inr i
  | .inr i => if σ i then .inr i else .inl i

private def indexSwap (σ : Mask n) : Equiv.Perm (Fin n ⊕ Fin n) :=
  Function.Involutive.toPerm (flipIndex σ) (by
    rintro (i | i) <;> cases h : σ i <;> simp [flipIndex, h])

private def maskSwap (σ : Mask n) : Pair n ≃ᵐ Pair n :=
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ)
  let h := MeasurableEquiv.piCongrLeft (fun _ => ℝ) (indexSwap σ)
  e.symm.trans (h.trans e)

private theorem maskSwap_eq (σ : Mask n) (z : Pair n) : maskSwap σ z = mix σ z := by
  let e := Equiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ)
  let C := Equiv.piCongrLeft (fun _ => ℝ) (indexSwap σ)
  have h : ∀ i, C (e.symm z) (flipIndex σ i) = e.symm z i :=
    fun i => Equiv.piCongrLeft_apply_apply (fun _ => ℝ) (indexSwap σ) (e.symm z) i
  have h₁ (i : Fin n) : e.symm z (.inl i) = z.1 i := rfl
  have h₂ (i : Fin n) : e.symm z (.inr i) = z.2 i := rfl
  change e (C (e.symm z)) = _
  apply Prod.ext
  · funext i
    change C (e.symm z) (.inl i) = (if σ i then z.1 i else z.2 i)
    cases hσ : σ i
    · simpa only [flipIndex, hσ, Bool.false_eq_true, ite_false, h₂] using h (.inr i)
    · simpa only [flipIndex, hσ, ite_true, h₁] using h (.inl i)
  · funext i
    change C (e.symm z) (.inr i) = (if σ i then z.2 i else z.1 i)
    cases hσ : σ i
    · simpa only [flipIndex, hσ, Bool.false_eq_true, ite_false, h₁] using h (.inl i)
    · simpa only [flipIndex, hσ, ite_true, h₂] using h (.inr i)

/-- Swapping coordinates with the independent copy preserves a product law. -/
private theorem swap_preserving (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (σ : Mask n) :
    MeasurePreserving (maskSwap σ) ((Measure.pi ν).prod (Measure.pi ν))
      ((Measure.pi ν).prod (Measure.pi ν)) := by
  let ρ : Fin n ⊕ Fin n → Measure ℝ := Sum.elim ν ν
  let : ∀ j, IsProbabilityMeasure (ρ j) := by
    rintro (i | i) <;> exact (inferInstance : IsProbabilityMeasure (ν i))
  have he : (fun i => ρ (indexSwap σ i)) = ρ := by
    funext j
    change ρ (flipIndex σ j) = _
    rcases j with i | i <;> cases h : σ i <;> simp [flipIndex, h, ρ]
  have h := measurePreserving_piCongrLeft ρ (indexSwap σ)
  rw [he] at h
  exact (measurePreserving_sumPiEquivProdPi_symm ρ).trans
    (h.trans (measurePreserving_sumPiEquivProdPi ρ))

theorem mix_integrable (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (σ : Mask n) {g : Pair n → ℝ} (hg : Integrable g ((Measure.pi ν).prod (Measure.pi ν))) :
    Integrable (fun z => g (mix σ z)) ((Measure.pi ν).prod (Measure.pi ν)) := by
  simp_rw [← maskSwap_eq]
  exact ((swap_preserving ν σ).integrable_comp hg.aestronglyMeasurable).mpr hg

theorem mix_integral (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (σ : Mask n) (g : Pair n → ℝ) :
    (∫ z, g (mix σ z) ∂(Measure.pi ν).prod (Measure.pi ν)) =
      ∫ z, g z ∂(Measure.pi ν).prod (Measure.pi ν) := by
  simp_rw [← maskSwap_eq]
  exact (swap_preserving ν σ).integral_comp' g

end Fluctuation

end Entrance
