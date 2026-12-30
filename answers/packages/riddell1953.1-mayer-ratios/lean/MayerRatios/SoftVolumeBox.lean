module

public import MayerRatios.SoftVolumeLabels

@[expose] public section

namespace MayerRatios.Soft.Ordered

open Filter Finset MeasureTheory Test Jacobi
open scoped Classical
noncomputable section

variable {f : Space 1 → ℝ} {p : ℝ → ℝ}

def labelled (f : Space 1 → ℝ) (p : ℝ → ℝ) (n : ℕ) (L : ℝ) :=
  ∫ x : Fin n → Space 1, base f p L x

def coeff (f : Space 1 → ℝ) (p : ℝ → ℝ) (n : ℕ) (L : ℝ) :=
  labelled f p n L / n.factorial

lemma free_coeff (f : Space 1 → ℝ) (n : ℕ) (L : ℝ) :
    coeff f (fun _ => 1) n L = gasCoeff f (sectionBox L) n := by
  simp [coeff, labelled, base, Canon.gas, gasCoeff]

lemma empty (f : Space 1 → ℝ) (p : ℝ → ℝ) (L : ℝ) : coeff f p 0 L = 1 := by
  have he : coeff f p 0 L = coeff f (fun _ => 1) 0 L := by simp [coeff, labelled, base]
  rw [he, free_coeff, sectionBox, Canon.gas_zero _ measurableSet_Icc]

lemma as_labelled (hf : Law f) (p : ℝ → ℝ) (n : ℕ) (L : ℝ) :
    (∫ x : Option (Fin n) → Space 1, base f p L x) = labelled f p (n+1) L := by
  let e := Fintype.equivFinOfCardEq (α := Option (Fin n)) (n := n+1) (by simp)
  exact Canon.relabel e _ _ (fun _ _ he => base_relabel hf e he)

/-- Integrate first in relative coordinates and then in the position of the first particle. -/
lemma integrate_first (hf : Law f) (hp : Boundary p) (n : ℕ) (L : ℝ) :
    (∫ x : Option (Fin n) → Space 1, least f p L none x) =
      ∫ y : ℝ, step p L y * labelled f (place f p y) n (L-y) := by
  have hi := least_integrable hf hp L (none : Option (Fin n))
  have he := translate_preserves (Fin n) 1
  have hi' := he.integrable_comp_of_integrable hi
  have hu : MeasurePreserving (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)) volume volume :=
    measurePreserving_piUnique (fun _ => volume)
  conv_lhs =>
    rw [← he.map_eq, integral_map he.measurable.aemeasurable (by
      rw [he.map_eq]
      exact hi.aestronglyMeasurable)]
  refine (integral_prod_symm _ hi').trans ?_
  rw [← hu.integral_comp' (fun y : ℝ => step p L y * labelled f (place f p y) n (L-y))]
  refine integral_congr_ae (.of_forall fun y => ?_)
  change (∫ x : Fin n → Space 1, least f p L none (translate x y)) =
    step p L (y 0) * labelled f (place f p (y 0)) n (L-y 0)
  simp_rw [translated hf]
  rw [integral_const_mul, labelled]

/-- The choice of the leftmost label cancels the factorial ratio. -/
lemma recurrence (hf : Law f) (hp : Boundary p) (n : ℕ) (L : ℝ) :
    coeff f p (n+1) L = ∫ y : ℝ, step p L y * coeff f (place f p y) n (L-y) := by
  rw [coeff, ← as_labelled hf, least_integral hf hp L none, integrate_first hf hp,
    Fintype.card_option, Fintype.card_fin, Nat.factorial_succ, Nat.cast_mul]
  simp only [coeff, ← mul_div_assoc, integral_div]
  field_simp

end
end MayerRatios.Soft.Ordered
