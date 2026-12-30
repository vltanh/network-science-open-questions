module

public import MayerRatios.GapIntegralLabels

@[expose] public section

namespace MayerRatios.Jacobi.Gap

open Filter Finset MeasureTheory Test
open scoped Classical
noncomputable section

variable {b : ℝ}

/-- Labelled configuration volume, with the optional interaction at zero. -/
def raw (b : ℝ) (a : Bool) (n : ℕ) (L : ℝ) := ∫ x : Fin n → Space 1, base b a L x

def coeff (b : ℝ) (a : Bool) (n : ℕ) (L : ℝ) := raw b a n L / n.factorial

lemma free_coeff (hf : Repulsive (shell b)) (n : ℕ) (L : ℝ) :
    coeff b false n L = gasCoeff (shell b) (sectionBox L) n := by
  simp only [coeff,raw,free_value hf,Canon.gas,gasCoeff]

lemma empty (hf : Repulsive (shell b)) (a : Bool) (L : ℝ) : coeff b a 0 L = 1 := by
  have h (x : Fin 0 → Space 1) : base b a L x = base b false L x := by
    simp [base,fits]
  have he : coeff b a 0 L = coeff b false 0 L := by simp only [coeff,raw,h]
  rw [he,free_coeff hf,sectionBox,Canon.gas_zero _ measurableSet_Icc]

lemma as_raw (b : ℝ) (a : Bool) (n : ℕ) (L : ℝ) :
    (∫ x : Option (Fin n) → Space 1, base b a L x) = raw b a (n+1) L := by
  let e := Fintype.equivFinOfCardEq (α := Option (Fin n)) (n := n+1) (by simp)
  exact Canon.relabel e _ _ (fun _ _ he => base_relabel e he)

/-- The gap from the boundary becomes the translation variable and
the other particles are measured relative to the first. -/
lemma integrate_first (hf : Repulsive (shell b)) (a : Bool) (n : ℕ) (L : ℝ) :
    (∫ x : Option (Fin n) → Space 1, least b a L none x) =
      ∫ y : ℝ, step b a L y * raw b true n (L-y) := by
  have hi := least_integrable hf a L (none : Option (Fin n))
  have he := translate_preserves (Fin n) 1
  have hi' := he.integrable_comp_of_integrable hi
  have hu : MeasurePreserving (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)) volume volume :=
    measurePreserving_piUnique (fun _ => volume)
  conv_lhs =>
    rw [← he.map_eq,integral_map he.measurable.aemeasurable (by
      rw [he.map_eq]
      exact hi.aestronglyMeasurable)]
  refine (integral_prod_symm _ hi').trans ?_
  rw [← hu.integral_comp' (fun y : ℝ => step b a L y * raw b true n (L-y))]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change (∫ x : Fin n → Space 1, least b a L none (translate x y)) =
    step b a L (y 0) * raw b true n (L-y 0)
  simp_rw [translated hf]
  rw [integral_const_mul,raw]

lemma recurrence (hf : Repulsive (shell b)) (a : Bool) (n : ℕ) (L : ℝ) :
    coeff b a (n+1) L = ∫ y : ℝ, step b a L y * coeff b true n (L-y) := by
  rw [coeff,← as_raw,least_integral hf a L none,integrate_first hf,
    Fintype.card_option,Fintype.card_fin,Nat.factorial_succ,Nat.cast_mul]
  simp only [coeff,← mul_div_assoc,integral_div]
  field_simp

end
end MayerRatios.Jacobi.Gap
