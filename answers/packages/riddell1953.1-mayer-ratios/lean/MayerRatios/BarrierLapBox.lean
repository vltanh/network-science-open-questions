module

public import MayerRatios.BarrierLapLabels

@[expose] public section

namespace MayerRatios.Barrier.Interval

open Filter Finset MeasureTheory Test Jacobi
open scoped Classical
noncomputable section

variable {f : Space 1 → ℝ}

def labelled (f : Space 1 → ℝ) (a : Bool) (n : ℕ) (L : ℝ) :=
  ∫ x : Fin n → Space 1, base f a L x

def coeff (f : Space 1 → ℝ) (a : Bool) (n : ℕ) (L : ℝ) :=
  labelled f a n L / n.factorial

lemma free_coeff (f : Space 1 → ℝ) (n : ℕ) (L : ℝ) :
    coeff f false n L = gasCoeff f (sectionBox L) n := by
  simp [coeff,labelled,base,gate,Canon.gas,gasCoeff]

lemma empty (f : Space 1 → ℝ) (a : Bool) (L : ℝ) : coeff f a 0 L = 1 := by
  have he : coeff f a 0 L = coeff f false 0 L := by simp [coeff,labelled,base]
  rw [he,free_coeff,sectionBox,Canon.gas_zero _ measurableSet_Icc]

lemma as_labelled (hf : Repulsive f) (a : Bool) (n : ℕ) (L : ℝ) :
    (∫ x : Option (Fin n) → Space 1, base f a L x) = labelled f a (n+1) L := by
  let e := Fintype.equivFinOfCardEq (α := Option (Fin n)) (n := n+1) (by simp)
  exact Canon.relabel e _ _ (fun _ _ he => base_relabel hf e he)

/-- Integrate in the location of the first particle and the relative coordinates. -/
lemma integrate_first (hf : Nearest f) (a : Bool) (n : ℕ) (L : ℝ) :
    (∫ x : Option (Fin n) → Space 1, least f a L none x) =
      ∫ y : ℝ, step f a L y * labelled f true n (L-y) := by
  have hi := least_integrable hf.toRepulsive a L (none : Option (Fin n))
  have he := translate_preserves (Fin n) 1
  have hi' := he.integrable_comp_of_integrable hi
  have hu : MeasurePreserving (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)) volume volume :=
    measurePreserving_piUnique (fun _ => volume)
  conv_lhs =>
    rw [← he.map_eq,integral_map he.measurable.aemeasurable (by
      rw [he.map_eq]
      exact hi.aestronglyMeasurable)]
  refine (integral_prod_symm _ hi').trans ?_
  rw [← hu.integral_comp' (fun y : ℝ => step f a L y * labelled f true n (L-y))]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change (∫ x : Fin n → Space 1, least f a L none (translate x y)) =
    step f a L (y 0) * labelled f true n (L-y 0)
  simp_rw [translated hf]
  rw [integral_const_mul,labelled]

/-- All possible first labels contribute equally, cancelling the factorial ratio. -/
lemma recurrence (hf : Nearest f) (a : Bool) (n : ℕ) (L : ℝ) :
    coeff f a (n+1) L = ∫ y : ℝ, step f a L y * coeff f true n (L-y) := by
  rw [coeff,← as_labelled hf.toRepulsive,least_integral hf a L none,integrate_first hf,
    Fintype.card_option,Fintype.card_fin,Nat.factorial_succ,Nat.cast_mul]
  simp only [coeff,← mul_div_assoc,integral_div]
  field_simp

end
end MayerRatios.Barrier.Interval
