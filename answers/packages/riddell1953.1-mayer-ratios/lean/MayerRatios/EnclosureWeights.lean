module

public import MayerRatios.CanonIntegral

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Wall

variable {d : ℕ} {D : Set (Space d)}
  {W : (n : ℕ) → (Fin n → Space d) → ℝ}

/-- Integrating the distinguished coordinate costs at most the volume of D. -/
lemma deletion (hd : MeasurableSet D) (hv : volume D ≠ ⊤)
    (hi : ∀ n, Integrable (W n)) (n : ℕ)
    (hb : ∀ x X, W (n+1) (Fin.cons x X) ≤ D.indicator 1 x * W n X) :
    (∫ X, W (n+1) X) ≤ volume.real D * ∫ X, W n X := by
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => Space d) 0).symm
  have hu : Integrable (D.indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff hd).mpr (integrableOn_const hv)
  rw [← he.integral_comp',← integral_indicator_one hd,← integral_prod_mul]
  refine integral_mono (he.integrable_comp_of_integrable (hi _)) (hu.mul_prod (hi _)) ?_
  intro q
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
    Equiv.coe_fn_mk,Fin.insertNth_zero']
  exact hb q.1 q.2

end Wall

/-- Deletion and comparison for arbitrary walls acting on entire configurations. -/
theorem wallWeights {d : ℕ} {f : Space d → ℝ} (hf : Repulsive f)
    {A D : Set (Space d)} (ha : MeasurableSet A) (hd : MeasurableSet D) (hv : volume D ≠ ⊤)
    (hs : A ⊆ D) {W : (n : ℕ) → (Fin n → Space d) → ℝ} (hm : ∀ n, Measurable (W n))
    (hw : ∀ n X, inside A X * boltzmann f X ≤ W n X ∧ W n X ≤ inside D X * boltzmann f X)
    (hr : ∀ n x X, W (n+1) (Fin.cons x X) ≤ W n X) :
    let Q := fun n => (∫ X, W n X) / n.factorial
    (∀ n, gasCoeff f A n ≤ Q n ∧ Q n ≤ gasCoeff f D n) ∧
      ∀ n : ℕ, (n+1:ℝ)*Q (n+1) ≤ volume.real D * Q n := by
  intro Q
  have hi (n : ℕ) : Integrable (W n) := by
    refine (Canon.gas_int (Fin n) hf hd hv).mono_nonneg (hm n).aestronglyMeasurable
      (.of_forall fun X => ?_) (.of_forall fun X => (hw n X).2)
    exact (mul_nonneg (Canon.inside_nonneg A X) (Canon.boltzmann_range hf X).1).trans
      (hw n X).1
  constructor
  · intro n
    have hA := Canon.gas_int (Fin n) hf ha (measure_ne_top_of_subset hs hv)
    have hD := Canon.gas_int (Fin n) hf hd hv
    exact ⟨div_le_div_of_nonneg_right (integral_mono hA (hi n) fun X => (hw n X).1)
      (by positivity),div_le_div_of_nonneg_right
        (integral_mono (hi n) hD fun X => (hw n X).2) (by positivity)⟩
  intro n
  have hl : (∫ X, W (n+1) X) ≤ volume.real D * ∫ X, W n X := by
    refine Wall.deletion hd hv hi n ?_
    intro x X
    by_cases hx : x ∈ D
    · simpa only [Set.indicator_of_mem hx,Pi.one_apply,one_mul] using hr n x X
    refine (hw (n+1) (Fin.cons x X)).2.trans ?_
    simp [inside,Fin.prod_univ_succ,hx]
  unfold Q
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    ← mul_div_assoc,mul_div_mul_left _ _ (by positivity : (n:ℝ)+1 ≠ 0),← mul_div_assoc]
  exact div_le_div_of_nonneg_right hl (by positivity)

end
end MayerRatios
