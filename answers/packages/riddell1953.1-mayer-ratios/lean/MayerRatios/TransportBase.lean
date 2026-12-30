module

public import MayerRatios.GraphGas
public import MayerRatios.TreeBase
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Lebesgue measure under parent displacements and almost sure priority order. -/

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {ι : Type}


private def parentPull (t : Tree ι) (d : ℕ) : Module.End ℝ (ι → Space d) where
  toFun x i := pinned x (t.parent i)
  map_add' x y := by
    funext i
    cases h : t.parent i <;> simp [pinned, h]
  map_smul' r x := by
    funext i
    cases h : t.parent i <;> simp [pinned, h]

private theorem parentPower (t : Tree ι) (x : ι → Space d)
    (n : ℕ) (i : ι) (hi : t.depth i ≤ n) :
    ((parentPull t d)^n) x i = 0 := by
  induction n generalizing i with
  | zero => exact absurd hi (not_le.mpr (t.depth_pos i))
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change pinned (((parentPull t d)^n) x) (t.parent i) = 0
    rw [t.level_step] at hi
    cases e : t.parent i with
    | none => rfl
    | some j =>
      rw [e,Tree.level_some] at hi
      exact ih j (by omega)

/-- The triangular change of variables has unit Jacobian. -/
theorem incrementsPreserve [Fintype ι] (t : Tree ι) (d : ℕ) :
    MeasurePreserving (t.increments (d := d)) volume volume := by
  have hn : IsNilpotent (parentPull t d) := by
    refine ⟨univ.sup t.depth, ?_⟩
    apply LinearMap.ext
    intro x
    funext i
    exact parentPower t x _ i (Finset.le_sup (mem_univ i))
  let L := 1 - parentPull t d
  have hd : LinearMap.det L = 1 := by
    have h := (parentPull t d).eval_charpoly 1
    rw [hn.charpoly_eq_X_pow_finrank, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      map_one] at h
    exact h.symm
  change MeasurePreserving L volume volume
  refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hd]; norm_num), hd]
  simp

/-- Integrability of the product over the parent edges of a rooted tree. -/
theorem incrementsIntegrable [Fintype ι] {f : Space d → ℝ} (hf : Repulsive f) (t : Tree ι) :
    Integrable (fun x => ∏ i, f (t.increments x i)) volume := by
  have h : Integrable (fun x : ι → Space d => ∏ i, f (x i)) volume :=
    Integrable.fintype_prod (μ := fun _ : ι => volume) (f := fun _ => f)
      (fun _ => hf.integrable)
  exact (incrementsPreserve t d).integrable_comp_of_integrable h

/-- Each priority is uniform on a unit interval. -/
theorem prioritiesProbability (ι : Type) [Fintype ι] : IsProbabilityMeasure (priorities ι) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0:ℝ) 1)) := by
    simp [isProbabilityMeasure_iff, Real.volume_Icc]
  unfold priorities
  infer_instance

/-- Distinct priorities have full measure. -/
theorem prioritiesInjective (ι : Type) [Fintype ι] :
    ∀ᵐ p ∂priorities ι, Function.Injective p := by
  unfold priorities
  rw [← Measure.restrict_pi_pi (fun _ : ι => (volume : Measure ℝ)) (fun _ => Set.Icc 0 1)]
  apply ae_restrict_of_ae
  change ∀ᵐ p : ι → ℝ ∂volume, ∀ i j, p i = p j → i = j
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  by_cases hij : i = j
  · exact .of_forall fun _ _ => hij
  let L : (ι → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i - LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j
  have hker : LinearMap.ker L ≠ ⊤ := by
    intro h
    have he := DFunLike.congr_fun (LinearMap.ker_eq_top.mp h) (fun k => if k = j then 1 else 0)
    simp [L, hij] at he
  refine ae_iff.mpr (measure_mono_null ?_ (Measure.addHaar_submodule volume _ hker))
  intro p hp
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  change p i - p j = 0
  exact sub_eq_zero.mpr (by by_contra he; exact hp (fun h => absurd h he))

end
end MayerRatios
