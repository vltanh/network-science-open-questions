module

public import GraphExtrema.Separation

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace GraphExtrema

variable {V : Type}

/-- The simultaneous image contains a product of the individual images. See `lem:blocks`. -/
theorem blocks {E I : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [Fintype I] (F : I → Type) [∀ i, AddCommGroup (F i)] [∀ i, Module ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] (P : ∀ i, E →ₗ[ℝ] F i) (U : I → Submodule ℝ E)
    (h : ∀ i j, i ≠ j → ∀ x ∈ U i, P j x = 0) :
    (∑ i, Module.finrank ℝ ((U i).map (P i))) + Module.finrank ℝ (LinearMap.pi P).ker ≤
      Module.finrank ℝ E := by
  let L := LinearMap.pi P
  let Y := (i : I) → (U i).map (P i)
  have hx (y : Y) : (fun i => (y i).val) ∈ L.range := by
    have hi (i : I) : ∃ x ∈ U i, P i x = (y i).val := Submodule.mem_map.mp (y i).property
    choose x hU hP using hi
    refine ⟨∑ i, x i, ?_⟩
    funext j
    change P j (∑ i, x i) = (y j).val
    rw [map_sum, sum_eq_single j]
    · exact hP j
    · exact fun i _ hn => h i j hn _ (hU i)
    · simp
  let e : Y →ₗ[ℝ] L.range := {
    toFun := fun y => ⟨_, hx y⟩
    map_add' := by intro a b; rfl
    map_smul' := by intro t a; rfl }
  have inj : Function.Injective e := by
    intro a b hab
    funext i
    exact Subtype.ext (congrFun (congrArg Subtype.val hab) i)
  have hle := LinearMap.finrank_le_finrank_of_injective inj
  dsimp [Y] at hle
  rw [Module.finrank_pi_fintype] at hle
  exact (Nat.add_le_add_right hle _).trans L.finrank_range_add_finrank_ker.le

end GraphExtrema
