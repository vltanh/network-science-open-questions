module

public import BranchOrder.Bouquet

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace BranchOrder


/-- Transport fans along a map that is injective on the union of the arms. -/
theorem fan_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} {k : ℕ} {f : X → Y} (cf : Continuous f)
    (e : f x = y) {D : Set X} (inj : InjOn f D)
    (holds : ∀ K : Set X, IsCompact K → IsPreconnected K → x ∈ K → K ⊆ D)
    (h : HasFan x k) : HasFan y k := by
  obtain ⟨a, prop, dis⟩ := h
  have sub (i : Fin k) (t : unitInterval) : a i t ∈ D :=
    holds _ (isCompact_range (prop i).1) (isPreconnected_range (prop i).1)
      ⟨0, (prop i).2.2⟩ (mem_range_self _)
  refine ⟨fun i => f ∘ a i, fun i => ⟨cf.comp (prop i).1, ?_, ?_⟩, ?_⟩
  · exact fun t u eq => (prop i).2.1 (inj (sub i t) (sub i u) eq)
  · exact (congrArg f (prop i).2.2).trans e
  · intro i j ne t u eq
    exact (congrArg f (dis i j ne t u (inj (sub i t) (sub j u) eq))).trans e

/-- A retraction preserving subcontinua through the vertex preserves every finite fan there. See `thm:fan`. -/
theorem fan_equiv {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {p : X} {z : Z} {f : Z → X} {r : X → Z} (h : Preserves p z f r) (k : ℕ) :
    HasFan p k ↔ HasFan z k := by
  obtain ⟨cf, cr, inv, hz, cont⟩ := h
  have inj : InjOn r (range f) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ eq
    rw [inv x, inv y] at eq
    exact congrArg f eq
  exact ⟨fan_map cr ((congrArg r hz.symm).trans (inv z)) inj (fun K hc hp => (cont K hc hp).2),
    fan_map cf hz inv.injective.injOn (fun _ _ _ _ => subset_univ _)⟩

end BranchOrder
