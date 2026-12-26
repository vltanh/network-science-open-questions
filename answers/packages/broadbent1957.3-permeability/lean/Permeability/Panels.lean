module

public import Permeability.Defs

public section

namespace Permeability

theorem panel_switch (g : Bool) :
    Function.Bijective (rotate g) ∧ Function.Bijective (reorder g) ∧
    (∀ i, pairImage (collapse g ∘ rotate g) (panel false i) =
      pairImage (collapse g) (panel true (reorder g i))) := by
  have h : ∀ g, (∀ u v, rotate g u = rotate g v → u = v) ∧
      (∀ i j, reorder g i = reorder g j → i = j) ∧
      (∀ i, pairImage (collapse g ∘ rotate g) (panel false i) =
        pairImage (collapse g) (panel true (reorder g i))) := by decide +kernel
  obtain ⟨a, b, c⟩ := h g
  exact ⟨Finite.injective_iff_bijective.mp (fun _ _ ↦ a _ _),
    Finite.injective_iff_bijective.mp (fun _ _ ↦ b _ _), c⟩

set_option maxHeartbeats 4000000 in
theorem packing_gap :
    panelCode true = panelCode false + (8*radix^64 + 16*radix^65 +
      10*radix^73 + 40*radix^74 + 48*radix^75) := by
  decide +kernel

end Permeability
