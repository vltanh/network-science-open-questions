module

public import MatchingRatio.Action

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] [Fintype V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

/-- The images of R under weight-preserving symmetries cover H. -/
def Represents (G : Edges V) (b : Finset V → ℝ) (R H : Finset V) : Prop :=
  ∀ x ∈ H, ∃ y ∈ R, ∃ π : V ↪ V, Preserves G b π ∧ π y = x

variable {R : Finset V}

theorem Represents.size (o : Represents G b R H) : #(sideLevels G b H) ≤ #R := by
  classical
  have sub : sideLevels G b H ⊆ R.image (height G b) := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,π,g,rfl⟩ := o x hx
    exact mem_image.mpr ⟨y,hy,(g.row y).symm⟩
  exact (card_le_card sub).trans card_image_le

theorem Model.orbit_bound (h : Model G b K) (o : Represents G b R univ) :
    near G b ≤ (Fintype.card V : ℝ)^2 * scale G K ^ Linear.degree #R := by
  have p : 1 ≤ scale G K := by
    have kp := h.pos
    exact le_trans (le_add_of_nonneg_right (by positivity)) h.scale_bound
  have l : #(levels G b) ≤ #R := o.size
  have bnd : Linear.degree #(levels G b) ≤ Linear.degree #R := by
    unfold Linear.degree
    have le : #(levels G b) ≤ #R := o.size
    gcongr
  apply h.ratio_bound.trans
  gcongr

theorem Model.side_orbits (h : Model G b K) (s : Split G H) (o : Represents G b R H) :
    near G b ≤ (#H : ℝ) * #Hᶜ * (2 * sideScale G K ^ (#R - 1)) := by
  apply (h.bipartite s).trans
  have p := h.side_ge
  have n := o.size
  gcongr

end MatchingRatio
