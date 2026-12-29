module

public import DisjointDensity.ProfileDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensityChallenge

open DisjointDensity

/-- Spectral control of an arbitrary rectangle. See `lem:mixBound`. -/
theorem mixBound (V : Type) [Fintype V] [Nonempty V] (G : Arc V)
    (D : ℕ) (Λ : ℝ) (hg : Simple G) (hd : Regular G D) (hp : 0 ≤ Λ)
    (hl : SpectralBound G Λ) (S T : Finset V) :
    (edges G S T : ℝ) ≤ (Λ + D * scale S T / Fintype.card V) * scale S T := by sorry

/-- Small rectangles are controlled by mixing, large ones by deleting common vertices.
See `thm:overlap`. -/
theorem overlap (V : Type) [Fintype V] [Nonempty V] (G : Arc V) (D : ℕ)
    (Λ u α β : ℝ) (hg : Simple G) (hd : Regular G D) (hp : 0 ≤ Λ)
    (hl : SpectralBound G Λ) (hu : 0 ≤ u) (hub : Upper G u)
    (ha : 0 < α) (hb : 0 ≤ β) (S T : Finset V)
    (hk : (#(S ∩ T) : ℝ) ≤ β * Fintype.card V) :
    (edges G S T : ℝ) ≤ max (Λ + D * α) (u + D * β / α) * scale S T := by sorry

/-- Enlarging one side realizes any prescribed intersection up to half the order.
See `lem:enlarge`. -/
theorem enlarge (V : Type) [Fintype V] (G : Arc V) (S : Finset V)
    (hs : 2 * #S = Fintype.card V) (k : ℕ) (hk : 2 * k ≤ Fintype.card V) :
    ∃ T : Finset V, #(S ∩ T) = k ∧ edges G S Sᶜ ≤ edges G S T ∧
      2 * scale S T ≤ (Fintype.card V : ℝ) + k := by sorry

end DisjointDensityChallenge
