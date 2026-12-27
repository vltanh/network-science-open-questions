module

public import PlexCliques.Sharp

public section
open Finset
open scoped Classical
open PlexCliques

namespace PlexCliquesChallenge

theorem rectangles {V I : Type} {G : SimpleGraph V} {S : Set V} {X : Finset V}
    (cut : Boundary G S X) (A B : I → Set V) :
    (Accept G S A B ↔ ∃ σ, Left G S X σ A ∧ Right G S X σ B) ∧
    ∀ σ τ, Left G S X σ A → Left G S X τ A → σ = τ := by
  exact PlexCliques.rectangles cut A B

theorem weighted {V I R : Type} [Fintype V] [Fintype I] [Semiring R]
    {G : SimpleGraph V} {S : Set V} {X : Finset V}
    (cut : Boundary G S X) (f g : (I → Set V) → R) :
    (∑ C ∈ univ.filter (fun C : I → Set V ↦ ∀ i, Maximal G.IsClique (C i)),
      f (fun i ↦ C i ∩ S) * g (fun i ↦ C i ∩ Sᶜ)) =
    ∑ σ : I → X → Fin 3, (∑ A ∈ univ.filter (Left G S X σ), f A) *
      (∑ B ∈ univ.filter (Right G S X σ), g B) := by
  exact PlexCliques.weighted cut f g

theorem sharpCover (n r : ℕ) :
    Plex (chains n) 3 ∧ Boundary (chains n) (firstHalf n) (ports n) ∧ #(ports n) = n ∧
    ∀ {M : Type} [Fintype M]
      (L R : M → (Fin r → Set (Fin n × Fin 6)) → Prop),
      Cover (chains n) (firstHalf n) L R → 3 ^ (r * n) ≤ Fintype.card M := by
  exact PlexCliques.sharpCover n r

theorem colors {V : Type} [Fintype V] (G : SimpleGraph V) (U : Set V)
    {r : ℕ} (hr : 0 < r) :
    Realized G U r ↔ G.IsClique U ∧ Palette G U r := by
  exact PlexCliques.colors G U hr

theorem threshold {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hd : 2 ≤ d) (hg : Plex G (d + 1)) (U : Set V) :
    Realized G U d ↔ Closed G U := by
  exact PlexCliques.threshold hd hg U

theorem three {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hg : Plex G 3) :
    (∀ A B, Maximal G.IsClique A → Maximal G.IsClique B → A ≠ B →
      (A ∩ B).Nonempty) ↔ ∃ x, ∀ y, x ≠ y → G.Adj x y := by
  exact PlexCliques.three hg

theorem sharpArity {d : ℕ} (hd : 2 ≤ d) :
    Plex (corona d) (d + 1) ∧ Realized (corona d) ∅ d ∧
    Maximal (corona d).IsClique {x | x.2 = false} ∧
    ∀ (r : ℕ) (C : Fin r → Set (Fin d × Bool)),
      (∀ i, Maximal (corona d).IsClique (C i)) →
      (∀ x, ¬∀ i, x ∈ C i) →
      d ≤ r ∧ ((∃ i, C i = {x | x.2 = false}) → d < r) := by
  exact PlexCliques.sharpArity hd

end PlexCliquesChallenge
