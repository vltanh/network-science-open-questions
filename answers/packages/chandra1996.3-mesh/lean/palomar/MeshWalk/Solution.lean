module

public import MeshWalk.Powers

public section
open Finset
open MeshWalk
open scoped Classical

namespace MeshWalkChallenge

theorem discoveryCost (n D t i : ℕ)
    (ht : 2*n + i ≤ t+4) (hi : n ≤ (D-1)*i+2) :
    (D-1)*(2*n) + n ≤ (D-1)*(t+4)+2 := by
  exact MeshWalk.discoveryCost n D t i ht hi

theorem necessaryEnergy {X T : Type} [Fintype X] [Fintype T] [Nonempty T]
    (k : ℤ) (a : T → X → ℤ) (hk : 1 ≤ k) (ha : allFloors k a)
    (s : X → ℤ) (hs : ∀ x, s x = 1 ∨ s x = -1)
    (B E : ℝ) (h : ∀ t, (height (a t) s : ℝ)^2 ≤ B^2*E) :
    ((k:ℝ)-1)^2 ≤ 4 * B^2 * E := by
  exact MeshWalk.necessaryEnergy k a hk ha s hs B E h

theorem signPairs {X : Type} [Fintype X] (f : (X → Bool) → ℝ) :
    ∑ s : X → Bool, ∑ t : X → Bool, f (relative s t) =
      Fintype.card (X → Bool) * ∑ w : X → Bool, f w := by
  exact MeshWalk.signPairs f

theorem verticalStep (s t : Bool) (a b c d : ℝ) :
    diagonal s t a b c d = (a+b+c+d)/4 +
      (if s ^^ t then (-1:ℝ) else 1) * ((a-b-c+d)/4) := by
  exact MeshWalk.verticalStep s t a b c d

theorem tensorEstimate {I : Type} [Fintype I] (a : I → ℝ)
    (D : (I → ℝ) → I → ℝ) (u : I → I → ℝ)
    (ha : ∀ i, (a i)^2 ≤ 1)
    (hd : ∀ v, ∑ i, (D v i)^2 ≤ ∑ i, (1-(a i)^2)*(v i)^2) :
    ∑ i, ∑ j, (tensor D u i j)^2 ≤
      ∑ i, ∑ j, (1-a i*a j)^2 * (u i j)^2 := by
  exact MeshWalk.tensorEstimate a D u ha hd

theorem complementaryGap (a b e δ h r : ℝ)
    (he : 0 ≤ e) (ha : 0 ≤ a)
    (hδ : δ ≤ 1/1000) (hh : h ≤ 65/100) (hr : r ≤ 1/1000)
    (hu : (1-δ)*a^2 ≤ e*(h+r)*a)
    (hv : 2*b^2 ≤ e^2) :
    a^2 + b^2 ≤ 17/18 * e^2 := by
  exact MeshWalk.complementaryGap a b e δ h r he ha hδ hh hr hu hv

theorem groundEstimate (m C η A F e X Y : ℝ)
    (hc : 0 ≤ C) (hf : 0 ≤ F)
    (hX : (m-C*m^2)*A^2 ≤ X)
    (hY : -η*A*e ≤ Y)
    (hg : m*F ≤ 17/18*e^2) :
    (m-C*m^2-18*η^2)*(A^2+F) ≤ X + 2*Y + e^2 := by
  exact MeshWalk.groundEstimate m C η A F e X Y hc hf hX hY hg

theorem operatorStep {I : Type} [Fintype I]
    (Q : (I → ℝ) →ₗ[ℝ] (I → ℝ)) (ρ : ℝ)
    (hρ : 0 < ρ) (hs : ∀ f g, pair f (Q g) = pair g (Q f))
    (hq : bounded Q ρ) (f : I → ℝ) :
    pair (Q f) (Q f) ≤ ρ^2 * pair f f := by
  exact MeshWalk.operatorStep Q ρ hρ hs hq f

theorem operatorPowers {I : Type} [Fintype I]
    (Q : (I → ℝ) →ₗ[ℝ] (I → ℝ)) (ρ : ℝ)
    (hρ : 0 < ρ) (hs : ∀ f g, pair f (Q g) = pair g (Q f))
    (hq : bounded Q ρ) (f : I → ℝ) (L : ℕ) :
    pair f (Q^[L] f) ≤ ρ^L * pair f f := by
  exact MeshWalk.operatorPowers Q ρ hρ hs hq f L

theorem survival {I : Type} [Fintype I] (Z : I → ℝ)
    (u : Finset I) (hu : ∀ i ∈ u, Z i = 0)
    (r b : ℝ) (hr : 0 < r) (h₁ : ∑ i, Z i = Fintype.card I * r)
    (h₂ : ∑ i, (Z i)^2 ≤ (1+b) * Fintype.card I * r^2) :
    (u.card : ℝ) ≤ b * Fintype.card I := by
  exact MeshWalk.survival Z u hu r b hr h₁ h₂

end MeshWalkChallenge
