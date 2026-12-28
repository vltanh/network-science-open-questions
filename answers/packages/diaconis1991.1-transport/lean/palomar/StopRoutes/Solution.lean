module

public import StopRoutes.Main

public section
open Finset
open scoped Classical
open StopRoutes

namespace StopRoutesChallenge

theorem commonLaw {X I : Type} [Fintype X] (p : X → ℝ) (P Z : X → X → ℝ)
    (σ G : I → X → ℝ) (w : X → ℝ) (h : Kernel p P Z) (hg : Starts p P σ G)
    (hw : Envelope G w) : IsLeast {t | Feasible P σ t} (∑ z, w z) := by
  exact StopRoutes.commonLaw p P Z σ G w h hg hw

theorem pairLaw {X : Type} [Fintype X] (p : X → ℝ) (P Z : X → X → ℝ)
    (h : Kernel p P Z) (hg : Starts p P Point Z) (x y : X) :
    IsLeast {t | Feasible P (fun b : Bool => Point (if b then x else y)) t} (halfDist Z x y) := by
  exact StopRoutes.pairLaw p P Z h hg x y

theorem resetLaw {X : Type} [Fintype X] (p : X → ℝ) (P Z : X → X → ℝ)
    (a : X → ℝ) (h : Kernel p P Z) (hg : Starts p P Point Z)
    (hr : ∀ i z, p i * Z i z = p z * Z z i)
    (ha : ∀ i z, 0 ≤ Z i z + a i * p z) (he : ∀ i, ∃ z, Z i z + a i * p z = 0) :
    (∀ i, IsLeast {t | ∃ v, Exit P (Point i) p v ∧ ∑ z, v z = t} (a i)) ∧
    IsLeast {t | Feasible P Point t} (∑ i, p i * a i) ∧
    ∀ x y, halfDist Z x y ≤ ∑ i, p i * a i := by
  exact StopRoutes.resetLaw p P Z a h hg hr ha he

theorem coupled {X : Type} [Fintype X] (Z C : X → X → ℝ) (x y : X)
    (hc : ∀ i j, 0 ≤ C i j)
    (he : ∀ i, Z x i - Z y i = (∑ j, C i j) - ∑ j, C j i) :
    halfDist Z x y ≤ ∑ i, ∑ j, C i j := by
  exact StopRoutes.coupled Z C x y hc he

theorem oscillation {X : Type} [Fintype X] (p : X → ℝ) (P Z : X → X → ℝ)
    (f : X → ℝ) (x y : X) (t : ℝ) (hg : Starts p P Point Z)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hx : f x = 1) (hy : f y = 0)
    (ht : ∀ i, t * (f i - ∑ j, P i j * f j) = f i - ∑ j, p j * f j) :
    t ≤ halfDist Z x y := by
  exact StopRoutes.oscillation p P Z f x y t hg hf hx hy ht

theorem gradient {X : Type} [Fintype X] (p : X → ℝ) (P Z : X → X → ℝ)
    (Q : X → X → ℝ) (h : Kernel p P Z) (hq : ∀ x y, Q x y = p x * P x y)
    (hs : ∀ x y, Q x y = Q y x) (hc : ∀ x, ∑ i, Z x i = 0) :
    (∀ i x y, 0 ≤ current Q Z i x y) ∧
    (∀ i x, (∑ y, (current Q Z i x y - current Q Z i y x)) = p x * (Point x i - p i)) ∧
    ∀ x y, (∑ i, current Q Z i x y) = Q x y * halfDist Z x y := by
  exact StopRoutes.gradient p P Z Q h hq hs hc

theorem firstMoment {X : Type} [Fintype X] (p : X → ℝ)
    (P Z Q d : X → X → ℝ)
    (h : Kernel p P Z) (hq : ∀ x y, Q x y = p x * P x y)
    (hs : ∀ x y, Q x y = Q y x) (hc : ∀ x, ∑ i, Z x i = 0) (hd : Distance d) :
    mean p d ≤ ∑ x, ∑ y, Q x y * halfDist Z x y * d x y := by
  exact StopRoutes.firstMoment p P Z Q d h hq hs hc hd

theorem tensor {X : Type} [Fintype X] (p : X → ℝ) (Q d : X → X → ℝ)
    (t : ℝ) (hp : Prob p) (hq : ∀ x y, 0 ≤ Q x y) (hd : Distance d)
    (ht : 0 ≤ t) (hb : Poincare p Q t) :
    second p d - (mean p d) ^ 2 ≤ t * energy Q d := by
  exact StopRoutes.tensor p Q d t hp hq hd ht hb

theorem transport {X : Type} [Fintype X] (p : X → ℝ)
    (P Z Q d : X → X → ℝ) (t : ℝ)
    (h : Kernel p P Z) (hq : ∀ x y, Q x y = p x * P x y)
    (hs : ∀ x y, Q x y = Q y x) (hc : ∀ x, ∑ i, Z x i = 0) (hd : Distance d)
    (ht : 0 ≤ t) (hb : Poincare p Q t) :
    second p d ≤ (t + energy Q (halfDist Z)) * energy Q d := by
  exact StopRoutes.transport p P Z Q d t h hq hs hc hd ht hb

theorem substitute {X : Type} [Fintype X] (Q Z a : X → X → ℝ)
    (hq : ∀ x y, 0 ≤ Q x y) (ha : ∀ x y, x ≠ y → halfDist Z x y ≤ a x y) :
    energy Q (halfDist Z) ≤ ∑ x, ∑ y, if x = y then 0 else Q x y * a x y ^ 2 := by
  exact StopRoutes.substitute Q Z a hq ha

theorem resistance {X : Type} [Fintype X] (p : X → ℝ)
    (P Z Q d : X → X → ℝ)
    (uses : X → X → Prop) (h : Kernel p P Z) (hq : ∀ x y, Q x y = p x * P x y)
    (hs : ∀ x y, Q x y = Q y x) (hc : ∀ x, ∑ i, Z x i = 0) (hd : Distance d)
    (hu : ∀ x y, uses x y → ¬uses y x)
    (hr : ∀ x y, Q x y * d x y ≤ 1) :
    arcCost p d uses ≤
      (∑ x, ∑ y, if x ≠ y ∧ 0 < Q x y then halfDist Z x y else 0) / 2 := by
  exact StopRoutes.resistance p P Z Q d uses h hq hs hc hd hu hr

theorem lengthCost {X : Type} [Fintype X] (p : X → ℝ) (Q d : X → X → ℝ)
    (uses : X → X → Prop) (a b : X) (l : X → X → ℝ) (n : ℝ)
    (hp : Prob p) (ha : 0 < Q a b)
    (hl : ∀ x y, uses x y → l x y ≤ n * (Q a b * d x y)) :
    arcCost p l uses / Q a b ≤ n * arcCost p d uses := by
  exact StopRoutes.lengthCost p Q d uses a b l n hp ha hl

end StopRoutesChallenge
