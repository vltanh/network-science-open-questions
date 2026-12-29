module

public import Posterior.Characterization

public section
open Finset
open Posterior
open scoped Classical

namespace PosteriorChallenge

theorem properScore {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y]
    (a : X → ℝ) (p q : X → Y → ℝ)
    (ha : ∀ x, 0 < a x) (hp : ∀ x y, 0 < p x y) (hq : ∀ x y, 0 < q x y) :
    average a q (score a p) ≤ info a q := by
  exact Posterior.properScore a p q ha hp hq

theorem comparison {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Lattice Y]
    (a : X → ℝ) (p q : X → Y → ℝ)
    (ha : ∀ x, 0 < a x) (hp : ∀ x y, 0 < p x y) (hq : ∀ x y, 0 < q x y)
    (hd : dominates p q) (hs : ∀ x, submodular (score a p x)) :
    info a p ≤ info a q := by
  exact Posterior.comparison a p q ha hp hq hd hs

theorem defect {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Lattice Y]
    (a : X → ℝ) (p q : X → Y → ℝ)
    (ha : ∀ x, 0 < a x) (hp : ∀ x y, 0 < p x y) (hq : ∀ x y, 0 < q x y)
    (hd : dominates p q) (b : X → Y → ℝ)
    (hs : ∀ x, submodular (fun y ↦ score a p x y - b x y)) :
    info a p - info a q ≤ average a p b - average a q b := by
  exact Posterior.defect a p q ha hp hq hd b hs

theorem productBound {X ι : Type} [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι]
    {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (a : X → ℝ) (p : X → (∀ i, A i) → ℝ) (ha : ∀ x, 0 < a x) (h : ∑ x, a x = 1)
    (hp : ∀ x y, 0 < p x y) (hrow : ∀ x, ∑ y, p x y = 1) :
    info a (separate p) ≤ ∑ i, info a (marginal p i) := by
  exact Posterior.productBound a p ha h hp hrow

theorem subadditive {X ι : Type} [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι]
    {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, LinearOrder (A i)]
    (a : X → ℝ) (p : X → (∀ i, A i) → ℝ) (ha : ∀ x, 0 < a x) (h : ∑ x, a x = 1)
    (hp : ∀ x y, 0 < p x y) (hrow : ∀ x, ∑ y, p x y = 1)
    (hd : dominates p (separate p)) (hs : ∀ x, submodular (score a p x)) :
    info a p ≤ ∑ i, info a (marginal p i) := by
  exact Posterior.subadditive a p ha h hp hrow hd hs

theorem factorCriterion {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Lattice Y]
    (a : X → ℝ) (p : X → Y → ℝ) (ha : ∀ x, 0 < a x) (hp : ∀ x y, 0 < p x y)
    (w : X → Y → ℝ) (hw : ∀ x y, 0 < w x y)
    (hr : ∀ x y, a x * p x y / output a p y = w x y / ∑ j, w j y)
    (hm : ∀ x y z, w x (y ⊓ z) * w x (y ⊔ z) = w x y * w x z)
    (hc : ∀ x j y z,
      0 ≤ (w x y * w j (y ⊓ z) - w j y * w x (y ⊓ z)) *
          (w x z * w j (y ⊓ z) - w j z * w x (y ⊓ z))) :
    ∀ x, submodular (score a p x) := by
  exact Posterior.factorCriterion a p ha hp w hw hr hm hc

theorem decouple {Ω U : Type} [Fintype Ω] [Preorder U]
    (p : Ω → ℝ) (u : Ω → U) (v : Ω → ℕ) (n : ℕ)
    (hone : ∑ y, p y = 1) (hv : ∀ y, v y ≤ n)
    (ha : ∀ (g : U → ℝ), Monotone g → ∀ k < n,
      (∑ y, p y * g (u y)) * (∑ y, if k < v y then p y else 0) ≤
      ∑ y, if k < v y then p y * g (u y) else 0)
    (f : U → ℕ → ℝ) (hf : ∀ k < n, Antitone (fun u ↦ f u (k+1) - f u k)) :
    ∑ y, p y * f (u y) (v y) ≤ ∑ y, p y * ∑ z, p z * f (u y) (v z) := by
  exact Posterior.decouple p u v n hone hv ha f hf

theorem exactCriterion {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Lattice Y]
    (a : X → ℝ) (p : X → Y → ℝ) (ha : ∀ x, 0 < a x) (hp : ∀ x y, 0 < p x y) :
    (∀ x, submodular (score a p x)) ↔
    (∀ q : X → Y → ℝ, (∀ x y, 0 < q x y) → dominates p q → info a p ≤ info a q) := by
  exact Posterior.exactCriterion a p ha hp

end PosteriorChallenge
