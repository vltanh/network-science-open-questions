module

public import ThetaSum.Clones

public section
open Finset
open ThetaSum
open scoped Classical

namespace ThetaSumChallenge

theorem greedy {n : ℕ} (p : Fin n → ℝ) (m : ℕ)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∃ i, 0 < p i) :
    ∃ (t : Fin n → ℕ) (l : ℝ), ∑ i, t i = m ∧ Supports p t l := by
  exact ThetaSum.greedy p m hp hp'

theorem atPrice {n : ℕ} (p : Fin n → ℝ) (t s : Fin n → ℕ) (l : ℝ)
    (ht : Supports p t l) (hs : ∑ i, s i = ∑ i, t i) :
    value p s ≤ value p t := by
  exact ThetaSum.atPrice p t s l ht hs

theorem squareGrid (x : ℝ) (hx : 0 ≤ x) :
    ∃ j : ℕ, (x - √(j : ℝ))^2 ≤ 1 / 4 := by
  exact ThetaSum.squareGrid x hx

theorem allocation {n : ℕ} (p : Fin n → ℝ) (m : ℕ)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∃ i, 0 < p i) (hm : (n : ℝ) ≤ 4 * m) :
    ∃ t : Fin n → ℕ, ∑ i, t i = m ∧
      ((m : ℝ) - n / 4) * ∑ i, (p i)^2 ≤ (value p t)^2 := by
  exact ThetaSum.allocation p m hp hp' hm

theorem combine (x y e f : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : Fits x e) (hf : Fits y f) :
    Fits (x+y) (e+f-1/4) := by
  exact ThetaSum.combine x y e f hx hy he hf

theorem envelope {n : ℕ} (p : Fin n → ℝ) (t : Fin n → ℕ) (l : ℝ)
    (hn : 0 < n) (hp : ∀ i, 0 ≤ p i) (ht : Supports p t l) :
    ∃ c : ℝ, 0 ≤ c ∧ value p t = l * (((∑ i, t i : ℕ) : ℝ) + c) ∧
      Fits c ((∑ i, (p i / (2*l))^2) - c - ((n : ℝ) - 1) / 4) := by
  exact ThetaSum.envelope p t l hn hp ht

theorem gram {n : ℕ} {α : Type} [Fintype α] (u : Fin n → α → ℝ) (t : Fin n → ℕ)
    (hu : ∀ i, pair (u i) (u i) = 1) (a b : Copies t) :
    pair (lift u t a) (lift u t b) =
      if a.1 = b.1 then (if a = b then 1 else 0)
      else pair (u a.1) (u b.1) / (√(t a.1 : ℝ) * √(t b.1 : ℝ)) := by
  exact ThetaSum.gram u t hu a b

theorem transfer {n : ℕ} {α : Type} [Fintype α] (u : Fin n → α → ℝ)
    (h : α → ℝ) (m : ℕ) (hu : ∀ i, pair (u i) (u i) = 1) (hh : pair h h = 1)
    (hp : ∀ i, 0 ≤ pair (u i) h) (hp' : ∃ i, 0 < pair (u i) h)
    (hm : (n : ℝ) ≤ 4 * m) :
    ∃ t : Fin n → ℕ, Fintype.card (Copies t) = m ∧
      (∀ a, pair (lift u t a) (lift u t a) = 1) ∧
      (∀ a b, a ≠ b → (a.1 = b.1 ∨ pair (u a.1) (u b.1) = 0) →
        pair (lift u t a) (lift u t b) = 0) ∧
      ((m : ℝ) - n / 4) * ∑ i, (pair (u i) h)^2 ≤
        pair (∑ a, lift u t a) (∑ a, lift u t a) := by
  exact ThetaSum.transfer u h m hu hh hp hp' hm

end ThetaSumChallenge
