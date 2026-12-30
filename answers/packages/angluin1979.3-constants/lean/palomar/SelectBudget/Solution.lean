module

public import SelectBudget.Marking

public section
open Finset Real
open SelectBudget
open scoped Classical

namespace SelectBudgetChallenge

theorem transfer {X I : Type} (A B : Finset X) (σ : X → X) (w : X → ℝ)
    (L : X → Finset I) (d : X → I → ℝ) (a : ℝ)
    (hw : ∀ x ∈ B, 0 ≤ w x) (hi : Set.InjOn σ A) (hm : ∀ x ∈ A, σ x ∈ B)
    (hd : ∀ x ∈ A, ∀ i ∈ L x, 0 < d x i)
    (ha : ∀ x ∈ A, ∑ i ∈ L x, 1 / d x i ≤ a)
    (hc : ∀ x ∈ A, w x * (∏ i ∈ L x, d x i) ≤
      w (σ x) * ∏ i ∈ L x, (d x i + 1)) :
    ∑ x ∈ A, w x ≤ exp a * ∑ x ∈ B, w x := by
  exact SelectBudget.transfer A B σ w L d a hw hi hm hd ha hc

theorem favorite {V : Type} (R : Finset V) (f : V → ℝ) (k : ℕ)
    (v : V) (hv : v ∈ R) (hf : ∀ i ∈ R, 0 ≤ f i) (hm : ∀ i ∈ R, f i ≤ f v) :
    (k:ℝ) * (∑ s ∈ R.powersetCard k, ∏ j ∈ s, f j) ≤
      R.card * ∑ s ∈ R.powersetCard k, if v ∈ s then (∏ j ∈ s, f j) else 0 := by
  exact SelectBudget.favorite R f k v hv hf hm

theorem weights (m : GoalKind) (j : ℕ) :
    1 ≤ weight m (j+1) ∧ weight m (j+1) ≤ rate m j ∧
    rate m j * (weight m (j+1) - weight m j) = weight m (j+1) ∧
    (m = .matching → (j:ℝ)+1 ≤ weight m (j+1)^2 ∧
      weight m (j+1)^2 ≤ 2*(j:ℝ)+1) := by
  exact SelectBudget.weights m j

theorem upper (m : GoalKind) (D : ℝ) (hD : 1 ≤ D)
    (p : ℕ → ℕ → ℝ) (hp : valid p) (t j : ℕ)
    (h : ∀ s i, i < j → rate m i / D ≤ p s i) :
    survival p t j ≤ scale m D t j := by
  exact SelectBudget.upper m D hD p hp t j h

theorem lower (m : GoalKind) (D : ℝ) (hD : 1 ≤ D)
    (p : ℕ → ℕ → ℝ) (hp : valid p) (t j k : ℕ) (hk : k ≤ j)
    (h : ∀ s i, i < k → p s i ≤ rate m i / D)
    (hc : ∀ i, i < k → rate m i ≤ D) :
    scale m D t k / (1 + scale m D t k) ≤ survival p t j := by
  exact SelectBudget.lower m D hD p hp t j k hk h hc

theorem meanProduct {V : Type} (f : V → ℝ) (s : Finset V)
    (hf : ∀ i ∈ s, 0 ≤ f i) (k : ℕ) (hk : k ≤ s.card) :
    draw f s k ≤ ((∑ i ∈ s, f i) / (s.card : ℝ))^k := by
  exact SelectBudget.meanProduct f s hf k hk

theorem noMarks {V : Type} (q : V → ℝ) (s : Finset V)
    (hq : ∀ i ∈ s, q i ≤ 1) (k : ℕ) (hk : k ≤ s.card) :
    draw (fun i => 1 - q i) s k ≤ exp (-(k:ℝ) * (∑ i ∈ s, q i) / s.card) := by
  exact SelectBudget.noMarks q s hq k hk

end SelectBudgetChallenge
