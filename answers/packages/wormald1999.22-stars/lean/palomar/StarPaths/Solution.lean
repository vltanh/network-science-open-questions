module

public import StarPaths.Comparison

public section
open Finset
open StarPaths
open scoped Classical

namespace StarPathsChallenge

theorem depletion (y : ℝ) (h : y ≤ 1) :
    -1 + 2*y - 2*y/(2-y) ≤ -(1/2) := by
  exact StarPaths.depletion y h

theorem available (j : ℕ) (h : 3 ≤ j) (hn : j ≠ 4) :
    ∃ a b c : ℕ, j = 3*a + 5*b + 7*c := by
  exact StarPaths.available j h hn

theorem changeWeight (s : Finset ℕ) (j k : ℕ → ℝ)
    (h : ∀ i ∈ s, j i ≠ 0) :
    cycleWeight s k = cycleWeight s j * ∏ i ∈ s, j i / k i := by
  exact StarPaths.changeWeight s j k h

theorem hitWeight {V : Type} (s : Finset V) (p k : V → ℝ) (j μ η : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (h : ∑ i ∈ s, p i ≤ 1)
    (hh : 1-η ≤ μ*(∑ i ∈ s, p i))
    (hk : ∀ i ∈ s, 0 < k i)
    (he : ∀ i ∈ s, μ*k i - j ≤ η*k i) (hn : 0 ≤ η) :
    1-2*η ≤ ∑ i ∈ s, p i * (j / k i) := by
  exact StarPaths.hitWeight s p k j μ η hp h hh hk he hn

theorem iteration (Z e r : ℕ → ℝ) (n : ℕ) (hz : 0 ≤ Z 0)
    (he : ∀ i < n, 0 ≤ e i ∧ e i ≤ 1) (hr : ∀ i < n, 0 ≤ r i)
    (h : ∀ i < n, (1-e i)*Z i - r i ≤ Z (i+1)) :
    (1-∑ i ∈ range n, e i)*Z 0 - ∑ i ∈ range n, r i ≤ Z n := by
  exact StarPaths.iteration Z e r n hz he hr h

theorem closure (c : ℕ) (j b₁ γ : ℝ) :
    ∑ r ∈ range (c+1), (2*j*γ)^r * b₁^(c-r) * (c.choose r : ℝ) =
      (b₁+2*j*γ)^c := by
  exact StarPaths.closure c j b₁ γ

theorem pointComparison {V : Type} [Fintype V] (p q w : V → ℝ) (C ε : ℝ)
    (hp : mass p univ = 1) (hw : 1-ε ≤ mass w univ)
    (hl : ∀ x, w x ≤ p x) (hu : ∀ x, w x ≤ C*q x)
    (A : Finset V) : mass p A ≤ C * mass q A + ε := by
  exact StarPaths.pointComparison p q w C ε hp hw hl hu A

theorem transfer {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]
    (p q : ∀ n, Ω n → ℝ)
    (hp : ∀ n, mass (p n) univ = 1) (hq : ∀ n, mass (q n) univ = 1)
    (hn : ∀ n x, 0 ≤ p n x ∧ 0 ≤ q n x)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ n in Filter.atTop,
      ∃ w v : Ω n → ℝ, 1-ε ≤ mass w univ ∧ 1-ε ≤ mass v univ ∧
        (∀ x, w x ≤ p n x) ∧ (∀ x, w x ≤ C*q n x) ∧
        (∀ x, v x ≤ q n x) ∧ (∀ x, v x ≤ C*p n x)) :
    contiguous p q := by
  exact StarPaths.transfer p q hp hq hn h

end StarPathsChallenge
