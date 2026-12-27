module

public import SpectralMatching.Finite

public section

open Finset SpectralMatching

namespace SpectralMatchingChallenge

variable {V : Type} [Fintype V] [DecidableEq V]
variable {P W : V → V → ℝ} {σ : V → V} {β t ρ ε d L U : ℝ}
variable {x z : V} {n : ℕ} {r : V → ℝ}

theorem switch_identity (sym : ∀ a b, P a b = P b a)
    (n : ℕ) (F : Finset V) (x z : V) :
    ∑ π ∈ matchings (insert x (insert z F)),
        matchingWeight P π * bridge P π (n+1) F x z =
      ∑ σ ∈ matchings F, matchingWeight P σ * bridge P σ n F (σ x) z := by
  exact SpectralMatching.switch_identity sym n F x z

theorem bridge_reverse (sym : ∀ a b, P a b = P b a) (hi : Function.Involutive σ)
    (n : ℕ) (F : Finset V) (stable : ∀ a ∈ F, σ a ∈ F) (x z : V) :
    bridge P σ n F x z = bridge P σ n F (σ z) (σ x) := by
  exact SpectralMatching.Switching.bridge_reverse sym hi n F stable x z

theorem positive_perfect (even : Even (Fintype.card V)) (sym : ∀ a b, P a b = P b a)
    (hp : ∀ a b, 0 ≤ P a b)
    (walk : ∀ σ : V → V, Function.Involutive σ → ∀ x z, x ≠ z → σ x = x → σ z = z →
      ∃ k, 0 < bridge P σ k ∅ x z) :
    ∃ σ ∈ matchings (∅ : Finset V), 0 < matchingWeight P σ ∧ ∀ v, 0 < P v (σ v) := by
  exact SpectralMatching.positive_perfect even sym hp walk

theorem ratio_scale (scale : ∀ i j, P i j = r i * r j * W i j)
    (hr : ∀ i, 0 < r i) (hxz : x ≠ z) :
    partition W {x,z} / partition W ∅ =
      r x * r z * (partition P {x,z} / partition P ∅) := by
  exact SpectralMatching.ratio_scale scale hr hxz

theorem near_switch_bounds (even : Even (Fintype.card V)) (sym : ∀ a b, P a b = P b a)
    (hp : ∀ a b, 0 ≤ P a b) (cap : ∀ a b, P a b ≤ β)
    (scale : ∀ a b, W a b = d * P a b) (hd : 0 < d)
    (hn : 2 ≤ n) (hL : 0 < L)
    (fwd : ∀ π : V → V, Function.Involutive π → ∀ a b, a ≠ b → π a ≠ b →
      L ≤ bridge P π n ∅ a b ∧ bridge P π n ∅ a b ≤ U)
    (rev : ∀ σ : V → V, Function.Involutive σ → ∀ a b, a ≠ b → σ a ≠ b →
      L ≤ bridge P σ (n-1) ∅ a b ∧ bridge P σ (n-1) ∅ a b ≤ U) :
    ((Fintype.card V).choose 2 : ℝ) * (L / (U + L * β)) / d ≤ nearWeight W / partition W ∅ ∧
      nearWeight W / partition W ∅ ≤ ((Fintype.card V).choose 2 : ℝ) * (U / L) / d := by
  exact SpectralMatching.near_switch_bounds even sym hp cap scale hd hn hL fwd rev

theorem collision_loss (hp : ∀ x y, 0 ≤ P x y) (cap : ∀ x y, P x y ≤ β)
    (row : ∀ x, ∑ y, P x y = 1) (hi : Function.Involutive σ) (k : ℕ)
    (F : Finset V) (x z : V) (hx : x ∉ F) (hz : z ∉ F) (ne : x ≠ z) (hn : σ x ≠ z) :
    unrestricted P σ k x z ≤ bridge P σ (k+1) F x z +
      (k : ℝ) * (F.card + (k : ℝ) + 3) * β^2 := by
  exact SpectralMatching.collision_loss hp cap row hi k F x z hx hz ne hn

theorem spectral_ratio (even : Even (Fintype.card V))
    (sym : ∀ a b, P a b = P b a) (row : ∀ x, ∑ y, P x y = 1)
    (hp : ∀ x y, 0 ≤ P x y) (cap : ∀ x y, P x y ≤ β)
    (scale : ∀ x y, W x y = d * P x y) (hd : 0 < d)
    (gap : ∀ f : V → ℝ, ∑ y, f y = 0 →
      ∑ x, (∑ y, P x y * f y)^2 ≤ ρ^2 * ∑ y, (f y)^2)
    (hρ : ρ^2 ≤ 1) (ht : Fintype.card V * t = 1) (k : ℕ)
    (he : 0 ≤ ε) (mixing : (ρ^2)^k * β ≤ ε^2)
    (L : ℝ) (hL : L = t - ε - ((k : ℝ)+1) * (k+4) * β^2) (hl : 0 < L) :
    0 < partition W ∅ ∧
      ((Fintype.card V).choose 2 : ℝ) * (L / (t + ε + L * β)) / d ≤
        nearWeight W / partition W ∅ ∧
      nearWeight W / partition W ∅ ≤ ((Fintype.card V).choose 2 : ℝ) * ((t + ε) / L) / d := by
  exact SpectralMatching.spectral_ratio even sym row hp cap scale hd gap hρ ht k he mixing L hL hl

theorem budget_loss {r : ℕ → ℝ} (hp : ∀ a b, 0 ≤ P a b) (sym : ∀ a b, P a b = P b a)
    (row : ∀ x, ∑ y, P x y = 1) (hi : Function.Involutive σ)
    (cap : ∀ k x z, walk P σ k x z ≤ r k) (x z : V)
    (hx : x ≠ z) (hn : σ x ≠ z) (k : ℕ) :
    walk P σ k x z ≤ bridge P σ k ∅ x z + budget r k 0 := by
  exact SpectralMatching.budget_loss hp sym row hi cap x z hx hn k

theorem spectral_budget (even : Even (Fintype.card V))
    (sym : ∀ a b, P a b = P b a) (row : ∀ x, ∑ y, P x y = 1)
    (hp : ∀ x y, 0 ≤ P x y) (cap : ∀ x y, P x y ≤ β)
    (scale : ∀ x y, W x y = d * P x y) (hd : 0 < d)
    (gap : ∀ f : V → ℝ, ∑ y, f y = 0 →
      ∑ x, (∑ y, P x y * f y)^2 ≤ ρ^2 * ∑ y, (f y)^2)
    (hρ : 0 ≤ ρ) (ht : Fintype.card V * t = 1) (k : ℕ)
    (L U : ℝ) (hl : 0 < L)
    (forward : L ≤ t - β * ρ^(k+1) - budget (envelope t β ρ) (k+3) 0)
    (reverse : L ≤ t - β * ρ^k - budget (envelope t β ρ) (k+2) 0)
    (uf : t + β * ρ^(k+1) ≤ U) (ur : t + β * ρ^k ≤ U) :
    0 < partition W ∅ ∧
      ((Fintype.card V).choose 2 : ℝ) * (L / (U + L * β)) / d ≤
        nearWeight W / partition W ∅ ∧
      nearWeight W / partition W ∅ ≤ ((Fintype.card V).choose 2 : ℝ) * (U / L) / d := by
  exact SpectralMatching.spectral_budget even sym row hp cap scale hd gap hρ ht k L U hl forward reverse uf ur

end SpectralMatchingChallenge
