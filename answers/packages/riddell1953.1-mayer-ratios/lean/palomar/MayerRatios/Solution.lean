module

public import MayerRatios.Averages

public section

open MayerRatios

namespace MayerRatiosChallenge

open Filter Topology
open scoped BigOperators Classical

theorem mixture_window {t c ε : ℝ} {a : ℕ × ℕ → ℝ} {v : ℕ → ℝ} {n J : ℕ}
    (ht : 0 < t) (ht' : t ≤ 1) (he : 0 < ε) (he' : ε ≤ 1) (hc : 0 < c)
    (ha : ∀ i, 0 ≤ a i) (hv : ∀ l, HasSum (term t a l) (v l))
    (cap : ∀ l, v l ≤ 1) (hJ : 24 * (J : ℝ) ≤ ε * t * c * n) (hn : J ≤ n) :
    v (n + 1) ≤ (1 + ε) * v n + rare t c a (n + 1) + ((1 + ε / 2) ^ J)⁻¹ ∧
    v n ≤ (1 + ε) * v (n + 1) + rare t c a n + ((1 + ε / 2) ^ J)⁻¹ := by
  exact MayerRatios.mixture_window ht ht' he he' hc ha hv cap hJ hn

theorem mayer_ratio {R t c q : ℝ} {a : ℕ × ℕ → ℝ} {b : ℕ → ℝ}
    (hR : 0 < R) (ht : 0 < t) (ht' : t ≤ 1) (hc : 0 < c) (hc' : c ≤ 1)
    (ha : ∀ i, 0 ≤ a i)
    (hv : ∀ l, HasSum (term t a l) (normalized R b l))
    (pos : ∀ n, 0 < normalized R b n) (cap : ∀ n, normalized R b n ≤ 1)
    (split : ∀ i j, normalized R b i * normalized R b j ≤ normalized R b (i + j))
    (sharp : ∀ δ : ℝ, 0 < δ →
      ∃ n : ℕ, 1 ≤ n ∧ Real.exp (-δ * n) < normalized R b n)
    (hq : 0 < q) (hq' : q < 1)
    (hr : ∀ᶠ n in atTop, rare t c a n ≤ q ^ n) :
    Tendsto (fun n => b (n + 2) / b (n + 1)) atTop (𝓝 (-R⁻¹)) := by
  exact MayerRatios.mayer_ratio hR ht ht' hc hc' ha hv pos cap split sharp hq hq' hr

theorem scale_bound {v : ℕ → ℝ} {K : ℕ}
    (pos : ∀ j, 0 < v j) (cap : ∀ j, v j ≤ 1)
    (split : ∀ i j, v i * v j ≤ v (i + j))
    (sharp : ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, 1 ≤ n ∧ Real.exp (-δ * n) < v n)
    (cut : ∀ m : ℕ, 2 ≤ m →
      v m ≤ ∑ i ∈ splitSizes m, ((m : ℝ) - i + 1) * v i * v (m - i))
    (hK : 1 ≤ K) :
    ∃ j : ℕ, K < 3 * j ∧ j ≤ K ∧ 0 ≤ rate v j ∧ rate v j ≤ allowance K := by
  exact MayerRatios.scale_bound pos cap split sharp cut hK

theorem log_square_loss {v : ℕ → ℝ} {n : ℕ}
    (pos : ∀ j, 0 < v j) (cap : ∀ j, v j ≤ 1)
    (split : ∀ i j, v i * v j ≤ v (i + j))
    (sharp : ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, 1 ≤ n ∧ Real.exp (-δ * n) < v n)
    (cut : ∀ m : ℕ, 2 ≤ m →
      v m ≤ ∑ i ∈ splitSizes m, ((m : ℝ) - i + 1) * v i * v (m - i))
    (hn : 1 ≤ n) :
    -Real.log (v n) ≤
    (1 + Real.log n / Real.log (3 / 2)) * (6 * Real.log (n + 1 : ℝ) + 5) := by
  exact MayerRatios.log_square_loss pos cap split sharp cut hn

theorem critical_mass {f : ℕ → ℝ} {a b H : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hH : 0 ≤ H)
    (hf : ∀ i, 0 ≤ f i)
    (critical : ∀ z : ℝ, 1 < z → ¬ Summable (fun j => f j * z ^ j))
    (branch : ∀ j : ℕ, (j + 1 : ℝ) * f (j + 1) ≤ a * convolution f f j +
      b * forward (convolution (convolution f f) f) j) (N : ℕ) :
    H - (a * H ^ 2 + b * H ^ 3) / (N + 1 : ℝ) ≤ ∑ i ∈ Finset.range (N + 1), f i := by
  exact MayerRatios.critical_mass ha hb hH hf critical branch N

theorem susceptibility {χ D : ℝ → ℝ} {r α : ℝ}
    (ha : 0 ≤ α) (hlim : Tendsto χ (𝓝[<] r) atTop)
    (hd : ∀ᶠ x in 𝓝[<] r, HasDerivAt χ (D x) x ∧
      D x ≤ 2 * χ x ^ 2 + α * x * χ x ^ 3) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ x in 𝓝[<] r, 1 ≤ (r - x) * χ x ^ 2 * (2 * α * r + δ) := by
  exact MayerRatios.susceptibility ha hlim hd

theorem edge_bound {a r c : ℝ} {d : ℕ} {Q U D : ℝ → ℝ}
    (har : a < r) (hd : 1 ≤ d) (hc : 0 < c)
    (hQ : ∀ t ∈ Set.Ico a r, 0 < Q t ∧ Q t ≤ U t)
    (hQ' : ∀ t ∈ Set.Ico a r, HasDerivAt Q (U t) t)
    (hU' : ∀ t ∈ Set.Ico a r, HasDerivAt U (D t) t)
    (ode : ∀ t ∈ Set.Ico a r, c * U t ^ (d + 2) ≤ D t * Q t ^ d) :
    ∃ B > 0, ∀ t ∈ Set.Ico a r,
      Q t ≤ B ∧ (r - t) * U t ^ (d + 1) * ((d : ℝ) + 1) * c ≤ B ^ d := by
  exact MayerRatios.edge_bound har hd hc hQ hQ' hU' ode

theorem encode_errors {ι : Type*} (s : Finset ι) (d L : ι → ℝ) (k : ℝ)
    (hk : 0 < k) (hd : ∀ e ∈ s, 0 ≤ d e) (hL : ∀ e ∈ s, -d e ≤ L e) :
    (∀ e ∈ s, 1 / k < 2 / k + (⌊k * d e⌋₊ : ℝ) / k + L e) ∧
    ∑ e ∈ s, (⌊k * d e⌋₊ : ℝ) ≤ k * ∑ e ∈ s, d e := by
  exact MayerRatios.encode_errors s d L k hk hd hL

theorem layer_peak {h j : ℕ} {v V ε : ℝ} (a : ℕ → ℝ)
    (hh : 8 ≤ h) (hj : j < h) (hv : 0 ≤ v) (he : 0 ≤ ε)
    (ha : ∀ i < h, 0 ≤ a i)
    (strip : ∀ i < h, i < 2 ∨ h - 2 ≤ i → a i ≤ ε)
    (mean : ∑ i ∈ Finset.range h, a i = h * v)
    (variation : ∑ i ∈ Finset.Ico 2 (h - 3), |a (i + 1) - a i| ≤ V) :
    a j ≤ v + 8 * v / h + ε + V := by
  exact MayerRatios.layer_peak a hh hj hv he ha strip mean variation

theorem block_cost {ι : Type*} (s : Finset ι) (a b ψ : ι → ℝ)
    (M budget variation : ℝ) (hM : 1 ≤ M)
    (ha : ∀ i ∈ s, 0 < meanOffset (a i) (ψ i))
    (hb : ∑ i ∈ s, M * meanOffset (b i) (ψ i) ≤ budget)
    (hv : ∑ i ∈ s, M * (a i - b i) ≤ variation) :
    ∑ i ∈ s, 3 * (M - 1) * Real.log (meanOffset (a i) (ψ i))
      ≤ 3 * budget + 3 / 2 * variation - 3 * M * s.card + 3 * s.card := by
  exact MayerRatios.block_cost s a b ψ M budget variation hM ha hb hv

theorem pressure_limit {g e d : ℕ → ℝ} {Q : ℝ → ℝ} {k : ℝ → ℕ} {K : ℕ}
    (he : Tendsto e atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0)) (hk : Tendsto k atTop atTop)
    (reach : ∀ T : ℝ, ∀ᶠ j in atTop, ∃ t ≥ T, k t = j)
    (current : ∀ᶠ t in atTop, |Q t - g (k t)| ≤ d (k t))
    (lower : ∀ i ≥ K, ∀ᶠ t in atTop, g i - e i ≤ Q t)
    (compare : ∀ i ≥ K, ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, g j ≤ g i + e i + δ) :
    ∃ γ : ℝ, Tendsto g atTop (𝓝 γ) ∧ Tendsto Q atTop (𝓝 γ) ∧
      (∀ i ≥ K, |g i - γ| ≤ e i) ∧ (∀ᶠ t in atTop, |Q t - γ| ≤ e (k t) + d (k t)) := by
  exact MayerRatios.pressure_limit he hd hk reach current lower compare

theorem secant_bound {f : ℝ → ℝ} {t r u e c : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hs : u ≤ 1 / 2) (support : ∀ s, f t + (s - t) * r ≤ f s)
    (middle : c - e ≤ f t - t + 3 * Real.log t)
    (plus : f ((1 + u) * t) - (1 + u) * t + 3 * Real.log ((1 + u) * t) ≤ c + e)
    (minus : f ((1 - u) * t) - (1 - u) * t + 3 * Real.log ((1 - u) * t) ≤ c + e) :
    u * |t * (1 - r) - 3| ≤ 6 * u ^ 2 + 2 * e := by
  exact MayerRatios.secant_bound ht hu hs support middle plus minus

theorem density_limit {f r : ℝ → ℝ} {c : ℝ}
    (hp : Tendsto (fun t => f t - t + 3 * Real.log t) atTop (𝓝 c))
    (support : ∀ᶠ t in atTop, ∀ s, f t + (s - t) * r t ≤ f s) :
    Tendsto (fun t => t * (1 - r t)) atTop (𝓝 3) := by
  exact MayerRatios.density_limit hp support

theorem residual_bound (D y h : ℕ → ℝ) (N : ℕ) (h₀ : D 0 = 0)
    (hd : ∀ i, 0 ≤ D i) (hy : ∀ i, 0 ≤ y i) (hm : ∀ i, y (i + 1) ≤ y i) :
    |(∑ i ∈ Finset.range N, (D (i + 1) - D i) * (y i * h i)) - D N * y N * h N| ≤
    ∑ i ∈ Finset.range N, D (i + 1) *
      (y i * |h i - h (i + 1)| + (y i - y (i + 1)) * |h (i + 1)|) := by
  exact MayerRatios.residual_bound D y h N h₀ hd hy hm

theorem weighted_to_mean (a : ℕ → ℝ) {L c : ℝ}
    (series : Tendsto (fun n => ∑ j ∈ Finset.range n, (a j - c) / ((j : ℝ) + 1))
      atTop (𝓝 L)) :
    Tendsto (fun n => (∑ j ∈ Finset.range n, a j) / (n : ℝ)) atTop (𝓝 c) := by
  exact MayerRatios.weighted_to_mean a series

theorem interval_bound (a : ℕ → ℝ) {L : ℝ}
    (mean : Tendsto (fun n => (∑ j ∈ Finset.range n, a j) / (n : ℝ)) atTop (𝓝 L)) :
    ∀ δ > 0, ∀ᶠ n in atTop, ∀ m ≤ n,
      |(∑ j ∈ Finset.Ico m n, a j) - ((n : ℝ) - m) * L| ≤ δ * (n : ℝ) := by
  exact MayerRatios.interval_bound a mean

theorem entropy_tangent {x y T h D K L C : ℝ}
    (hy : 0 < y) (hx : y ≤ x) (hd : 0 ≤ D)
    (bound : x * (T + h) ≤ y * (T + 1 - Real.log y - L + D))
    (line : x * K + (y - x) * C ≤ y * L)
    (slope : Real.log x + C ≤ T) :
    h + Real.log x + K - 1 ≤ D := by
  exact MayerRatios.entropy_tangent hy hx hd bound line slope

theorem deficit_tail {B : ℕ → ℝ} {L : ℝ}
    (h₂ : 4 ≤ B 2) (h₃ : 10 ≤ B 3) (h₄ : 18.364 ≤ B 4)
    (h₅ : 4 ^ 4 * 0.1096 ≤ B 5) (h₆ : 4 ^ 5 * 0.01 ≤ B 6)
    (series : Tendsto (fun n => ∑ i ∈ Finset.range n, correction B i) atTop (𝓝 L))
    (entropy : L ≤ 1 - 0.779 + 3 * Real.log 3) :
    ∃ T : ℝ, 0.386 < T ∧
      Tendsto (fun n => ∑ i ∈ Finset.range n, -correction B (5 + i)) atTop (𝓝 T) := by
  exact MayerRatios.deficit_tail h₂ h₃ h₄ h₅ h₆ series entropy

theorem negative_tail {B : ℕ → ℝ} {L T : ℝ}
    (h₂ : 4 ≤ B 2) (h₃ : 10 ≤ B 3) (h₄ : 18.364 ≤ B 4) (h₅ : 4 ^ 4 * 0.1096 ≤ B 5)
    (h₆ : 39 ≤ B 6) (h₇ : 52 ≤ B 7) (h₈ : 55 ≤ B 8)
    (series : Tendsto (fun n => ∑ i ∈ Finset.range n, probe B i) atTop (𝓝 L))
    (entropy : L ≤ 1 + 3 * Real.log 37 - 0.779)
    (negative : Tendsto (fun n => ∑ i ∈ Finset.range n, max 0 (-probe B (7 + i)))
      atTop (𝓝 T)) :
    0.020 < T := by
  exact MayerRatios.negative_tail h₂ h₃ h₄ h₅ h₆ h₇ h₈ series entropy negative

end MayerRatiosChallenge
