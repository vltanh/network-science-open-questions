module

public import TraceBases.Main

public section
open Finset Filter Topology
open scoped Classical
open TraceBases

namespace TraceBasesChallenge

theorem threshold (p : ℕ) (hp : 2 ≤ p) :
    let q := 2*p-1
    let L := firstRank q
    2 ≤ L ∧ (2*L-3)^2 ≤ q ∧ q < (2*L-1)^2 ∧
    ((2*L-3)^2 = q ↔ ∃ j : ℕ, j^2 = q) ∧ (3 ≤ p → L < p) := by
  exact TraceBases.threshold p hp

theorem reality (z : ℂ) (a b : ℝ) (hb : b < ‖z‖^2)
    (he : z^2 - (a:ℂ)*z + (b:ℂ) = 0) : z.im = 0 := by
  exact TraceBases.reality z a b hb he

theorem compactification {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (T : Finset ι) (d : ι → ℕ) (l : ℕ → ι → ℕ)
    (z : ℕ → ℂ) (x : ℂ) (hx : ‖x‖ < 1) (hz : Tendsto z atTop (𝓝 x))
    (hf : ∀ i ∈ T, ∀ n, l n i = d i) (hu : ∀ i ∉ T, Tendsto (fun n => l n i) atTop atTop)
    (hr : ∀ n, (1 - H * Matrix.diagonal (fun i => z n ^ l n i)).det = 0) :
    (1 - H * Matrix.diagonal (fun i => if i ∈ T then x ^ d i else 0)).det = 0 := by
  exact TraceBases.compactification H T d l z x hx hz hf hu hr

theorem geometricTail (q u : ℝ) (p : ℕ) (hq : 0 < q) (hu : 0 < u) (ht : q*u^2 < 1) :
    Summable (fun n : ℕ => (n+1:ℝ)^p * q^n * u^(2*n)) := by
  exact TraceBases.geometricTail q u p hq hu ht

theorem chebyshev (q x : ℝ) (hq : 1 < q) (hx : q < x^2) :
    1 < (x^2-1)/(x^2-q) ∧
    ∀ z : ℝ, (1-z^2) = -(1-x*z)*(1-q/x*z)/q +
      (x^2-1)/(x^2-q)*(1-q/x*z) +
      ((q/x)^2-1)/((q/x)^2-q)*(1-x*z) := by
  exact TraceBases.chebyshev q x hq hx

theorem errorSeries (s : ℝ) (e : ℕ → ℂ) (C : ℝ) (p : ℕ) (hs : 0 < s) (hc : 0 ≤ C)
    (he : ∀ n : ℕ, ‖e n‖ ≤ C * (n+1:ℝ)^p * s^n) :
    ∃ E : ℂ → ℂ, AnalyticOnNhd ℂ E (Metric.ball 0 (1/s)) ∧
      ∀ z ∈ Metric.ball (0:ℂ) (1/s), HasSum (fun n => e n * z^n) (E z) := by
  exact TraceBases.errorSeries s e C p hs hc he

theorem termSeries (a b z : ℂ) (h : ℕ) (hz : ‖b*z‖ < 1) :
    HasSum (fun n => term a b h n * z^n) (a / (1-b*z)^(h+1)) := by
  exact TraceBases.termSeries a b z h hz

theorem clearing (s : ℝ) (g : ℕ → ℂ) (I : Finset ℕ) (a b : ℕ → ℂ) (h : ℕ → ℕ)
    (e : ℕ → ℂ) (C : ℝ) (p : ℕ) (U : Set ℂ) (F : ℂ → ℂ)
    (hs : 0 < s) (hc : 0 ≤ C) (he : ∀ n : ℕ, ‖e n‖ ≤ C * (n+1:ℝ)^p * s^n)
    (hg : ∀ n, g n = e n + ∑ i ∈ I, term (a i) (b i) (h i) n)
    (h₀ : 0 ∈ U) (hu : IsPreconnected U) (hl : U ⊆ Metric.ball 0 (1/s))
    (ha : AnalyticOnNhd ℂ F U) (hf : ∀ᶠ z in 𝓝 (0:ℂ), HasSum (fun n => g n * z^n) (F z)) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (Metric.ball 0 (1/s)) ∧
      ∀ z ∈ U, den I b h z * F z = H z := by
  exact TraceBases.clearing s g I a b h e C p U F hs hc he hg h₀ hu hl ha hf

theorem finitePoles (s : ℝ) (g : ℕ → ℂ) (X : Set ℝ) (hs : 0 < s)
    (hf : Fits s g) (hp : Poles s g X) : X.Finite := by
  exact TraceBases.finitePoles s g X hs hf hp

theorem exclude (X B : Set ℝ) (x : ℝ) (ha : Across X x) (hg : Gap B x) :
    (X \ B).Infinite := by
  exact TraceBases.exclude X B x ha hg

theorem cascade (B S : ℕ → Set ℝ) (L n : ℕ) (hl : L < n)
    (h₀ : (fresh B S L).Nonempty)
    (hg : ∀ j ≥ L, ∀ x ∈ fresh B S j, Gap (B j) x)
    (ha : ∀ j ≥ L, ∀ x ∈ fresh B S j, Across (S (j+1)) x) :
    (fresh B S n).Infinite := by
  exact TraceBases.cascade B S L n hl h₀ hg ha

theorem obstruction (s : ℝ) (g : ℕ → ℕ → ℂ) (B S : ℕ → Set ℝ) (L n : ℕ)
    (hs : 0 < s) (hl : L < n ∨ (n = L ∧ (fresh B S L).Infinite))
    (h₀ : (fresh B S L).Nonempty)
    (hg : ∀ j ≥ L, ∀ x ∈ fresh B S j, Gap (B j) x)
    (ha : ∀ j ≥ L, ∀ x ∈ fresh B S j, Across (S (j+1)) x)
    (hp : Poles s (g n) (fresh B S n)) : ¬ Fits s (g n) := by
  exact TraceBases.obstruction s g B S L n hs hl h₀ hg ha hp

theorem blocks (C : ℝ) (hc : 0 ≤ C) (J : ℕ → Finset ℕ) (w : ℕ → ℕ → ℂ)
    (hj : ∀ n, (J n).card ≤ 2^n) (hw : ∀ n, ∀ j ∈ J n, ‖w n j‖ ≤ C * (1/4:ℝ)^n) :
    Summable (fun n => ∑ j ∈ J n, ‖w n j‖) ∧ (∑' n, ∑ j ∈ J n, ‖w n j‖) ≤ 2*C := by
  exact TraceBases.blocks C hc J w hj hw

end TraceBasesChallenge
