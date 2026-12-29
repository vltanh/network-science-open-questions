module

public import StarGap.Gap

public section
open Finset
open StarGap
open scoped Classical

namespace StarGapChallenge

theorem atoms (a b d : ℕ) (r s h : ℝ) (ha : a+b ≤ d)
    (hh : 0 < h) (hr : h ≤ r) (hr' : h ≤ 1-r) (hs : 0 ≤ s) (hs' : s ≤ h^d / 2) :
    h^d / 2 ≤ weight a b r s := by
  exact StarGap.atoms a b d r s h ha hh hr hr' hs hs'

theorem cylinder (a b n : ℕ) (r s : ℝ) :
    cyl a b n r s = r^a * (1-r)^b - if n = 0 then s * (-1)^a else 0 := by
  exact StarGap.cylinder a b n r s

theorem ports (a b c : ℕ) (r s : ℝ) (ha : 0 < a) (hb : 0 < b) :
    joinMass a b c r s = (1-(1-r)^a) * (1-(1-r)^b) - if c = 0 then s else 0 := by
  exact StarGap.ports a b c r s ha hb

theorem localBound (a b c : ℕ) (r t s : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 ≤ r) (ht : r ≤ t) (ht' : t ≤ 1) :
    joinMass a b c t s - joinMass a b c r 0 ≤
      ((a:ℝ)+b) * (t-r) - if c = 0 then s else 0 := by
  exact StarGap.localBound a b c r t s ha hb hr ht ht'

theorem comparison {I : Type} (A : Finset I) (w : I → ℝ) (a b c : I → ℕ)
    (r t s L D : ℝ) (hr : 0 ≤ r) (ht : r ≤ t) (ht' : t ≤ 1)
    (hs : 0 ≤ s) (hd : 0 ≤ D)
    (hw : ∀ i ∈ A, 0 ≤ w i) (hw' : ∑ i ∈ A, w i ≤ 1)
    (ha : ∀ i ∈ A, 0 < a i) (hb : ∀ i ∈ A, 0 < b i)
    (hD : ∀ i ∈ A, (a i : ℝ)+b i ≤ D)
    (hf : A.Nonempty → ∃ i ∈ A, c i = 0 ∧ L ≤ w i)
    (hl : D * (t-r) ≤ L * s) :
    ∑ i ∈ A, w i * joinMass (a i) (b i) (c i) t s ≤
      ∑ i ∈ A, w i * joinMass (a i) (b i) (c i) r 0 := by
  exact StarGap.comparison A w a b c r t s L D hr ht ht' hs hd hw hw' ha hb hD hf hl

theorem cylinders {J : Type} (S : Finset J) (m n : J → ℕ) (r s : ℝ)
    (hs : 0 ≤ s) (hk : ∀ j ∈ S, m j ≤ 4)
    (hd : ∀ j ∈ S, 4 ≤ m j + n j)
    (hp : ∀ j ∈ S, 0 ≤ cyl (m j) 0 (n j) r s) :
    (∏ j ∈ S, cyl (m j) 0 (n j) r s) ≤ r^(∑ j ∈ S, m j) ∧
    ((∀ j ∈ S, m j < 4) → (∏ j ∈ S, cyl (m j) 0 (n j) r s) = r^(∑ j ∈ S, m j)) := by
  exact StarGap.cylinders S m n r s hs hk hd hp

theorem overlap (r z : ℝ) (i j k e : ℕ) (hr : 0 < r) (hr' : r ≤ 1)
    (hz : z ≤ r ^ k) (he : i+j ≤ k+2*e) :
    z / (r^i * r^j) ≤ (1/(r^2))^e := by
  exact StarGap.overlap r z i j k e hr hr' hz he

theorem mixture {I Ω : Type} [Fintype I] [Fintype Ω]
    (w : Ω → ℝ) (μ : I → ℝ) (Y : I → Ω → ℝ) (K : I → I → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hn : ∑ i, μ i = 1)
    (hy : ∀ i, ∑ x, w x * Y i x = 1)
    (hk : ∀ i j, ∑ x, w x * (Y i x * Y j x) ≤ K i j) :
    (∑ x, w x * mix μ Y x) = 1 ∧
    (∑ x, w x * (mix μ Y x)^2) ≤ ∑ i, ∑ j, μ i * μ j * K i j := by
  exact StarGap.mixture w μ Y K hμ hn hy hk

theorem threshold {I Ω : Type} [Fintype I] [Fintype Ω]
    (w : Ω → ℝ) (μ : I → ℝ) (Y : I → Ω → ℝ) (K : I → I → ℝ)
    (A : Finset Ω) (C : ℝ) (P : ℕ → ℝ) (n : ℕ)
    (hw : ∀ x, 0 ≤ w x) (hμ : ∀ i, 0 ≤ μ i) (hn : ∑ i, μ i = 1)
    (hy : ∀ i, ∑ x, w x * Y i x = 1)
    (hk : ∀ i j, ∑ x, w x * (Y i x * Y j x) ≤ K i j)
    (ha : ∀ x ∉ A, ∀ i, Y i x = 0) (hc : 0 < C)
    (hc' : ∑ i, ∑ j, μ i * μ j * K i j ≤ C)
    (hp : ∑ x ∈ A, w x = P n) (hs : ∀ l < n, P (l+1) ≤ P l) :
    1 ≤ C * P 0 := by
  exact StarGap.threshold w μ Y K A C P n hw hμ hn hy hk ha hc hc' hp hs

end StarGapChallenge
