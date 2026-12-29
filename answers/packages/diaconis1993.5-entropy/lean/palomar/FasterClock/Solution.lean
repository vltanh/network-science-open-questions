module

public import FasterClock.Fixed

public section
open Finset
open FasterClock
open scoped Classical

namespace FasterClockChallenge

theorem cauchy {ι : Type} [Fintype ι] (w f g : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * f i * g i)^2 ≤ mass w f * mass w g := by
  exact FasterClock.cauchy w f g hw

theorem centering {ι : Type} [Fintype ι] (w m f : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h₁ : ∑ i, w i = 1)
    (hm : ∀ i, 0 ≤ m i) (hb : ∀ i, m i ≤ 1) (hc : ∑ i, w i * m i * f i = 0) :
    av w m * mass w f ≤ mass w f - (av w f)^2 := by
  exact FasterClock.centering w m f hw h₁ hm hb hc

theorem scalarBudget (h k : ℝ → ℝ) (hk : Continuous k)
    (hd : ∀ t, HasDerivAt h (k t) t) (a t b : ℝ) (ha : a ≤ t) (hb : t ≤ b) :
    h t ^ 2 ≤ budget h k a b := by
  exact FasterClock.scalarBudget h k hk hd a t b ha hb

theorem identity (l c a b : ℝ) :
    profile l c b + (∫ t in a..b, loss l c t) = profile l c a := by
  exact FasterClock.identity l c a b

theorem decay (l c a : ℝ) (hl : 1 ≤ l) (hc : 0 ≤ c) (ha : 1/2 ≤ a) :
    profile l c a ≤ Real.exp (-2*a) * c := by
  exact FasterClock.decay l c a hl hc ha

theorem maximal {ι κ : Type} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (l c : κ → ℝ) (h k : ι → ℝ → ℝ)
    (H : controlled w l c h k) (a b : ℝ) (ha : 1/2 ≤ a) (hb : a ≤ b) :
    (∑ i, w i * budget (h i) (k i) a b) ≤ Real.exp (-2*a) * ∑ j, c j := by
  exact FasterClock.maximal w l c h k H a b ha hb

theorem transfer {ι κ : Type} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (l c : κ → ℝ) (h k : ι → ℝ → ℝ)
    (H : controlled w l c h k) (a b : ℝ) (ha : 1/2 ≤ a) (hb : a ≤ b)
    (f g : ι → ℝ) (ht : ∀ i, ∃ t, a ≤ t ∧ t ≤ b ∧ (g i)^2 ≤ h i t ^ 2) :
    (∑ i, w i * f i * g i)^2 ≤ mass w f * (Real.exp (-2*a) * ∑ j, c j) := by
  exact FasterClock.transfer w l c h k H a b ha hb f g ht

theorem routing {ι κ : Type} [Fintype ι] [Fintype κ] (v : ι → ℝ) (u : κ → ℝ)
    (load : ι → κ → ℝ) (D : ℝ) (hu : ∀ j, 0 ≤ u j)
    (hv : ∀ i, v i ≤ ∑ j, load i j * u j) (hd : ∀ j, (∑ i, load i j) ≤ D) :
    (∑ i, v i) ≤ D * ∑ j, u j := by
  exact FasterClock.routing v u load D hu hv hd

theorem diagonal {ι : Type} [Fintype ι] (f g z : ι → ℝ) (s : ℝ)
    (hs : 0 ≤ s) (hf : ∀ i, g i ≤ f i) :
    (∑ i, Real.exp (-2*s*f i) * (z i)^2) ≤ ∑ i, Real.exp (-2*s*g i) * (z i)^2 := by
  exact FasterClock.diagonal f g z s hs hf

theorem power (n j : ℝ) (hj : 2 ≤ j) (hn : 2*j ≤ n) :
    Real.log n / n ≤ Real.log (2*j) / (2*j) := by
  exact FasterClock.power n j hj hn

theorem ratio (j : ℕ) (hj : 9 ≤ j) (x y : ℝ) (hx : 0 ≤ x)
    (he : (j+1:ℝ) * y^2 = 2 * (1 + 1/(j:ℝ))^(j-1) * x^2) :
    y ≤ (4/5)*x := by
  exact FasterClock.ratio j hj x y hx he

theorem majorant (b : ℕ → ℝ) (h : ∀ j, 0 ≤ b j)
    (hp : ∀ j < 9, b j ≤ 1) (h₉ : b 9 ≤ 1/3)
    (ht : ∀ j ≥ 9, b (j+1) ≤ (4/5) * b j) (k : ℕ) :
    (∑ j ∈ range k, b j) ≤ 4 * Real.exp 1 := by
  exact FasterClock.majorant b h hp h₉ ht k

theorem tv (d c : ℝ) (hd : 0 ≤ d) (ht : d ≤ 1)
    (hu : 1 ≤ c → d^2 ≤ Real.exp 1 * Real.exp (-c)) :
    d ≤ Real.exp (1/2) * Real.exp (-c/2) := by
  exact FasterClock.tv d c hd ht hu

theorem lower (x y m n d : ℝ) (hm : 0 < m)
    (hx : m^2 * x ≤ n/2) (hy : m^2 * y ≤ n/2)
    (hd : 1-x-y ≤ d) : 1-n/m^2 ≤ d := by
  exact FasterClock.lower x y m n d hm hx hy hd

theorem fixedStart {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    (w : ι → ℝ) (l c : κ → ℝ) (h k : ι → ℝ → ℝ)
    (H : controlled w l c h k) (f g : ι → ℝ) (s u T : ℝ)
    (hs : 0 ≤ s) (hu : u/2 ≤ T) (hc : (∑ j, c j) ≤ 1/4)
    (ht : 1 ≤ u → ∀ i, ∃ t, u/2 ≤ t ∧ t ≤ T ∧ (g i)^2 ≤ h i t ^ 2)
    (v x z : τ → ℝ) (hx : ∀ i, x i ≤ v i)
    (hf : mass w f ≤ ∑ i, Real.exp (-2*s*v i) * (z i)^2)
    (b : ℕ → ℝ) (N : ℕ) (hb : ∀ j, 0 ≤ b j)
    (hp : ∀ j < 9, b j ≤ 1) (h₉ : b 9 ≤ 1/3)
    (htail : ∀ j ≥ 9, b (j+1) ≤ (4/5)*b j)
    (hz : (∑ i, Real.exp (-2*s*x i) * (z i)^2) ≤ ∑ j ∈ range N, b j)
    (hd : |∑ i, w i * f i * g i| ≤ 1) :
    |∑ i, w i * f i * g i| ≤ Real.exp (1/2) * Real.exp (-u/2) := by
  exact FasterClock.fixedStart w l c h k H f g s u T hs hu hc ht v x z hx hf b N hb hp h₉ htail hz hd

end FasterClockChallenge
