module

public import Forecast.Smooth

public section
open Finset
open Forecast
open scoped Classical

namespace ForecastChallenge

theorem blockBound (r : ℝ) (b s t : ℕ → ℝ) (hr : 0 < r) (hr2 : 2*r^2 = 1)
    (hb : ∀ i, 0 ≤ b i) (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i)
    (hs0 : s 0 ≤ 1) (ht0 : t 0 ≤ b 0)
    (hsn : ∀ i, 2*(s (i+1))^2 ≤ (s i)^2 + s i * t i)
    (htn : ∀ i, 2*t (i+1) ≤ t i + b i) (m : ℕ) :
    s m ≤ 6 * envelope r b m := by
  exact Forecast.blockBound r b s t hr hr2 hb hs ht hs0 ht0 hsn htn m

theorem maxGap (f a b c d : ℝ) :
    f/8 * separated f a b * separated f c d ≤ max a b + max c d - paired a b c d := by
  exact Forecast.maxGap f a b c d

theorem pairCost (I : Type) [Fintype I] (w x y : I → ℝ) (f : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (hf : 0 ≤ f)
    (hs : 1/2 ≤ ∑ i, w i * separated f (x i) (y i)) :
    f ≤ 32 * (before w x y - afterPair w x y) := by
  exact Forecast.pairCost I w x y f hw hn hf hs

theorem tailBound (r : ℝ) (b s t f g : ℕ → ℝ) (hr : 0 < r) (hr2 : 2*r^2 = 1)
    (hb : ∀ i, 0 ≤ b i) (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i)
    (hs0 : s 0 ≤ 1) (ht0 : t 0 ≤ b 0)
    (hsn : ∀ i, 2*(s (i+1))^2 ≤ (s i)^2 + s i * t i)
    (htn : ∀ i, 2*t (i+1) ≤ t i + b i)
    (gu : ∀ i, g i ≤ 8*s i) (gl : ∀ i k, -2*s i ≤ g (i+k))
    (hg : ∀ i, f i ≤ 32*(g i - g (i+1)) + 4*(1/2)^i)
    (m n : ℕ) : mass f m n ≤ 1928 * envelope r b m := by
  exact Forecast.tailBound r b s t f g hr hr2 hb hs ht hs0 ht0 hsn htn gu gl hg m n

theorem allocation (r : ℝ) (b f : ℕ → ℝ) (hr : 0 < r) (hr2 : 2*r^2 = 1)
    (hb : ∀ i, 0 ≤ b i) (hd : Antitone b) (hf : ∀ i, 0 ≤ f i)
    (ht : ∀ m n, mass f m n ≤ envelope r b m) :
    ∃ a : ℕ → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ m n, mass a m n ≤ b m) ∧
      ∀ j, f j ≤ 16 * envelope r a j := by
  exact Forecast.allocation r b f hr hr2 hb hd hf ht

theorem reverseBudget (r : ℝ) (b a : ℕ → ℝ) (hr : 0 < r) (hr2 : 2*r^2 = 1)
    (ha : ∀ i, 0 ≤ a i) (ht : ∀ m n, mass a m n ≤ b m) (m n : ℕ) :
    mass (envelope r a) m n ≤ 4 * envelope r b m := by
  exact Forecast.reverseBudget r b a hr hr2 ha ht m n

theorem slopeControl (I : Type) [Fintype I] (w z u : I → ℝ) (y : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, (u i)^2 ≤ 2*(z i)^2 + 2*y^2) :
    Real.exp (-(y^2)/2) * (∑ i, w i)^2 ≤
      (5 * (∑ i, w i) + 2 * residual w z) * influence w u := by
  exact Forecast.slopeControl I w z u y hw hu

end ForecastChallenge
