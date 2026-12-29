module

public import LocalStop.Bias

public section
open Finset
open LocalStop
open scoped Classical

namespace LocalStopChallenge

theorem contract (V : Type) [Fintype V] (P : V → V → ℝ) (π u : V → ℝ)
    (hc : ∀ x, ∑ y, |P x y - π y| ≤ 1/2) (hu : ∑ x, u x = 0) :
    ∑ y, |∑ x, u x * P x y| ≤ (∑ x, |u x|)/2 := by
  exact LocalStop.contract V P π u hc hu

theorem accept (p q δ : ℝ) (hp : 0 < p) (hq : 0 < q) (hd : 0 < δ) (h1 : δ ≤ 1)
    (hl : (1-δ/8)*p ≤ q) (hu : q ≤ (1+δ/8)*p) :
    1/4 ≤ rare p q δ ∧ rare p q δ ≤ 3/4 ∧
    q*((1-δ)+δ*rare p q δ) = (1-δ/2)*p := by
  exact LocalStop.accept p q δ hp hq hd h1 hl hu

theorem renewal (V : Type) [Fintype V] (R : V → V → ℝ) (F : ℕ → V → ℝ) (p a : ℝ)
    (hr : ∀ x, ∑ y, R x y = 1-a) (hz : ∀ x, F 0 x = 0)
    (hs : ∀ n x, F (n+1) x = a*p + ∑ y, R x y * F n y) (n : ℕ) (x : V) :
    F n x = (1-(1-a)^n)*p := by
  exact LocalStop.renewal V R F p a hr hz hs n x

theorem channel (V : Type) [Fintype V] (M : V → V → ℝ) (f G : V → ℝ)
    (hm : ∀ x y, 0 ≤ M x y) (hs : ∀ x, ∑ y, M x y = 1)
    (hd : ∀ x, 7/8 ≤ M x x) (hf : ∀ x, 1/4 ≤ f x ∧ f x ≤ 3/4)
    (hg : ∀ x, G x = 6/7 * centered (f x) - 1/7 * ∑ y, rest M x y * G y)
    (x : V) :
    (∀ y, 0 ≤ rest M x y) ∧ (∑ y, rest M x y = 1) ∧
    |centered (f x)| ≤ 1/2 ∧ ∑ y, M x y * (1/2 + G y) = f x := by
  exact LocalStop.channel V M f G hm hs hd hf hg x

theorem twoModes (N a c r : ℝ) (hn : 0 < N) (ha : |a| ≤ 1/4)
    (hr : |r| ≤ 1/(4*N)) (hc : c = (1+a)/N + r) : 1/(2*N) ≤ c := by
  exact LocalStop.twoModes N a c r hn ha hr hc

theorem path (d : ℝ) (hd : 8 ≤ d) (n : ℕ) :
    (1-4/d)^n ≤ pathBias d n ∧
    (1-4/d)*pathBias d n ≤ pathBias d (n+1) := by
  exact LocalStop.path d hd n

theorem budget (V : Type) [Fintype V] (w : V → ℝ) (k : V → ℕ)
    (d ε t : ℝ) (L : ℕ) (hd : 8 ≤ d) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i * pathBias d (k i) ≤ ε)
    (ht : 1 - t - ε ≤ ∑ i, if k i ≤ L then w i else 0)
    (he : 4*ε ≤ (1-4/d)^L) : 1/2 ≤ t := by
  exact LocalStop.budget V w k d ε t L hd hw hs ht he

end LocalStopChallenge
