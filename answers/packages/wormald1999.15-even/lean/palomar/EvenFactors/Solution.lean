module

public import EvenFactors.Transfer

public section
open Finset
open EvenFactors
open scoped Classical

namespace EvenFactorsChallenge

theorem completion (u : ℝ) (B : ℕ → ℝ) (t s : ℕ)
    (h : ∀ i, B (i+1) = insertion u (t+i) * B i) :
    B s = B 0 * ∏ i ∈ range s, insertion u (t+i) := by
  exact EvenFactors.completion u B t s h

theorem tilt (q z : ℝ) (hq : q = 1 ∨ 2 ≤ q) (hz : 0 < z) :
    0 < variance q z ∧
    variance q z < mean q z * (2-mean q z) / 2 ∧
    variance q z ≤ (2-mean q z) * (q-2+mean q z) / q := by
  exact EvenFactors.tilt q z hq hz

theorem strictGap (q z : ℝ) (hq : q = 1 ∨ 2 ≤ q) (hz : 0 < z) :
    curvature q (mean q z) < 1 / variance q z := by
  exact EvenFactors.strictGap q z hq hz

theorem gaussian (d : ℝ) (hd : 3 ≤ d) :
    mean (d-2) 1 = 4/d ∧
    variance (d-2) 1 = 4*(d-2)^2/(d^2*(d-1)) ∧
    variance (d-2) 1 * curvature (d-2) (4/d) = d/(2*(d-1)) ∧
    (1/2 : ℝ) / (1 - d/(2*(d-1))) = (d-1)/(d-2) := by
  exact EvenFactors.gaussian d hd

theorem pathData (d : ℝ) (hd : 3 ≤ d) :
    let a := 2*(d-2)/(d*(d-1))
    let b := 2/(d*(d-1))
    let c := (d-2)*(d-3)/(d*(d-1))
    let H := (d-2)/d
    a+c = H ∧ b/(a+b) = 1/(d-1) ∧ c+a*b/(a+2*b) = H^2 := by
  exact EvenFactors.pathData d hd

theorem parityPower (u v : ℝ) :
    u-1 + 2 * ((u+v)/2-u) = v-1 := by
  exact EvenFactors.parityPower u v

theorem traceRecurrence (d : ℝ) (T : ℕ → ℝ)
    (h0 : T 0 = 2) (h1 : T 1 = d-2)
    (h : ∀ i, T (i+2) = (d-2)*T (i+1) + (d-1)*T i) (j : ℕ) :
    T j = (d-1)^j + (-1)^j := by
  exact EvenFactors.traceRecurrence d T h0 h1 h j

theorem logMoment (U V u v : ℝ) :
    (U+V)/2 + (u^2-1)*U/2 + (v^2-1)*V/2 - 2*(v-1)*V =
      (u^2*U + (v-2)^2*V)/2 := by
  exact EvenFactors.logMoment U V u v

theorem projection {Ω Γ : ℕ → Type} (P Q : ∀ n, Set (Ω n) → ℝ)
    (S : ∀ n, Set (Ω n)) (f : ∀ n, Ω n → Γ n) (a b : ℝ)
    (hp : Filter.Tendsto (fun n => P n (S n)) Filter.atTop (nhds a))
    (hq : Filter.Tendsto (fun n => Q n (S n)) Filter.atTop (nhds b))
    (ha : 0 < a) (hb : 0 < b) (h : contiguous P Q) :
    contiguous (restricted P S f) (restricted Q S f) := by
  exact EvenFactors.projection P Q S f a b hp hq ha hb h

end EvenFactorsChallenge
