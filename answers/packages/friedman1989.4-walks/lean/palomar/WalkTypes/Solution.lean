module

public import WalkTypes.Main

public section
open Finset Filter Topology
open scoped Classical
open WalkTypes

namespace WalkTypesChallenge

theorem balance {V : Type} [Fintype V] (a c : V → ℕ) (D : ℕ) (hD : 3 ≤ D)
    (h : ∀ v, a v ≤ D)
    (hs : ∑ v, a v = ∑ v, c v)
    (h1 : ∀ v, a v = 1 → D-1 ≤ c v)
    (h2 : ∀ v, 2 ≤ a v → D ≤ c v) :
    ∀ v, a v ≠ 0 → a v = D := by
  exact WalkTypes.balance a c D hD h hs h1 h2

theorem escape {I : Type} [Fintype I] (B : I → I → ℝ)
    (hp : ∀ x y, 0 ≤ B x y) (hs : ∀ x, ∑ y, B x y ≤ 1)
    (he : ∀ S : Finset I, S.Nonempty → ∃ x ∈ S, ∑ y ∈ S, B x y < 1) :
    ∃ b : ℕ, 0 < b ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ n x, survive B (b*n) x ≤ ρ^n := by
  exact WalkTypes.escape B hp hs he

theorem slices (k : ℕ) (u v : ℕ → ℝ) (C z : ℝ)
    (hc : 0 ≤ C) (hz : 0 < z) (hz' : z < 1)
    (h0 : ∀ m, k < m → u m = 0)
    (h : ∀ m, |u m - v m| ≤ C * z^(2 * max k m)) :
    Summable v ∧ |∑ m ∈ range (k+1), u m - ∑' m, v m| ≤ C * z^k / (1-z) := by
  exact WalkTypes.slices k u v C z hc hz hz' h0 h

theorem moment (p : ℕ → ℕ → ℝ) (q z : ℝ)
    (hp : ∀ t k, 0 ≤ p t k) (h0 : p 0 0 = 1)
    (hr : ∀ t f, avg p (t+1) f = avg p t (radial q f))
    (hq : 1 < q) (hz : 0 < z) (hz' : z < 1) (hx : 1 < q*z) :
    0 ≤ rate q z ∧ rate q z < 1 ∧ ∀ t, avg p t (fun k => z^k) ≤ rate q z ^ t := by
  exact WalkTypes.moment p q z hp h0 hr hq hz hz' hx

theorem isolate (r : ℕ) (X : ℕ → ℕ → ℝ)
    (h : ∀ a : ℕ, 0 < a → Tendsto
      (fun L => ∑ j ∈ range (r+1), X L j * (a : ℝ)^j) atTop (𝓝 0)) :
    Tendsto (fun L => X L 0) atTop (𝓝 0) := by
  exact WalkTypes.isolate r X h

theorem identify (p : ℕ → ℕ → ℝ) (b : ℕ) (z C v : ℝ)
    (P : Polynomial ℝ) (f : ℕ → ℝ)
    (hp : ∀ t k, 0 ≤ p t k) (hs : ∀ t, avg p t (fun _ => 1) = 1)
    (hz : 0 < z) (hc : 0 ≤ C)
    (hm : Tendsto (fun L => avg p (b*L) (fun k => z^k)) atTop (𝓝 0))
    (hf : ∀ k : ℕ, |f k - P.eval (k : ℝ)| ≤ C * z^k)
    (ht : Tendsto (fun L => avg p (b*L) f - v) atTop (𝓝 0)) :
    P = Polynomial.C v := by
  exact WalkTypes.identify p b z C v P f hp hs hz hc hm hf ht

theorem evaluate (r b : ℕ) (q z C : ℝ) (p U : ℕ → ℕ → ℝ)
    (u : ℕ → ℕ → ℕ → ℝ) (A : ℕ → Polynomial ℝ) (P : Polynomial ℝ)
    (hb : 0 < b) (hq : 1 < q) (hz : 0 < z) (hz' : z < 1)
    (hx : 1 < q*z) (hc : 0 ≤ C)
    (hp : ∀ t k, 0 ≤ p t k) (hs : ∀ t, avg p t (fun _ => 1) = 1)
    (hr : ∀ t f, avg p (t+1) f = avg p t (radial q f))
    (h0 : ∀ k m, k < m → u r k m = 0)
    (hSlices : ∀ k m : ℕ, |u r k m - (A m).eval (k : ℝ)| ≤ C * z^(2 * max k m))
    (hSum : ∀ k : ℕ, P.eval (k : ℝ) = ∑' m, (A m).eval (k : ℝ))
    (hGiant : ∀ a, 0 < a → Tendsto (centered r U a) atTop (𝓝 0))
    (hSeries : ∀ a, 0 < a → Tendsto
      (fun L => centered r U a L - expansion r b p u a L) atTop (𝓝 0)) :
    P = Polynomial.C (unitCoeff r) ∧ ∀ k : ℕ, Summable (fun m => (A m).eval (k : ℝ)) := by
  exact WalkTypes.evaluate r b q z C p U u A P hb hq hz hz' hx hc hp hs hr h0 hSlices hSum hGiant hSeries

end WalkTypesChallenge
