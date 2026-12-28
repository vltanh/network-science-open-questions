module

public import HeadSwitch.Main

public section
open Finset
open scoped Classical
open HeadSwitch

namespace HeadSwitchChallenge

theorem simplex {V X : Type} [Fintype V] [Fintype X] [DecidableEq V]
    (u : V → X → ℝ) (f : X → ℝ) (β γ : ℝ) (hb : β ≤ 2) (hg : γ ≤ 0)
    (he : ∀ i j, (∑ x, u i x * u j x) = (if i = j then β else 0) + γ) :
    (∑ i, (∑ x, u i x * f x)^2) ≤ 2 * sumSquares f := by
  exact HeadSwitch.simplex u f β γ hb hg he

theorem equalitySum {V : Type} [Fintype V] (b : V → ℝ) (p k m : ℝ)
    (hm : (Fintype.card V : ℝ) = m) (hk : ∑ i, b i = k)
    (hp : m*(m-1)*p = k*(k-1)+(m-k)*(m-k-1)) (i : V) :
    m * ((∑ j, (b i*b j + (1-b i)*(1-b j))) - 1 - (m-1)*p)
      = (2*k-m)*(m*b i-k) := by
  exact HeadSwitch.equalitySum b p k m hm hk hp i

theorem freeze {V : Type} [Fintype V] (x y : V → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    t*(sumSquares x - sumSquares (fun i => x i + y i)) ≤
      sumSquares x + t^2 * sumSquares y := by
  exact HeadSwitch.freeze x y t ht

theorem colors {I : Type} [Fintype I] (p z : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hb : ∀ i, p i ≤ 3/8) (hs : ∑ i, p i = 1) :
    (∑ i, ∑ j, p i * p j * (z i - z j)^2) ≤
      (16/5 : ℝ) * ∑ i, p i * (1-p i) * z i ^ 2 := by
  exact HeadSwitch.colors p z hp hb hs

theorem increments {X I : Type} [Fintype X] [Fintype I] (p : X → ℝ)
    (b r : X → I → ℝ) (V : ℝ) (hp : ∀ x, 0 ≤ p x)
    (h : (∑ x, p x * combined (b x)^2) ≤ 8/5 * ∑ x, p x * sumSquares (b x))
    (hr : ∀ x, combined (r x) ^ 2 ≤ 3 * sumSquares (r x))
    (hb : ∑ x, p x * sumSquares (b x) ≤ V) (he : ∑ x, p x * sumSquares (r x) ≤ V/300) :
    (∑ x, p x * (combined (b x) + combined (r x))^2) ≤ 19/10 * V := by
  exact HeadSwitch.increments p b r V hp h hr hb he

theorem restrictCell {I : Type} [Fintype I] (b : I → Prop)
    (x y z : I → ℝ) (V : ℝ)
    (hx : selected b x ≤ selected b (fun i => y i + z i))
    (hz : selected b z ≤ V/24) :
    selected b x ≤ 2 * selected b y + V/12 := by
  exact HeadSwitch.restrictCell b x y z V hx hz

theorem absorb {I : Type} [Fintype I] (b : I → Prop) (x y z : I → ℝ)
    (G V : ℝ) (h : V ≤ sumSquares x) (hg : 0 ≤ G)
    (hx : selected b x ≤ selected b (fun i => y i + z i))
    (hz : selected b z ≤ V/24)
    (hy : selected b y ≤ 2*G) (hc : sumSquares x - selected b x ≤ G) :
    sumSquares x ≤ 6 * G := by
  exact HeadSwitch.absorb b x y z G V h hg hx hz hy hc

theorem assemble (h l c g e a : ℝ) (hh : 0 < h) (hc : 0 ≤ c)
    (hl : c*h ≤ l) (hs : l + g*h ≤ h^2 + e*h) (ha : a ≤ c + g - e) :
    a ≤ h ∧ c*a ≤ l := by
  exact HeadSwitch.assemble h l c g e a hh hc hl hs ha

theorem rejection (α ρ C : ℝ) (ha : 0 ≤ α)
    (hr : 0 < ρ) (hs : ρ ≤ 1/2) (hc : α ≤ C*ρ) :
    (1-α)/(1-ρ) + α^2/ρ ≤ 1 + (2+C^2)*ρ := by
  exact HeadSwitch.rejection α ρ C ha hr hs hc

theorem likelihood {I J : Type} [Fintype I] [Fintype J]
    (p x : I → ℝ) (q z : J → ℝ) (Q R : I → J → ℝ) (B : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hQ : ∀ i j, 0 ≤ Q i j)
    (hq : ∀ j, ∑ i, p i*Q i j = q j)
    (hz : ∀ j, ∑ i, p i*Q i j*(x i*R i j) = q j*z j)
    (hb : ∀ i, ∑ j, Q i j*(R i j)^2 ≤ B) :
    ∑ j, q j*(z j)^2 ≤ B * ∑ i, p i*(x i)^2 := by
  exact HeadSwitch.likelihood p x q z Q R B hp hQ hq hz hb

theorem thinning (m v : ℕ → ℝ) (q : ℝ) (hq : 1/2 ≤ q) (hu : q ≤ 1)
    (hv : v 0 = 0) (hm : ∀ i, 0 ≤ m i) (hs : ∀ i, m (i+1) = q*m i)
    (hb : ∀ i, v (i+1) ≤ q^2*v i + 2*(1-q)*m i) (i : ℕ) :
    v i ≤ 4*m i := by
  exact HeadSwitch.thinning m v q hq hu hv hm hs hb i

theorem drift {V : Type} [Fintype V] (A : V → V → ℝ) (s : ℝ)
    (hr : ∀ i, ∑ l, A i l = s) (hc : ∀ j, ∑ k, A k j = s) (i j : V) :
    flow A i j = ((Fintype.card V : ℝ)*s-s^2)*A i j - s^2 + cube A i j := by
  exact HeadSwitch.drift A s hr hc i j

theorem center {V : Type} [Fintype V] (A : V → V → ℝ) (s b : ℝ)
    (hr : ∀ i, ∑ l, A i l = s) (hc : ∀ j, ∑ k, A k j = s)
    (hm : (Fintype.card V : ℝ)*b = s) (i j : V) :
    flow A i j = ((Fintype.card V : ℝ)*s-s^2)*(A i j-b) +
      cube (fun k l => A k l - b) i j := by
  exact HeadSwitch.center A s b hr hc hm i j

theorem quartic {V : Type} [Fintype V] (M : V → V → ℝ)
    (u w : V → ℝ) (v : ℝ) (h : ∀ i j, M i j = M j i) :
    normSq (fun i j => M i j + u i*w j + w i*u j + v*u i*u j)
      = normSq M + 4*form M u w + 2*v*form M u u
        + 2*sumSquares u*sumSquares w + 2*(∑ i, u i*w i)^2
        + 4*v*sumSquares u*(∑ i, u i*w i) + v^2*(sumSquares u)^2 := by
  exact HeadSwitch.quartic M u w v h

theorem lower (x z : ℕ → ℝ) (q b : ℝ) (hq : 0 ≤ q)
    (h : ∀ i, q*x i - (1-q)*b + z i ≤ x (i+1)) (t : ℕ) :
    q^t*x 0 - (1-q^t)*b + noise q z t ≤ x t := by
  exact HeadSwitch.lower x z q b hq h t

theorem fluctuation {I : Type} [Fintype I] (p : I → ℝ) (z : I → ℕ → ℝ)
    (q v : ℝ) (hq : 0 ≤ q) (hu : q ≤ 1) (hv : 0 ≤ v)
    (ho : ∀ t, ∑ i, p i * noise q (z i) t * z i t = 0)
    (hb : ∀ t, ∑ i, p i * (z i t)^2 ≤ v) (t : ℕ) :
    (1-q) * (∑ i, p i * (noise q (z i) t)^2) ≤ v := by
  exact HeadSwitch.fluctuation p z q v hq hu hv ho hb t

end HeadSwitchChallenge
