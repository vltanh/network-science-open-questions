module

public import ReceiverTest.Calibration

public section
open Finset
open ReceiverTest
open scoped Classical

namespace ReceiverTestChallenge

theorem full {V : Type} [Fintype V] (a b : V → ℝ) (hb : ∑ j, b j = 0) :
    energy a b = Fintype.card V * (totalSq a + totalSq b) := by
  exact ReceiverTest.full a b hb

theorem loops {V : Type} [Fintype V] (a b : V → ℝ) :
    totalSq (fun i => a i + b i) ≤ 2 * (totalSq a + totalSq b) := by
  exact ReceiverTest.loops a b

theorem interaction (p q r s m a b c : ℝ) (hm : 0 ≤ m)
    (hp : m ≤ p) (hq : m ≤ q) (hr : m ≤ r) (hs : m ≤ s) :
    m / 4 ≤ loss p q r s a b c := by
  exact ReceiverTest.interaction p q r s m a b c hm hp hq hr hs

theorem profile (u t a : ℝ) (ha : 0 < a) :
    2*u*t - a*t^2 ≤ u^2/a := by
  exact ReceiverTest.profile u t a ha

theorem equalityGain {V : Type} [Fintype V] (d m : ℝ) (v : V → ℝ)
    (hd : 0 < d) (hm : 0 < m) (hv : ∑ j, v j = Fintype.card V*m)
    (hn : 0 < Fintype.card V) :
    (∑ j, D d (v j)) - D (Fintype.card V*d) (∑ j, v j) = ∑ j, D m (v j) := by
  exact ReceiverTest.equalityGain d m v hd hm hv hn

theorem quadratic {V : Type} [Fintype V] (z : V → ℝ) (d : ℝ)
    (hn : 0 < Fintype.card V) :
    let n : ℝ := Fintype.card V
    let t := ∑ i, z i
    (∑ i, (z i - t/n)^2 / d) = (∑ i, (z i)^2 / d) - t^2/(n*d) := by
  exact ReceiverTest.quadratic z d hn

theorem residual {V : Type} [Fintype V] (d : ℝ) (z : V → ℝ) :
    let n : ℝ := Fintype.card V
    let t := ∑ i, z i
    spread d z - ((∑ j, (z j)^2 / d) - t^2/(n*d)) =
      (∑ j, rem d (z j)) - rem (n*d) t := by
  exact ReceiverTest.residual d z

theorem envelope (b u v w M R : ℝ) (h₁ : |2*b-u| ≤ R)
    (h₂ : |u-v| ≤ M) (h₃ : w = -2*b + v) :
    |w| ≤ M + R := by
  exact ReceiverTest.envelope b u v w M R h₁ h₂ h₃

theorem jump (p q a b x L E : ℝ) (hp : 0 ≤ p) (hq : |p-q| ≤ x)
    (ha : |a-b| ≤ E) (hb : |b| ≤ L) :
    |p*a-q*b| ≤ p*E+x*L := by
  exact ReceiverTest.jump p q a b x L E hp hq ha hb

theorem marginProxy {V : Type} [Fintype V] (u v : V → ℝ) (m : ℝ) :
    let x := fun i j => u i * v j / m
    (∑ i, ∑ j, if i = j then 0 else x i j * x j i) =
      ((∑ i, u i * v i)/m)^2 - ∑ i, (u i*v i/m)^2 := by
  exact ReceiverTest.marginProxy u v m

theorem fixedMargins {V : Type} [Fintype V] (u v : V → ℝ) (x : V → V → ℝ)
    (k : ℝ) (hm : ∑ i, u i = ∑ j, v j) (hp : 0 < ∑ i, u i)
    (hr : ∀ i, ∑ j, x i j = u i) (hc : ∀ j, ∑ i, x i j = k * v j) :
    k = 1 := by
  exact ReceiverTest.fixedMargins u v x k hm hp hr hc

theorem projected (s c d a : ℝ) (hd : 0 < d) :
    s - c^2/d ≤ s - 2*a*c + a^2*d ∧
    s - 2*(c/d)*c + (c/d)^2*d = s - c^2/d := by
  exact ReceiverTest.projected s c d a hd

theorem kernel (t : ℝ) (ht : 0 < t)
    (h : t < 1 → 2*t/(2-t) < -Real.log (1-t)) :
    (t < 2 → 1/2 < crossing t) ∧ (2 < t → crossing t < 1/2) := by
  exact ReceiverTest.kernel t ht h

theorem endpoints (u v : ℝ)
    (hu : u ≤ 2*(9/20)*(799/1000 + 9/20*(6932/10000)))
    (hv : 693/1000 + 606/1000*((1/2+1/24)*(693/1000)+109/800) ≤ v) :
    u < 1 ∧ 1 < v := by
  exact ReceiverTest.endpoints u v hu hv

theorem tangent (d y : ℝ) (hd : 0 < d) (hd' : d ≤ 1/2)
    (hy : 2 ≤ y) (hl : Real.log (2/d) ≤ 3/2) :
    D d y - 1 ≤ y*(y-1) := by
  exact ReceiverTest.tangent d y hd hd' hy hl

theorem deviation (y : ℝ) :
    (y*(y-1))^2 =
      y*(y-1)*(y-2)*(y-3)+4*y*(y-1)*(y-2)+2*y*(y-1) := by
  exact ReceiverTest.deviation y

theorem mismatch (d v : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1/2)
    (hv : v ≤ 4/9+d^4+4*d^3+2*d^2) :
    v < 2 := by
  exact ReceiverTest.mismatch d v hd hd' hv

theorem transfer {V : Type} [Fintype V] (μ Y X : V → ℝ) (F : ℝ → ℝ)
    (d ε η r : ℝ) (hp : ∀ i, 0 ≤ μ i)
    (hb : (∑ i, if d < |Y i - X i| then μ i else 0) ≤ ε)
    (hF : ∀ t, |mass μ X t - F t| ≤ η)
    (hl : ∀ a b, F a - F b ≤ |a-b|) :
    |mass μ Y r - F r| ≤ |d| + ε + η := by
  exact ReceiverTest.transfer μ Y X F d ε η r hp hb hF hl

end ReceiverTestChallenge
