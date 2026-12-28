module

public import Isolation.Switching

public section
open Finset
open Isolation
open scoped Classical

namespace IsolationChallenge

theorem balance {V : Type} [Fintype V] (d : V → ℝ)
    (h : ∀ i, d i = 1 ∨ 2 ≤ d i) :
    slots d + excess d = leaves d := by
  exact Isolation.balance d h

theorem transport {U V : Type} [Fintype U] [Fintype V]
    (p : U → ℝ) (q : V → ℝ) (f : U → V → ℝ) (a b : ℝ)
    (hf : ∀ i, a * p i ≤ ∑ j, f i j)
    (hr : ∀ j, (∑ i, f i j) ≤ b * q j) :
    a * (∑ i, p i) ≤ b * ∑ j, q j := by
  exact Isolation.transport p q f a b hf hr

theorem splitGain (a h w L e : ℝ) (hw : 1 ≤ w) (ha : 0 ≤ a)
    (he : 0 < e) (hh : 2*e*(a+1) + 1 ≤ 2*h)
    (hl : 2*L*(1+e) ≤ e*w/2) :
    (1+e/2)*(a+1)*(2*(w-1)) ≤ (w-2*L)*(2*(h+a)+1) := by
  exact Isolation.splitGain a h w L e hw ha he hh hl

theorem sample (w n k p x : ℝ) (t : ℕ) (hw : 0 < w) (hn : 0 < n)
    (hk : 0 ≤ k) (hp : p ≤ (w/n)^t * x) :
    n^t * (k/w)^t * p ≤ k^t * x := by
  exact Isolation.sample w n k p x t hw hn hk hp

theorem truncate (k δ total tail μ : ℝ) (h : 8 ≤ δ*k)
    (ht : total = 2*k-2) (hs : tail ≤ δ*k/2) (hm : μ ≤ (2-δ)*k) :
    μ + δ*k/4 ≤ total - tail := by
  exact Isolation.truncate k δ total tail μ h ht hs hm

theorem deletion (w k r : ℝ) (hk : 2 ≤ k) (hw : k+1 ≤ w) (hr : 2 ≤ r) :
    (r-2)*w / (r*k*(k-1)*(w-k)) ≤ w := by
  exact Isolation.deletion w k r hk hw hr

theorem removeTrees (F A B ε : ℝ) (ha : A ≤ F+B)
    (hb : B ≤ 2*(ε*F)) (hf : 0 ≤ F) (he : ε ≤ 1/2) :
    A ≤ 2*F := by
  exact Isolation.removeTrees F A B ε ha hb hf he

theorem width (C T U : ℝ) (hc : 0 < C) (ht : 0 ≤ T) (hu : 0 ≤ U)
    (h : 2*(T+U) < C) :
    (T+U)/(C+T+U) < 1/3 := by
  exact Isolation.width C T U hc ht hu h

theorem separated (n k x : ℝ) (hn : 0 < n) (hk : 16384*k ≤ n)
    (hx : n/100 ≤ x) :
    n/256 ≤ x - 68*k := by
  exact Isolation.separated n k x hn hk hx

theorem obstruction (C D : ℝ) (hc : 0 < C) (hd : C ≤ D) :
    1/2 ≤ D/(C+D) := by
  exact Isolation.obstruction C D hc hd

end IsolationChallenge
