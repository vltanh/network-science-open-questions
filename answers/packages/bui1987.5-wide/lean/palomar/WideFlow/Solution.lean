module

public import WideFlow.Recovery

public section
open Finset
open WideFlow
open scoped Classical

namespace WideFlowChallenge

theorem deficit (d s e t : ℤ) (he : 10*e ≤ 11*s) (hd : 4 ≤ d)
    (hs : 0 ≤ s) (ht : 2*t ≤ ((d+1)/2 - 1)*s) :
    2*(d*s-2*e-2*t) ≥ s := by
  exact WideFlow.deficit d s e t he hd hs ht

theorem cubic (s e t : ℤ) (he : 10*e ≤ 11*s)
    (hs : 0 ≤ s) (ht : 3*t ≤ s) :
    10*(3*s-2*e-2*t) ≥ s := by
  exact WideFlow.cubic s e t he hs ht

theorem transfer (allPlant goodPlant badPlant total bad : ℝ)
    (hp : 0 < allPlant) (hg : 0 < goodPlant) (hb : 0 ≤ bad)
    (ht : goodPlant ≤ total) (hi : bad ≤ badPlant) :
    bad / total ≤ (badPlant / allPlant) / (goodPlant / allPlant) := by
  exact WideFlow.transfer allPlant goodPlant badPlant total bad hp hg hb ht hi

theorem crossed (s u t : ℤ) (ht : s ≤ 4*t) :
    s ≤ 8*(max t (2*u) - u) := by
  exact WideFlow.crossed s u t ht

theorem motion (c m : ℕ → ℤ) (k : ℕ)
    (h : ∀ i, 4*c (i+1) + m i ≤ 4*c i) :
    4*c k + ∑ i ∈ range k, m i ≤ 4*c 0 := by
  exact WideFlow.motion c m k h

theorem edgeChange {V : Type} [DecidableEq V] (A Y : V → Bool)
    (C : Finset V) (e : V × V) (h : closedError A Y C e) :
    edge Y e - edge (switch Y C) e = boundary C e * (1 - 2*edge A e) := by
  exact WideFlow.edgeChange A Y C e h

theorem gain {V : Type} [DecidableEq V] (E : Finset (V × V))
    (A Y : V → Bool) (C : Finset V) (h : ∀ e ∈ E, closedError A Y C e) :
    cut E Y - cut E (switch Y C) =
      ∑ e ∈ E, boundary C e * (1 - 2*edge A e) := by
  exact WideFlow.gain E A Y C h

theorem marks {V : Type} [DecidableEq V] (E : Finset (V × V))
    (A Y : V → Bool) (C : Finset V) (e t : ℤ) (hy : stable E Y)
    (h : ∀ z ∈ E, closedError A Y C z)
    (hb : 3*(C.card : ℤ) - 2*e - 2*t ≤
      ∑ z ∈ E, boundary C z * (1 - 2*edge A z))
    (he : 10*e ≤ 11*(C.card : ℤ)) :
    (C.card : ℤ) ≤ 4*t := by
  exact WideFlow.marks E A Y C e t hy h hb he

theorem hiddenTree (s d b other : ℤ)
    (h : other ≤ b - (d*s-2*(s-1)) + (d-2)*s) : other < b := by
  exact WideFlow.hiddenTree s d b other h

theorem isolation {V : Type} [DecidableEq V] (R : V → V → Prop)
    (F T X U : Finset V)
    (hhost : masks R F T)
    (htouch : ∀ x ∈ X, ∀ y ∈ F, R x y → y ∈ T)
    (hcolor : ∀ x ∈ X ∪ T, ∀ y ∈ U, R x y → y ∈ X) :
    masks R (F ∪ U) (X ∪ T) := by
  exact WideFlow.isolation R F T X U hhost htouch hcolor

theorem rounding (b d h k c out : ℤ) (hd : 0 ≤ d)
    (hc : c ≤ b+d*h) (hk : -h ≤ k ∧ k ≤ h)
    (ho : out ≤ c + d*|k|) : out ≤ b + 2*d*h := by
  exact WideFlow.rounding b d h k c out hd hc hk ho

end WideFlowChallenge
