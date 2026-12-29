module

public import Excess.Witness

public section
open Finset Filter Set Topology
open Excess
open scoped Classical

namespace ExcessChallenge

theorem driftSign (m : ℕ → ℝ) (hm : Profile m) :
    (∀ r, r < 3 → 0 < diff m r) ∧ (∀ r, 3 ≤ r → diff m r < 0) := by
  exact Excess.driftSign m hm

theorem upper (m : ℕ → ℝ) (hm : Profile m) (r : ℕ) :
    0 ≤ m r ∧ m r ≤ m 3 := by
  exact Excess.upper m hm r

theorem bounds (m : ℕ → ℝ) (T : ℕ → ℝ → ℝ) (I : ℝ → ℝ)
    (hm : Profile m) (hp : Mixture m T I) (x : ℝ) :
    1 - mass T x 0 + 5/77 * mass T x 2 ≤ I x ∧ I x < 1 + 1130/17017 := by
  exact Excess.bounds m T I hm hp x

theorem overshoot (m : ℕ → ℝ) (T : ℕ → ℝ → ℝ) (I : ℝ → ℝ)
    (hm : Profile m) (hp : Mixture m T I)
    (hg : Tendsto (fun x => mass T x 2 / mass T x 0) atTop atTop)
    (hi : Tendsto I atTop (𝓝 1)) :
    (∀ᶠ x in atTop, 1 < I x) ∧ ¬ Monotone I := by
  exact Excess.overshoot m T I hm hp hg hi

theorem mixed (t u q v : ℝ) (ht : 0 < t) (hq : 0 < q)
    (he : v = q^2 - (t+u^2/4)) (hv : 0 < v) (hu : 2*q*v < 1) :
    0 < 1/2 - u*v/2 := by
  exact Excess.mixed t u q v ht hq he hv hu

theorem slopeOrder (T f : ℕ → ℝ → ℝ) (hd : Density T f)
    (x y z : ℝ) (ha : x < y) (hb : y < z) (i : ℕ) :
    (i < 2 → rate T i y z < rate T i x y) ∧
    (i = 2 → rate T i y z = rate T i x y) ∧
    (2 < i → rate T i x y < rate T i y z) := by
  exact Excess.slopeOrder T f hd x y z ha hb i

theorem transfer (m : ℕ → ℝ) (T f : ℕ → ℝ → ℝ) (I : ℝ → ℝ)
    (hm : Profile m) (hp : Mixture m T I) (hd : Density T f) :
    StrictPeakCondition I := by
  exact Excess.transfer m T f I hm hp hd

theorem singlePeak (I : ℝ → ℝ) (hc : Continuous I)
    (hl : Tendsto I atBot (𝓝 0)) (hr : Tendsto I atTop (𝓝 1))
    (hs : StrictPeakCondition I) (ho : ∃ x, 1 < I x) : Shape I := by
  exact Excess.singlePeak I hc hl hr hs ho

theorem critical (m : ℕ → ℝ) (T f : ℕ → ℝ → ℝ) (I : ℝ → ℝ)
    (hm : Profile m) (hp : Mixture m T I) (hd : Density T f)
    (hg : Tendsto (fun x => mass T x 2 / mass T x 0) atTop atTop)
    (hc : Continuous I) (hl : Tendsto I atBot (𝓝 0)) (hr : Tendsto I atTop (𝓝 1)) :
    Shape I ∧ ¬ Monotone I := by
  exact Excess.critical m T f I hm hp hd hg hc hl hr

theorem certificate (m : ℕ → ℝ) (T : ℕ → ℝ → ℝ) (I : ℝ → ℝ)
    (hm : Profile m) (hp : Mixture m T I) (x a b c d e : ℝ)
    (hx : 15 ≤ x) (h₀ : mass T x 0 = a) (h₃ : mass T x 3 = 85085/82944 * e)
    (hb : 2*a ≤ 3*b) (hc : 2*x*b ≤ 7*c) (hd : 2*x*c ≤ 11*d)
    (he : 2*x*d ≤ 15*e) :
    1 + 4097/66528 * mass T x 0 ≤ I x ∧ 1 < I x := by
  exact Excess.certificate m T I hm hp x a b c d e hx h₀ h₃ hb hc hd he

end ExcessChallenge
