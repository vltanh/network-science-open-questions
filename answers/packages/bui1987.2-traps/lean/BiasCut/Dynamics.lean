module

public import BiasCut.Counts

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace BiasCut



/-- The exponent of the concentration bound dominates uniformly in the prefix size. See `lem:scale`. -/
theorem scale (a e r : ℝ) (hr : 0 < r) :
    4*a*e ≤ (a+e*r)^2/r := by
  rw [le_div_iff₀ hr]
  nlinarith [sq_nonneg (a-e*r)]

/-- The bias lower bound covers centered errors in both gain shifts. See `lem:margin`. -/
theorem margin (d a t s u v : ℝ)
    (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hs : -a/2+t ≤ s) (hu : d*(s-(a+t)/16) ≤ u)
    (hv : d*(s-(a+t)/16) ≤ v) :
    -9*d*a/4 ≤ 2*(u+v) := by
  nlinarith [mul_le_mul_of_nonneg_left hs hd, mul_nonneg hd ht]

/-- A chosen incorrect move requires a high initial gain. See `lem:dominate`. -/
theorem dominate (d a x y u v : ℝ) (h : 8 ≤ d*a)
    (hm : -9*d*a/4 ≤ 2*(u+v)) (hg : x+2*u-2 ≤ y-2*v) :
    x-3*d*a ≤ y := by
  linarith

/-- An available true candidate and a bound on false selections force a positive excess. See `thm:surplus`. -/
theorem surplus {I : Type} (T G B E : Finset I) (p k z : ℕ)
    (hk : T.card = k) (hg : k+10*z < 2*G.card)
    (hb : 2*B.card+10*z < k) (he : E.card ≤ z)
    (hp : (G ∩ T).card ≤ p)
    (h : (G \ T).card > z → k ≤ p + (B ∪ E).card) :
    k + 2*z < 2*p := by
  subst k
  have hsum := Finset.card_sdiff_add_card_inter G T
  have hunion := Finset.card_union_le B E
  by_cases hd : (G \ T).card > z
  · specialize h hd
    omega
  · omega

/-- Excess corrections on both sides add to net bias. See `lem:amplify`. -/
theorem amplify (p q k z : ℤ) (hp : k+2*z < 2*p)
    (hq : k+2*z < 2*q) : 2*z < net p q k := by
  unfold net
  omega

/-- Positive gain toward balance lowers energy. See `lem:inward`. -/
theorem inward (a c g : ℤ) (ha : 0 < a) (hg : 0 < g) :
    energy (c-g) (a-1) < energy c a := by
  unfold energy
  nlinarith

/-- Positive gain from balance lowers energy. See `lem:outward`. -/
theorem outward (c g : ℤ) (hg : 0 < g) :
    energy (c-g) 1 < energy c 0 := by
  unfold energy
  nlinarith

/-- Sufficient imbalance makes every inward move favorable. See `lem:trim`. -/
theorem rebalance (a c d g : ℤ) (hd : 1 ≤ d) (ha : 2*d ≤ a)
    (hg : -d ≤ g) : energy (c-g) (a-1) < energy c a := by
  unfold energy
  nlinarith

end BiasCut
