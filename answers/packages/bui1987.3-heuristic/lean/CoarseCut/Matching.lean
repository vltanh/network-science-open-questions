module

public import CoarseCut.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CoarseCut



/-- An insulated path has a positive conditional variance. See `lem:variance`. -/
theorem pathVariance (a b : ℝ) :
    ((a - (a+2*b)/3)^2 + 2*(b - (a+2*b)/3)^2)/3 = 2*(a-b)^2/9 := by
  ring

/-- Equal counts in the quotient constrain the difference of misplaced pure clusters. See `lem:balance`. -/
theorem weightedBalance (A B x y k m q : ℤ)
    (hd : A - B = q) (hb : A - x + y + k = B - y + x + (m-k))
    (hk : 0 ≤ k) (hm : k ≤ m) :
    q-m ≤ 2*(x-y) ∧ 2*(x-y) ≤ q+m := by
  omega

/-- A bounded incident family covers few edges beyond the exceptions. See `lem:incident`. -/
theorem incident {V E : Type} (H : Finset V) (F : Finset E)
    (touch : V → Finset E) (U : Finset E)
    (hc : F ⊆ U ∪ H.biUnion touch) (hd : ∀ i ∈ H, (touch i).card ≤ 4) :
    F.card ≤ U.card + 4*H.card := by
  have h := Finset.card_biUnion_le_card_mul H touch 4 hd
  have e := Finset.card_union_le U (H.biUnion touch)
  have g := Finset.card_le_card hc
  omega

/-- The two induced edge bounds give complementary lower estimates. See `lem:bounds`. -/
theorem bounds (r p e z : ℤ) (hp : e ≤ 4*p+z) (hr : e ≤ r+z) :
    r+p ≤ boundary r p e + 2*z ∧ 3*r-7*p ≤ boundary r p e + 2*z := by
  unfold boundary
  omega

/-- The two lower estimates force a cost proportional to the matching discrepancy. See `thm:lower`. -/
theorem lower (x y q p c z : ℤ) (hy : 0 ≤ y)
    (hd : q-z ≤ 2*(x-y)) (h : x+y+p ≤ c+z) (h' : 3*(x+y)-7*p ≤ c+z) :
    5*q ≤ 8*c+13*z := by
  omega

/-- A tree with subdivided connections realizes the limiting coefficient. See `lem:comb`. -/
theorem comb (p : ℤ) :
    4*boundary (4*p+1) p (4*p) = 5*(4*p+1) + 7 := by
  unfold boundary
  ring

/-- Near equality fixes the side, size and composition of the lifted error to additive tolerance. See `thm:stable`. -/
theorem stable (x y q p a c z : ℤ) (hz : 0 ≤ z) (hy : 0 ≤ y)
    (hd : q-z ≤ 2*(x-y)) (ha : 0 ≤ a) (ha' : a ≤ y)
    (h : x+y+p ≤ c+z) (h' : 3*(x+y)-7*p ≤ c+z) (hu : 8*c ≤ 5*q+8*z) :
    5*q - 32*z ≤ 8*(x+p-a) ∧ 8*(x+p-a) ≤ 5*q+32*z ∧
    8*(y+a) ≤ 32*z ∧ 4*p ≤ x+y+16*z ∧ x+y ≤ 4*p+16*z := by
  rcases hz.eq_or_lt with h₀ | h₀ <;> omega

end CoarseCut
