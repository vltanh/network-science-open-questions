module

public import RootTest.Gap

public section
open Finset
open RootTest
open scoped Classical

namespace RootTestChallenge

theorem gluing (I J : Type) [Fintype I] [Fintype J] (w : I → J → ℝ) (q : ℝ) :
    (∑ i, ((∑ j, w i j) - q)^2) =
    (∑ i, ∑ j, ∑ k, w i j * w i k) - 2*q*(∑ i, ∑ j, w i j) + Fintype.card I * q^2 := by
  exact RootTest.gluing I J w q

theorem transferZero (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →ₗ[ℝ] H) (Ds : List (H →ₗ[ℝ] H)) (hT : SymmetricMap T)
    (hD : ∀ D ∈ Ds, PositiveMap D) (x : H) :
    transfer T Ds x = 0 ↔ T x = 0 := by
  exact RootTest.transferZero H T Ds hT hD x

theorem monotoneScores (r s : ℕ) (hr : 0 < r) (hs : 0 < s)
    (x y u v : ℝ) (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (he : x^r*u^s = y^r*v^s) :
    (x-y)*(u-v) ≤ 0 ∧ ((x-y)*(u-v) = 0 → x=y) ∧
      (s ≤ r → (x*u-y*v)*(Real.log x - Real.log y) ≤ 0) := by
  exact RootTest.monotoneScores r s hr hs x y u v hx hy hu hv he

theorem positiveRows (V : Type) [Fintype V] (P : V → V → ℝ) (x y : V → ℝ)
    (r s : ℕ) (hr : 0 < r) (hs : 0 < s)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hu : ∀ i, 0 < act P x i) (hv : ∀ i, 0 < act P y i)
    (he : equalScores P x y r s)
    (hp : 0 ≤ ∑ i, (x i - y i) * (act P x i - act P y i)) : x = y := by
  exact RootTest.positiveRows V P x y r s hr hs hx hy hu hv he hp

theorem scalingRows (V : Type) [Fintype V] (P : V → V → ℝ) (x y : V → ℝ)
    (r s : ℕ) (hr : s ≤ r) (hs : 0 < s)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hu : ∀ i, 0 < act P x i) (hv : ∀ i, 0 < act P y i)
    (he : equalScores P x y r s)
    (hp : ∀ i j, 0 ≤ P i j) (hsym : ∀ i j, P i j = P j i) (hc : evenReach P) :
    x = y := by
  exact RootTest.scalingRows V P x y r s hr hs hx hy hu hv he hp hsym hc

theorem cancellation (a r s : ℕ) (ha : 2 ≤ a) (hr : 0 < r) (hs : 2*r ≤ s) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 3/5 ∧ same a r s x = opposite a r s x := by
  exact RootTest.cancellation a r s ha hr hs

theorem normalize (a r s e : ℕ) (ha : 2 ≤ a) (hr : 0 < r) (he : 2*r ≤ e)
    (x C : ℝ) (hx : 0 < x) (hu : x ≤ 3/5) (hC : 1 ≤ C) :
    ∃ b : ℝ, 0 < b ∧ b*(1+x) ≤ 1 ∧ b^e*C*opposite a r s x = (1/2 : ℝ)^e := by
  exact RootTest.normalize a r s e ha hr he x C hx hu hC

theorem gap (e : ℕ) (he : 2 ≤ e) (A q δ v : ℝ) (hA : 0 < A)
    (hd : δ^2 ≤ A*q) (hv : 0 < v)
    (hb : (1/2 : ℝ)^(e-2)*v ≤ (e : ℝ)^3*δ*v) :
    isolation e A ≤ q^4 := by
  exact RootTest.gap e he A q δ v hA hd hv hb

theorem sampleObstruction (I : Type) [Fintype I] (w Q M : I → ℝ)
    (k K η : ℝ) (hk : 1 ≤ k) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hq : η - 6/k^2 ≤ ∑ i, w i * Q i) (hm : ∑ i, w i * M i ≤ K/k^2) :
    ∃ i, η ≤ Q i - k*M i + (K+6)/k := by
  exact RootTest.sampleObstruction I w Q M k K η hk hw ht hq hm

end RootTestChallenge
