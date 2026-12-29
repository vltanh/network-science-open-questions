module

public import RatioOrbit.Delay

public section
open Finset
open RatioOrbit
open scoped Classical

namespace RatioOrbitChallenge

theorem scalar (u r : ℝ) (hu : 0 < u) (hr : 0 ≤ r*u) :
    ∀ z : ℝ, 0 ≤ z → 0 ≤ r*z := by
  exact RatioOrbit.scalar u r hu hr

theorem recurrence (a b c d : ℝ) (n : ℕ) :
    orbit a b c d (n+2) =
      ((a+d)*(orbit a b c d (n+1)).1 + (b*c-a*d)*(orbit a b c d n).1,
       (a+d)*(orbit a b c d (n+1)).2 + (b*c-a*d)*(orbit a b c d n).2) := by
  exact RatioOrbit.recurrence a b c d n

theorem escape (a b c d : ℝ) (ha : 0 ≤ a) (hb : b < 0) (hc : 0 < c)
    (hd : a < d) : ¬ weakAll a b c d := by
  exact RatioOrbit.escape a b c d ha hb hc hd

theorem weakTest (a b c d : ℝ) (h : b < 0 → 0 < c → a < d) :
    weakAll a b c d ↔ 0 ≤ a ∧
      (c = 0 ∨ (0 < c ∧ 0 ≤ b ∧ 0 ≤ a+d)) := by
  exact RatioOrbit.weakTest a b c d h

theorem strictTest (a b c d : ℝ) (h : b < 0 → 0 < c → a < d) :
    strictAll a b c d ↔ 0 < a ∧ 0 < c ∧ 0 ≤ b ∧ 0 < a+d := by
  exact RatioOrbit.strictTest a b c d h

theorem difference (P : Fin 3 → Fin 3 → ℝ) (f : Fin 3 → ℝ)
    (hp : ∀ i, ∑ j, P i j = 1) :
    gaps (applyTo P f) = act (P 0 0 - P 1 0) (P 1 2 - P 0 2)
      (P 1 0 - P 2 0) (P 2 2 - P 1 2) (gaps f) := by
  exact RatioOrbit.difference P f hp

theorem reversibleOrder (P : Fin 3 → Fin 3 → ℝ) (π : Fin 3 → ℝ)
    (hp : ∀ i, ∑ j, P i j = 1) (hπ : ∀ i, 0 < π i)
    (hb : ∀ i j, π i * P i j = π j * P j i)
    (h₁ : P 1 2 - P 0 2 < 0) (h₂ : 0 < P 1 0 - P 2 0) :
    P 0 0 - P 1 0 < P 2 2 - P 1 2 := by
  exact RatioOrbit.reversibleOrder P π hp hπ hb h₁ h₂

theorem lazy (a b c d : ℝ) (h : b < 0 → 0 < c → a < d)
    (hd : 0 ≤ d) (hs : strictAll a b c d) :
    ∀ z : ℝ × ℝ, ordered z → ordered (act a b c d z) := by
  exact RatioOrbit.lazy a b c d h hd hs

theorem threeChain : symmetricChain K := by
  exact RatioOrbit.threeChain

theorem threeEndpoint :
    law (![1,0,0] : Fin 3 → ℝ) ∧
    ∀ n, interior (gaps (evolve K ![1,0,0] (n+1))) := by
  exact RatioOrbit.threeEndpoint

theorem threeFailure :
    let p : Fin 3 → ℝ := ![1/2,1/2,0]
    law p ∧ ordered (gaps p) ∧ (gaps (applyTo K p)).2 = -1/20 := by
  exact RatioOrbit.threeFailure

theorem fourChain (t : ℝ) (ht : 0 < t) (ht' : t < 1/72) :
    symmetricChain (L t) ∧ ∀ i, 1/2 < L t i i := by
  exact RatioOrbit.fourChain t ht ht'

theorem moments (t : ℝ) (q : Fin 4 → ℝ) :
    V (applyTo (L t) q) = (1/2 + 20*t)*V q ∧
    W (applyTo (L t) q) = (1/2 + 18*t)*W q := by
  exact RatioOrbit.moments t q

theorem coneStep (t : ℝ) (q : Fin 4 → ℝ) (ht : 0 < t) (hq : sortedFour q)
    (hc : cone q) : strictFour (applyTo (L t) q) ∧ cone (applyTo (L t) q) := by
  exact RatioOrbit.coneStep t q ht hq hc

theorem coneOrbit (t : ℝ) (q : Fin 4 → ℝ) (ht : 0 < t) (hq : sortedFour q)
    (hc : cone q) : ∀ n, strictFour (evolve (L t) q (n+1)) := by
  exact RatioOrbit.coneOrbit t q ht hq hc

theorem fourEndpoint (t : ℝ) (ht : 0 < t) :
    law (![1,0,0,0] : Fin 4 → ℝ) ∧
    ∀ n, strictFour (evolve (L t) ![1,0,0,0] (n+1)) := by
  exact RatioOrbit.fourEndpoint t ht

theorem fourFailure (t : ℝ) :
    let p : Fin 4 → ℝ := ![1/2,1/2,0,0]
    law p ∧ sortedFour p ∧ applyTo (L t) p 2 - applyTo (L t) p 3 = -t/2 := by
  exact RatioOrbit.fourFailure t

theorem delayChain :
    symmetricChain Q ∧ ∀ i, 1/2 < Q i i := by
  exact RatioOrbit.delayChain

theorem ratioGrowth : StrictMono R := by
  exact RatioOrbit.ratioGrowth

theorem gapFormula (s : ℝ) (n : ℕ) :
    let p := evolve Q (start s) n
    p 0 - p 1 = (1/2)^n*(1-2*s)+(3-2*s)/10*U n - s/6*T n ∧
    p 1 - p 2 = (1/2)^n*s+(3-2*s)/10*U n + s/2*T n ∧
    p 2 - p 3 = (3-2*s)/10*U n - s/2*T n := by
  exact RatioOrbit.gapFormula s n

theorem delay (N : ℕ) (hN : 0 < N) :
    ∃ q : Fin 4 → ℝ, law q ∧ sortedFour q ∧
      (∀ n < N, strictFour (evolve Q q (n+1))) ∧
      evolve Q q (N+1) 2 < evolve Q q (N+1) 3 := by
  exact RatioOrbit.delay N hN

end RatioOrbitChallenge
