module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace RatioOrbit

def symmetricChain {k : ℕ} (P : Fin k → Fin k → ℝ) : Prop :=
  (∀ i j, 0 < P i j) ∧ (∀ i j, P i j = P j i) ∧ ∀ i, ∑ j, P i j = 1

def law {k : ℕ} (q : Fin k → ℝ) : Prop :=
  (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1

def applyTo {k : ℕ} (P : Fin k → Fin k → ℝ) (q : Fin k → ℝ) (i : Fin k) :=
  ∑ j, P i j * q j

def evolve {k : ℕ} (P : Fin k → Fin k → ℝ) (q : Fin k → ℝ) : ℕ → Fin k → ℝ
  | 0 => q
  | n+1 => applyTo P (evolve P q n)

def act (a b c d : ℝ) (z : ℝ × ℝ) :=
  (a*z.1 + b*z.2, c*z.1 + d*z.2)

def orbit (a b c d : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | n+1 => act a b c d (orbit a b c d n)

def ordered (z : ℝ × ℝ) : Prop := 0 ≤ z.1 ∧ 0 ≤ z.2

def interior (z : ℝ × ℝ) : Prop := 0 < z.1 ∧ 0 < z.2

def weakAll (a b c d : ℝ) : Prop := ∀ n, ordered (orbit a b c d n)

def strictAll (a b c d : ℝ) : Prop := ∀ n, interior (orbit a b c d (n+1))

def gaps (f : Fin 3 → ℝ) := (f 0 - f 1, f 1 - f 2)

def K : Fin 3 → Fin 3 → ℝ :=
  ![![7/10,2/10,1/10], ![2/10,3/10,5/10], ![1/10,5/10,4/10]]

def v : Fin 4 → ℝ := ![3,1,-1,-3]

def w : Fin 4 → ℝ := ![0,1,-2,1]

def L (t : ℝ) (i j : Fin 4) :=
  (if i = j then (1:ℝ)/2 else 0) + 1/8 + t * (v i * v j + 3*w i*w j)

def V (q : Fin 4 → ℝ) := 3*q 0 + q 1 - q 2 - 3*q 3

def W (q : Fin 4 → ℝ) := q 1 - 2*q 2 + q 3

def cone (q : Fin 4 → ℝ) : Prop := 9*|W q| < 2*V q

def sortedFour (q : Fin 4 → ℝ) : Prop := q 1 ≤ q 0 ∧ q 2 ≤ q 1 ∧ q 3 ≤ q 2

def strictFour (q : Fin 4 → ℝ) : Prop := q 1 < q 0 ∧ q 2 < q 1 ∧ q 3 < q 2

def Q (i j : Fin 4) :=
  (if i = j then (1:ℝ)/2 else 0) + 1/8 + (v i * v j + 4*w i*w j)/200

def U (n : ℕ) := (3/5:ℝ)^n - (1/2:ℝ)^n

def T (n : ℕ) := (31/50:ℝ)^n - (1/2:ℝ)^n

def R (n : ℕ) := T (n+1) / U (n+1)

def start (s : ℝ) : Fin 4 → ℝ := ![1-s,s,0,0]

end RatioOrbit
-- END SHARED DEFINITIONS

open RatioOrbit
open scoped Classical

namespace RatioOrbitChallenge

theorem scalar (u r : ℝ) (hu : 0 < u) (hr : 0 ≤ r*u) :
    ∀ z : ℝ, 0 ≤ z → 0 ≤ r*z := by sorry

theorem recurrence (a b c d : ℝ) (n : ℕ) :
    orbit a b c d (n+2) =
      ((a+d)*(orbit a b c d (n+1)).1 + (b*c-a*d)*(orbit a b c d n).1,
       (a+d)*(orbit a b c d (n+1)).2 + (b*c-a*d)*(orbit a b c d n).2) := by sorry

theorem escape (a b c d : ℝ) (ha : 0 ≤ a) (hb : b < 0) (hc : 0 < c)
    (hd : a < d) : ¬ weakAll a b c d := by sorry

theorem weakTest (a b c d : ℝ) (h : b < 0 → 0 < c → a < d) :
    weakAll a b c d ↔ 0 ≤ a ∧
      (c = 0 ∨ (0 < c ∧ 0 ≤ b ∧ 0 ≤ a+d)) := by sorry

theorem strictTest (a b c d : ℝ) (h : b < 0 → 0 < c → a < d) :
    strictAll a b c d ↔ 0 < a ∧ 0 < c ∧ 0 ≤ b ∧ 0 < a+d := by sorry

theorem difference (P : Fin 3 → Fin 3 → ℝ) (f : Fin 3 → ℝ)
    (hp : ∀ i, ∑ j, P i j = 1) :
    gaps (applyTo P f) = act (P 0 0 - P 1 0) (P 1 2 - P 0 2)
      (P 1 0 - P 2 0) (P 2 2 - P 1 2) (gaps f) := by sorry

theorem reversibleOrder (P : Fin 3 → Fin 3 → ℝ) (π : Fin 3 → ℝ)
    (hp : ∀ i, ∑ j, P i j = 1) (hπ : ∀ i, 0 < π i)
    (hb : ∀ i j, π i * P i j = π j * P j i)
    (h₁ : P 1 2 - P 0 2 < 0) (h₂ : 0 < P 1 0 - P 2 0) :
    P 0 0 - P 1 0 < P 2 2 - P 1 2 := by sorry

theorem lazy (a b c d : ℝ) (h : b < 0 → 0 < c → a < d)
    (hd : 0 ≤ d) (hs : strictAll a b c d) :
    ∀ z : ℝ × ℝ, ordered z → ordered (act a b c d z) := by sorry

theorem threeChain : symmetricChain K := by sorry

theorem threeEndpoint :
    law (![1,0,0] : Fin 3 → ℝ) ∧
    ∀ n, interior (gaps (evolve K ![1,0,0] (n+1))) := by sorry

theorem threeFailure :
    let p : Fin 3 → ℝ := ![1/2,1/2,0]
    law p ∧ ordered (gaps p) ∧ (gaps (applyTo K p)).2 = -1/20 := by sorry

theorem fourChain (t : ℝ) (ht : 0 < t) (ht' : t < 1/72) :
    symmetricChain (L t) ∧ ∀ i, 1/2 < L t i i := by sorry

theorem moments (t : ℝ) (q : Fin 4 → ℝ) :
    V (applyTo (L t) q) = (1/2 + 20*t)*V q ∧
    W (applyTo (L t) q) = (1/2 + 18*t)*W q := by sorry

theorem coneStep (t : ℝ) (q : Fin 4 → ℝ) (ht : 0 < t) (hq : sortedFour q)
    (hc : cone q) : strictFour (applyTo (L t) q) ∧ cone (applyTo (L t) q) := by sorry

theorem coneOrbit (t : ℝ) (q : Fin 4 → ℝ) (ht : 0 < t) (hq : sortedFour q)
    (hc : cone q) : ∀ n, strictFour (evolve (L t) q (n+1)) := by sorry

theorem fourEndpoint (t : ℝ) (ht : 0 < t) :
    law (![1,0,0,0] : Fin 4 → ℝ) ∧
    ∀ n, strictFour (evolve (L t) ![1,0,0,0] (n+1)) := by sorry

theorem fourFailure (t : ℝ) :
    let p : Fin 4 → ℝ := ![1/2,1/2,0,0]
    law p ∧ sortedFour p ∧ applyTo (L t) p 2 - applyTo (L t) p 3 = -t/2 := by sorry

theorem delayChain :
    symmetricChain Q ∧ ∀ i, 1/2 < Q i i := by sorry

theorem ratioGrowth : StrictMono R := by sorry

theorem gapFormula (s : ℝ) (n : ℕ) :
    let p := evolve Q (start s) n
    p 0 - p 1 = (1/2)^n*(1-2*s)+(3-2*s)/10*U n - s/6*T n ∧
    p 1 - p 2 = (1/2)^n*s+(3-2*s)/10*U n + s/2*T n ∧
    p 2 - p 3 = (3-2*s)/10*U n - s/2*T n := by sorry

theorem delay (N : ℕ) (hN : 0 < N) :
    ∃ q : Fin 4 → ℝ, law q ∧ sortedFour q ∧
      (∀ n < N, strictFour (evolve Q q (n+1))) ∧
      evolve Q q (N+1) 2 < evolve Q q (N+1) 3 := by sorry

end RatioOrbitChallenge
