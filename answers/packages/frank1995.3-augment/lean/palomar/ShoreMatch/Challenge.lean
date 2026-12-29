module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Push

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace ShoreMatch

variable {V I C E A : Type}

abbrev Ends (A : Type) := A × Bool

def opp (a : Ends A) : Ends A := (a.1, !a.2)

def Same (c : I → C) (i j : I) := c i = c j

def Blocked (c : I → C) (r : I → Prop) (i j : I) :=
  i ≠ j ∧ Same c i j ∧ ¬ r i ∧ ¬ r j

def Pieces (c : I → C) (r : I → Prop) (P : I → V → Prop) :=
  (∀ i, ∃ x, P i x) ∧
  (∀ i j x, Same c i j → P i x → P j x → i = j) ∧
  (∀ i, ∃! j, Same c i j ∧ r j) ∧
  (∀ i, ∃ j, Same c i j ∧ i ≠ j)

def Shore (c : I → C) (P : I → V → Prop) (s : Ends I) (x : V) : Prop :=
  if s.2 then P s.1 x else ∃ j, Same c s.1 j ∧ s.1 ≠ j ∧ P j x

def Joins (c : I → C) (P : I → V → Prop) (s : Ends I) (x y : V) :=
  Shore c P s x ∧ Shore c P (opp s) y

def Ordered (R : Ends I → Ends I → Prop) :=
  (∀ u, ¬ R u u) ∧ (∀ u v w, R u v → R v w → R u w) ∧
  (∀ u v, R u v → R (opp v) (opp u))

def Compatible (c : I → C) (r : I → Prop) (P : I → V → Prop)
    (R : Ends I → Ends I → Prop) :=
  (∀ s t, R s t → ∀ x, Shore c P t x → Shore c P s x) ∧
  (∀ s t, R s t → ¬ Blocked c r s.1 t.1) ∧
  (∀ s t x y, Joins c P s x y → Joins c P t x y → ¬ Blocked c r s.1 t.1 →
    s = t ∨ R s t ∨ R t s)

def Connected (c : I → C) (P : I → V → Prop) (x : Ends E → V) :=
  ∀ (S : Finset I) (a b : I), a ∈ S → b ∉ S → Same c a b →
    (∀ i ∈ S, Same c a i) →
    ∃ (i j : I) (d : Ends E), i ∈ S ∧ j ∉ S ∧ Same c i j ∧ P i (x d) ∧ P j (x (opp d))

def Allocated (c : I → C) (r : I → Prop) (P : I → V → Prop)
    (x : Ends E → V) (a : Ends I → Ends E) :=
  (∀ s, a (opp s) = opp (a s)) ∧
  (∀ s, Shore c P s (x (a s))) ∧
  ∀ s t, a s = a t → ¬ Blocked c r s.1 t.1

def Matching (R : A → A → Prop) (f : A → A) :=
  Function.Involutive f ∧ ∀ u, f u ≠ u → R u (f u)

def Exposed [Fintype A] (f : A → A) := univ.filter fun u => f u = u

def Link (R : Ends I → Ends I → Prop) (s t : Ends I) := R s (opp t)

def Routed (c : I → C) (r : I → Prop) (P : I → V → Prop)
    (T : Finset (Ends I)) (h : Ends I → Ends I) (y : Ends I → V) (a : Ends I → Ends I) :=
  (∀ u ∈ T, h u ∈ T ∧ h (h u) = u ∧ h u ≠ u ∧ y u ≠ y (h u)) ∧
  (∀ s, a s ∈ T ∧ a (opp s) = h (a s) ∧ Shore c P s (y (a s))) ∧
  ∀ s t, a s = a t → ¬ Blocked c r s.1 t.1

def Load (T : Finset A) (y : A → V) (v : V) := #(T.filter fun u => y u = v)

end ShoreMatch
-- END SHARED DEFINITIONS

open ShoreMatch
open scoped Classical

namespace ShoreMatchChallenge

theorem allocate (V I C E : Type) [Fintype I] (c : I → C) (r : I → Prop)
    (P : I → V → Prop) (hp : Pieces c r P) (x : Ends E → V)
    (hx : Connected c P x) : ∃ a, Allocated c r P x a := by sorry

theorem encode (V I C E : Type) [Fintype I] (c : I → C) (r : I → Prop)
    (P : I → V → Prop) (R : Ends I → Ends I → Prop)
    (ho : Ordered R) (hc : Compatible c r P R)
    (x : Ends E → V) (a : Ends I → Ends E) (ha : Allocated c r P x a) :
    ∃ f, Matching (Link R) f ∧ Set.InjOn a (Exposed f) := by sorry

theorem improve (A : Type) [Fintype A] (L : A → A → Prop)
    (g : A → A) (hg : Matching L g) :
    ∃ f, Matching L f ∧ Exposed f ⊆ Exposed g ∧
      ∀ h, Matching L h → #(Exposed f) ≤ #(Exposed h) := by sorry

theorem decode (V I C : Type) [Fintype I] (c : I → C) (r : I → Prop)
    (P : I → V → Prop) (hp : Pieces c r P) (R : Ends I → Ends I → Prop)
    (ho : Ordered R) (hc : Compatible c r P R)
    (f : Ends I → Ends I) (hf : Matching (Link R) f) (y : Ends I → V)
    (hy : ∀ u ∈ Exposed f, Shore c P u (y u)) :
    ∃ h a, Routed c r P (Exposed f) h y a := by sorry

theorem transfer (V I C E : Type) [Fintype I] [Fintype E]
    (c : I → C) (r : I → Prop) (P : I → V → Prop) (hp : Pieces c r P)
    (R : Ends I → Ends I → Prop) (ho : Ordered R) (hc : Compatible c r P R)
    (x : Ends E → V) (hx : Connected c P x) :
    ∃ T h y a, Routed c r P T h y a ∧
      (∀ v, Load T y v ≤ Load univ x v) ∧
      ∀ (D : Type) [Fintype D] (z : Ends D → V), Connected c P z → #T ≤ 2 * Fintype.card D := by sorry

end ShoreMatchChallenge
