module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace HiddenTips

abbrev Atom (L : ℕ) := ℤ × Set.Icc (-(L : ℤ)) (L : ℤ)

variable {L : ℕ}

def base (L : ℕ) (i : ℤ) : Atom L :=
  (i, ⟨0, neg_nonpos.mpr (Int.natCast_nonneg L), Int.natCast_nonneg L⟩)

def height (v : Atom L) : ℕ := v.2.val.natAbs

def radius (r : ℤ) (v : Atom L) : ℕ := (v.1 - r).natAbs + height v

def Spine (x y : Atom L) : Prop :=
  x.2.val = 0 ∧ y.2.val = 0 ∧ (x.1 - y.1).natAbs = 1

def Arm (x y : Atom L) : Prop :=
  x.1 = y.1 ∧ (x.2.val - y.2.val).natAbs = 1

/-- A tip bond joins the outer ends of the two arms at a selected column. -/
def Tip (C : ℤ → Prop) (x y : Atom L) : Prop :=
  x.1 = y.1 ∧ C x.1 ∧ height x = L ∧ x.2.val = -y.2.val ∧ x ≠ y

def Bond (C : ℤ → Prop) (x y : Atom L) : Prop :=
  Spine x y ∨ Arm x y ∨ Tip C x y

/-- A dam pattern permits each step according to its ordered endpoints. -/
inductive Arrives (C : ℤ → Prop) (U : Atom L → Atom L → Prop) (r : ℤ) :
    ℕ → Atom L → Prop where
  | start : Arrives C U r 0 (base L r)
  | step {n x y} : Arrives C U r n x → Bond C x y → U x y → Arrives C U r (n+1) y

def Hits (C : ℤ → Prop) (U : Atom L → Atom L → Prop) (r : ℤ) (n : ℕ) : Prop :=
  ∃ k v, Arrives C U r k v ∧ radius r v = n

abbrev Route (L n : ℕ) := Fin (n+1) → Atom L

def Simple {n : ℕ} (C : ℤ → Prop) (r : ℤ) (f : Route L n) : Prop :=
  f 0 = base L r ∧ Function.Injective f ∧
    ∀ i : Fin n, Bond C (f i.castSucc) (f i.succ)

abbrev Walks (L n : ℕ) (C : ℤ → Prop) (r : ℤ) :=
  {f : Route L n // Simple C r f}

def shift (s : ℤ) : Atom L ≃ Atom L where
  toFun v := (v.1 + s, v.2)
  invFun v := (v.1 - s, v.2)
  left_inv v := Prod.ext (add_sub_cancel_right v.1 s) rfl
  right_inv v := Prod.ext (sub_add_cancel v.1 s) rfl

def pull (s : ℤ) (U : Atom L → Atom L → Prop) (x y : Atom L) : Prop :=
  U (shift s x) (shift s y)

/-- The numerator at opening probability a/(a+b), after division by a^n.
Zero coefficients below n are implicit. -/
def scaled (F : ℕ → ℕ) (m n a b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (m+1), F (n+i) * a^i * b^(m-i)

end HiddenTips

open HiddenTips
namespace HiddenTipsChallenge

variable {L n : ℕ} {C : ℤ → Prop} {U : Atom L → Atom L → Prop} {r : ℤ} {x : Atom L}

/-- No walk is shorter than the assigned radius. -/
theorem lower (h : Arrives C U r n x) : radius r x ≤ n := by sorry

/-- With all bonds available the radius is attained. -/
theorem shortest (C : ℤ → Prop) (r : ℤ) (x : Atom L) :
    Arrives C (fun _ _ ↦ True) r (radius r x) x := by sorry

/-- Arbitrary choices of tip bonds give the same event. -/
theorem invisible (C D : ℤ → Prop) (U : Atom L → Atom L → Prop) (r : ℤ) (n : ℕ) :
    Hits C U r n ↔ Hits D U r n := by sorry

theorem finite_walks (L n : ℕ) (C : ℤ → Prop) (r : ℤ) : Finite (Walks L n C r) := by sorry

/-- Equality under translated bond states and strict inequality of walk counts
at two bases in a single graph. -/
theorem separation (hL : 0 < L) (s : ℤ) (off : ¬C r) (on : C (r+s)) :
    (∀ (U : Atom L → Atom L → Prop) (n : ℕ), Hits C U (r+s) n ↔ Hits C (pull s U) r n) ∧
    Nat.card (Walks L (L+1) C r) < Nat.card (Walks L (L+1) C (r+s)) := by sorry

/-- The leading coefficients agree modulo the reduced numerator of p. -/
theorem recover {F G : ℕ → ℕ} {m n a b : ℕ} (co : Nat.Coprime a b)
    (eq : scaled F m n a b = scaled G m n a b) :
    F n ≡ G n [MOD a] ∧ (F n < a → G n < a → F n = G n) := by sorry

end HiddenTipsChallenge
