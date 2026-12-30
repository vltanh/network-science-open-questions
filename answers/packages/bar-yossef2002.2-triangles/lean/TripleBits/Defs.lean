module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical BigOperators
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace TripleBits

abbrev Signs (I : Type) := I → Bool
abbrev Block (I : Type) := I → Signs I
abbrev Query (I : Type) := Signs I × Signs I
abbrev Table (B I : Type) := B → Block I

def sign (b : Bool) : ℝ := if b then -1 else 1

def entry (b y z : Bool) : ℕ := if b = (y ^^ z) then 1 else 0

def gap (x y : Bool) : ℕ := if x = y then 0 else 1

variable {I B : Type}

def delta (X Y : Block I) (i j : I) : ℝ := (sign (X i j) - sign (Y i j)) / 2

def linear (a : I → ℝ) (s : Finset I) (y : Signs I) := ∑ i ∈ s, a i * sign (y i)

variable [Fintype I]

def form (a : I → I → ℝ) (q : Query I) : ℝ :=
  linear (fun i => linear (a i) univ q.2) univ q.1

def normSq (a : I → I → ℝ) : ℝ := ∑ i, ∑ j, (a i j)^2

def hits (X : Block I) (q : Query I) : ℕ :=
  ∑ i, ∑ j, entry (X i j) (q.1 i) (q.2 j)

def dist (X Y : Block I) : ℕ :=
  ∑ i, ∑ j, gap (X i j) (Y i j)

def miss (X : Block I) (f : Query I → ℝ) (q : Query I) : ℝ :=
  if |(hits X q : ℝ) - f q| ≤ Fintype.card I / (64:ℝ) then 0 else 1

def risk (X : Block I) (f : Query I → ℝ) : ℝ := 𝔼 q, miss X f q

variable [Fintype B]

def loss (X : Table B I) (f : B → Query I → ℝ) : ℝ := 𝔼 b, risk (X b) (f b)

def ham (X Y : Table B I) : ℕ := ∑ b, dist (X b) (Y b)

def volume (B I : Type) [Fintype B] [Fintype I] : ℕ :=
  Fintype.card B * Fintype.card I^2

def ballWeight (X Y : Table B I) : ℝ :=
  (5/4 : ℝ)^(volume B I) * (64/125 : ℝ)^(ham X Y)

end TripleBits
-- END SHARED DEFINITIONS
