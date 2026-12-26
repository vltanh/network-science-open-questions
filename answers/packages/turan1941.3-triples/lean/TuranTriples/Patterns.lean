module

public import TuranTriples.Checker

@[expose] public section

namespace TuranTriples

open Finset

/-- An ordered list of classes, with the last three used by the capacity-five rule.
Indices 0,...,10 are X₁,X₂,X₃,Y₁,P,Q,S,Y₂,Z₂,Y₃,Z₃, followed by B,D,E. -/
abbrev Colour := Fin 14

/-- Red neighbourhoods by binary digits, omitting the variable Y₁Q pairs. -/
def row (i : ℕ) : ℕ :=
  [1295,1271,887,9,2022,1974,2006,1522,757,1908,755][i]?.getD 0

def free (i j : ℕ) : Bool :=
  (i == 3 && j == 5) || (i == 5 && j == 3)

def red (i j : ℕ) (p : Bool) : Bool := (row i).testBit j || (free i j && p)

def inC (i : ℕ) : Bool := i == 0 || i == 3 || i == 4

/-- Triples on a pair in one part and a vertex in its prescribed destination. -/
def arrow (i j k : ℕ) (p : Bool) : Bool :=
  if i < 11 ∧ j < 11 then
    (inC i == inC j) && (if inC i == p then k == 11 else k == 12)
  else
    (i == j) && ((i == 11 && inC k) || (i == 12 && k == 13) ||
      (i == 13 && decide (k < 11) && !inC k))

def rainbow (i j k : ℕ) : Bool :=
  decide (i < 3 ∧ j < 3 ∧ k < 3) && (i != j) && (j != k) && (i != k)

abbrev Pattern := ℕ → ℕ → ℕ → Bool → Bool → Bool → Bool

/-- The Boolean parameters record whether the residues on ij,jk,ik differ. -/
def pattern (i j k : ℕ) (p q r : Bool) : Bool :=
  let a := red i j p
  let b := red j k q
  let c := red i k r
  if i < 11 ∧ j < 11 ∧ k < 11 then
    !rainbow i j k && (a == b) && (b == c)
  else
    (i == j && j == k) || arrow i j k a || arrow j k i b || arrow i k j c

/-- In a set avoiding the rule and meeting S, every Y₁Q pair must be red.
Without S, discard every constraint involving a variable pair. -/
def allowed (meetsS : Bool) (i j k : ℕ) : Bool :=
  !pattern i j k true true true || (!meetsS && (free i j || free j k || free i k))

def start (d : ℕ) (meetsS : Bool) : ℕ :=
  if meetsS then 2^d - 1 else 2^d - 1 - 2^6

set_option maxHeartbeats 2400000 in
theorem clear_five : ∀ b : Bool,
    clear 11 (mask 11 (allowed b)) 5 [] (start 11 b) = true := by decide +kernel

set_option maxHeartbeats 2400000 in
theorem clear_six : ∀ b : Bool,
    clear 14 (mask 14 (allowed b)) 6 [] (start 14 b) = true := by decide +kernel


end TuranTriples
