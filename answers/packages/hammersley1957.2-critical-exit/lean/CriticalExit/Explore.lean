module

public import CriticalExit.Medium
public import Mathlib.Data.Finset.Prod

@[expose] public section

open Finset
open scoped Classical
namespace CriticalExit

noncomputable section
variable {V I : Type*}

def avg (p : ℝ) (s : Finset I) (f : Finset I → ℝ) := ∑ o ∈ s.powerset, mass p s o * f o

/-- Use the first configuration on D and the second on the remaining bonds. -/
def splice (D a b : Finset I) := (a ∩ D) ∪ (b \ D)

/-- The wet set in U from seed set S. -/
def reach (g : I → Bond V) (o : Finset I) (U S : Finset V) :=
  U.filter fun y => ∃ x ∈ S, Wet g o U x y

def touches (g : I → Bond V) (s : Finset I) (C : Finset V) :=
  s.filter fun i => (g i).tail ∈ C ∨ (g i).head ∈ C

namespace Medium

variable (G : Medium V I)

def swept (n : ℕ) (U : Finset V) (x : V) (o : Finset I) :=
  core G.edge o (G.ball x n ∩ U) x

def fresh (n : ℕ) (U : Finset V) (x : V) (o : Finset I) :=
  (G.layer x n ∩ U).filter (Wet G.edge o (G.ball x n ∩ U) x)

def area (n : ℕ) (U S : Finset V) :=
  (S.biUnion fun x => G.ball x n) ∩ U

def count (n : ℕ) (x : V) (o : Finset I) :=
  #((G.layer x n).filter (Wet G.edge o (G.ball x n) x))

end Medium
end
end CriticalExit
