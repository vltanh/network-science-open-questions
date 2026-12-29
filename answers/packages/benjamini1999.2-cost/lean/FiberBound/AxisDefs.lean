module

public import FiberBound.VDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Axis

/-- Free group on the horizontal generator and the vertical generator. -/
abbrev Words := FreeGroup Bool

abbrev Point := Virtual.Site Bool Unit

def horiz : Words := FreeGroup.of false

def vert (d : Bool) : Words := Virtual.letter (true,d)

def jump (i j : ℕ) (d : Bool) : Words := horiz^j * vert d * (horiz^i)⁻¹

def jumps (A : Finset ℕ) : Finset Words :=
  ((A ×ˢ A) ×ˢ (univ : Finset Bool)).image (fun p => jump p.1.1 p.1.2 p.2)

/-- Coordinates inverted so left group translations act as right tree shifts. -/
def frame : Words ≃ Point where
  toFun x := (x⁻¹,())
  invFun v := v.1⁻¹
  left_inv _ := inv_inv _
  right_inv _ := Prod.ext (inv_inv _) rfl

def adjacent (A : Finset ℕ) (v w : Point) : Prop :=
  w.1 * v.1⁻¹ ∈ jumps A

/-- A packing of translates with start set T on the integer line. -/
def packing (A : Finset ℕ) (T : Set ℤ) : Prop :=
  ∀ x : ℤ, ∀ i ∈ A, ∀ j ∈ A, x-i ∈ T → x-j ∈ T → i = j

def hit (A : Finset ℕ) (T : Set ℤ) (x : ℤ) : Prop := ∃ i ∈ A, x-i ∈ T

def tiles (A : Finset ℕ) : Prop := ∃ T : Set ℤ, packing A T ∧ ∀ x, hit A T x

def repeats (T : Set ℤ) (P : ℕ) : Prop := ∀ x : ℤ, x+P ∈ T ↔ x ∈ T

/-- Fraction of sites covered in the interval from 0 through L−1. -/
def covered (A : Finset ℕ) (T : Set ℤ) (L : ℕ) : ℝ :=
  (#{i ∈ range L | hit A T (i : ℕ)} : ℝ) / L

/-- Disjoint translates of A contained in K, one translate per selected start. -/
def fits (A : Finset ℕ) (K : Finset Point) (Q : Finset Words) : Prop :=
  (∀ x ∈ Q, ∀ i ∈ A, (horiz^i*x,()) ∈ K) ∧
  (∀ x ∈ Q, ∀ y ∈ Q, ∀ i ∈ A, ∀ j ∈ A, horiz^i*x = horiz^j*y → x = y)

end Axis

end FiberBound
