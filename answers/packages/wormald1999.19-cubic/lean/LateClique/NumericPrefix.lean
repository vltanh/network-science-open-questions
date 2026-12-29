module

public import LateClique.NumericDual

@[expose] public section
open Finset Filter Topology
noncomputable section

namespace LateClique.Cubic

/-- Integral denominators in the terminal recurrence. -/
def count (j e a : ℕ) := j*(2*j-1) + 2*a*j + e

lemma count_pos {j : ℕ} (hj : 1 ≤ j) (e a : ℕ) : 0 < count j e a := by
  have : 0 < 2*j-1 := by omega
  unfold count
  positivity

lemma count_cast {j : ℕ} (hj : 1 ≤ j) (e a : ℕ) : (count j e a : ℝ) = D j e a := by
  unfold count D outsidePairs
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ 2*j)]
  push_cast
  rfl

def Row.real (f : Row ℕ) := f.map (fun x => (x:ℝ))

def Row.neighbours (f : Row ℕ) : Row ℕ :=
  ⟨6*f.single, 4*f.wedge+f.matching, 3*f.spanning+f.triangle, 4*f.spanning,
    3*f.four, 3*f.four, 2*f.five, f.full, 0⟩

lemma neighbours_cast (f : Row ℕ) :
    f.neighbours.real = f.real.parents := by
  simp [Row.real,Row.map,Row.neighbours,Row.parents]

/-- Solve the triangular system from large sets downwards, rounding each quotient. -/
def pull (j : ℕ) (up : Bool) (f : Row ℕ) : Row ℕ :=
  let d := count j 6 4
  let u := f.full
  let t := (d*f.five+u) / count j 5 4 + up.toNat
  let r := (d*f.four+2*t) / count j 4 4 + up.toNat
  let g := (d*f.spanning+3*r) / count j 3 4 + up.toNat
  let h := (d*f.triangle+3*r) / count j 3 3 + up.toNat
  let m := (d*f.matching+4*g) / count j 2 4 + up.toNat
  let w := (d*f.wedge+(3*g+h)) / count j 2 3 + up.toNat
  let e := (d*f.single+(4*w+m)) / count j 1 2 + up.toNat
  let z := (d*f.zero+6*e) / count j 0 0 + up.toNat
  ⟨z,e,w,m,h,g,r,t,u⟩

lemma rounded (j : ℕ) (up : Bool) (f : Row ℕ) (e a : ℕ) (h : Shape e a) :
    let g := pull j up f
    g.get e a = if e = 6 then f.full
      else (count j 6 4 * f.get e a + g.neighbours.get e a) / count j e a + up.toNat := by
  cases h <;> rfl

lemma pull_comparison {j : ℕ} (hj : 1 ≤ j) (up : Bool) (f : Row ℕ) :
    transition up j (pull j up f).real f.real := by
  intro e a hs
  by_cases he : e = 6
  · subst e
    cases hs
    change bound up (D j 6 4 * (f.full:ℝ)) (D j 6 4 * (f.full:ℝ) + 0)
    rw [add_zero]
    simp [bound]
  let g := pull j up f
  let x := count j 6 4 * f.get e a + g.neighbours.get e a
  have hr : g.get e a = x / count j e a + up.toNat := by
    rw [show g = pull j up f from rfl,rounded _ _ _ _ _ hs,ite_eq_right he]
  have hw : bound up ((count j e a * g.get e a:ℕ):ℝ) x := by
    rw [hr]
    cases up
    · exact Nat.cast_le.mpr (Nat.mul_div_le x _)
    · exact Nat.cast_le.mpr (Nat.lt_mul_div_succ x (count_pos hj _ _)).le
  unfold x at hw
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, count_cast hj, count_cast hj] at hw
  rw [← neighbours_cast]
  simp only [Row.real,Row.get_map]
  exact hw

/-- Propagate endpoint weights from the cutoff to zero. -/
def back (up : Bool) : ℕ → Row ℕ → Row ℕ
  | 0, f => f
  | j+1, f => back up j (pull (j+1) up f)

def tally (f : Row ℕ) :=
  f.zero + 6*f.single + 12*f.wedge + 3*f.matching + 4*f.triangle +
    16*f.spanning + 15*f.four + 6*f.five + f.full

lemma early (up : Bool) (j : ℕ) (f : Row ℕ) :
    bound up (24 * tally (back up j f)) (value j f.real) := by
  induction j generalizing f with
  | zero =>
    rw [back, initial]
    simp [tally,total,Row.real,Row.map,bound]
  | succ j ih =>
    rw [back]
    exact (ih _).trans (dual_step (Nat.succ_pos j) (pull_comparison (Nat.succ_pos j) up f))

end LateClique.Cubic
