module

public import LateClique.NumericDual

@[expose] public section
open Finset Filter Topology
noncomputable section

namespace LateClique.Cubic

/-! A coefficient list is in increasing order of degree. All coefficients used
in the comparisons are natural numbers. The variable is the offset from 256. -/

abbrev Poly := List ℕ

def plus : Poly → Poly → Poly
  | [], p => p
  | p, [] => p
  | a :: p, b :: q => (a+b) :: plus p q

def smul (c : ℕ) (p : Poly) : Poly := p.map (c*·)

def lin (a : ℕ) (p : Poly) := plus (smul a p) (0 :: p)

def shift : Poly → Poly
  | [] => []
  | a :: p => plus [a] (lin 1 (shift p))

def diag (e a : ℕ) (p : Poly) :=
  plus (smul (257*513 + 514*a + e) p)
    (0 :: plus (smul (1027+2*a) p) (0 :: smul 2 p))

def polyLE : Poly → Poly → Bool
  | [], _ => true
  | _::_, [] => false
  | a :: p, b :: q => a ≤ b && polyLE p q

/-- Compare the diagonal and shifted weights after clearing the common denominator.
Here p gives the current class and q sums the weights after one insertion. -/
def test (up : Bool) (e a : ℕ) (p q : Poly) :=
  let l := lin 267 (diag e a p)
  let r := plus (lin 257 (diag 6 4 (shift p))) (lin 267 q)
  if up then polyLE r l else polyLE l r

def val (x : ℝ) : Poly → ℝ
  | [] => 0
  | a :: p => a + x * val x p

variable (x : ℝ) (p q : Poly)

lemma val_zero : val 0 p = (p.headD 0 : ℝ) := by
  cases p <;> simp [val]

lemma val_add : val x (plus p q) = val x p + val x q := by
  induction p generalizing q with
  | nil => simp [plus,val]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,val]
    | cons b q =>
      simp only [plus,val,ih,Nat.cast_add]
      ring

lemma val_smul (a : ℕ) : val x (smul a p) = a * val x p := by
  induction p with
  | nil => simp [val,smul]
  | cons b p ih =>
    simp only [show smul a (b::p) = (a*b)::smul a p from rfl,val,ih,Nat.cast_mul]
    ring

lemma val_lin (a : ℕ) : val x (lin a p) = (x + a) * val x p := by
  rw [lin, val_add, val_smul, val]
  push_cast
  ring

lemma val_shift : val x (shift p) = val (x+1) p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [shift,val_add,val_lin,ih,val,val,val]
    push_cast
    ring

lemma val_diag (j e a : ℕ) :
    val j (diag e a p) = D (j+257) e a * val j p := by
  simp only [diag,val_add,val_smul,val,D,outsidePairs]
  push_cast
  ring

variable {x p q}

lemma val_nonneg (hx : 0 ≤ x) (p : Poly) : 0 ≤ val x p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih => rw [val]; positivity

lemma val_le (hx : 0 ≤ x) (h : polyLE p q = true) : val x p ≤ val x q := by
  induction p generalizing q with
  | nil => exact val_nonneg hx q
  | cons a p ih =>
    cases q with
    | nil => contradiction
    | cons b q =>
      obtain ⟨ha,hp⟩ := Bool.and_eq_true_iff.mp h
      rw [val,val]
      exact add_le_add (Nat.cast_le.mpr (of_decide_eq_true ha))
        (mul_le_mul_of_nonneg_left (ih hp) hx)

lemma val_growth (p : Poly) (j n : ℕ) (hp : p.length ≤ n+1) :
    val j p ≤ val 1 p * ((j:ℝ)+256)^n := by
  induction n generalizing p with
  | zero =>
    cases p with
    | nil => simp [val]
    | cons a p =>
      have he : p = [] := List.length_eq_zero_iff.mp (by simpa using hp)
      simp [he,val]
  | succ n ih =>
    cases p with
    | nil => simp [val]
    | cons a p =>
      rw [val,val,one_mul,add_mul]
      have hu : 1 ≤ (j:ℝ)+256 := by linarith [Nat.cast_nonneg (α:=ℝ) j]
      apply add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hu))
      refine (mul_le_mul_of_nonneg_left (ih p (by simpa using hp)) (Nat.cast_nonneg j)).trans ?_
      rw [pow_succ,mul_comm (j:ℝ),← mul_assoc (val 1 p)]
      exact mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg (val_nonneg zero_le_one _) (by positivity))

lemma test_bound {up : Bool} {e a : ℕ} (ht : test up e a p q = true) (j : ℕ) :
    bound up (((j:ℝ)+267) * (D (j+257) e a * val j p))
      (((j:ℝ)+257) * (D (j+257) 6 4 * val ((j:ℝ)+1) p) + ((j:ℝ)+267) * val j q) := by
  have hx : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  cases up <;> simpa only [val_add,val_lin,val_diag,val_shift,Nat.cast_ofNat,
    bound,Bool.false_eq_true,ite_false,ite_true] using val_le hx ht

end LateClique.Cubic
