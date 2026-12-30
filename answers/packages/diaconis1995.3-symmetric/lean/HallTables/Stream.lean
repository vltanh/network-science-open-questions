module

public import HallTables.Coefficients

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace HallTables


open scoped BigOperators

/-- A running accumulator incorporates the pair factorials and remaining singletons. See `thm:stream`. -/
theorem stream (n : ℕ) (f : ℕ → ℤ) (b : ℕ) (bound : 2*b ≤ n) :
    ((n-2*b).factorial : ℤ) * foldPairs n f b =
      ∑ t ∈ range (b+1), ((n-2*t).factorial : ℤ) * 2^t * t.factorial * f t := by
  induction b with
  | zero => simp [foldPairs]
  | succ b ih =>
    have hb : 2*b ≤ n := by omega
    have relation : ((n-2*b).factorial : ℤ) =
        ((n-2*(b+1)).factorial : ℤ) * (↑(n-2*b) : ℤ) * (↑(n-2*b-1) : ℤ) := by
      have eq : n-2*b = n-2*(b+1)+1+1 := by omega
      have eq' : n-2*b-1 = n-2*(b+1)+1 := by omega
      rw [eq',eq,Nat.factorial_succ,Nat.factorial_succ]
      push_cast
      ring
    rw [sum_range_succ,← ih hb,relation,foldPairs]
    ring

end HallTables
