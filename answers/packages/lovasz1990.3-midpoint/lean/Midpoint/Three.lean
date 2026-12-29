module

public import Midpoint.Cone

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Midpoint

variable {X I : Type}

/-- Holding cannot change the absorbing middle state on the interval of length two. See `lem:trap`. -/
theorem trap (r : ℝ) (t : ℕ) :
    (inward r)^[t] ![0,1,0] = ![0,1,0] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih]
    funext i
    fin_cases i <;> simp [inward]

/-- The lazy adjacent walk has the explicit two-mode evolution. See `thm:reference`. -/
theorem reference (a b : ℝ) (t : ℕ) :
    adjacent^[t] (mode a b 0) = mode a b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih]
    funext i
    fin_cases i <;> simp [mode,adjacent,pow_succ] <;> ring

end Midpoint
