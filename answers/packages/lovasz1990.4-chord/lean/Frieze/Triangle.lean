module

public import Frieze.Chamber

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Frieze

variable {X I : Type}

/-- From the degree-three point the chord walk is farther from uniform at time five. See `thm:reversal`. -/
theorem reversal :
    let p : Fin 4 → ℝ := ![1,0,0,0]
    tv (stepA^[5] p) = 3/128 ∧ tv (stepF^[5] p) = 7/216 := by
  norm_num [tv, stepA, stepF, Function.iterate_succ_apply', Function.iterate_zero_apply]

end Frieze
