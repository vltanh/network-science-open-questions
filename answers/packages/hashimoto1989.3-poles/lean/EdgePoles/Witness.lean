module

public import EdgePoles.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgePoles

variable {V : Type}

/-- A collision of one-dimensional edge representations. See `thm:witness`. -/
theorem negative :
    line witness (put witness (fun x _ => sign x)) 2 (-1) ∧
    line witness (put witness (fun _ y => sign y)) (-1) 2 ∧
    factor 2 (-1) = factor (-1) 2 ∧ (2 : ℂ) ≠ -1 := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro e
    have h := congrFun (congrFun e 0) 0
    norm_num [put, witness, sign] at h
  · funext x y
    fin_cases x <;> fin_cases y <;>
      norm_num [first, put, witness, sign, Fin.sum_univ_succ]
  · funext x y
    fin_cases x <;> fin_cases y <;>
      norm_num [second, put, witness, sign, Fin.sum_univ_succ]
  · intro e
    have h := congrFun (congrFun e 0) 0
    norm_num [put, witness, sign] at h
  · funext x y
    fin_cases x <;> fin_cases y <;>
      norm_num [first, put, witness, sign, Fin.sum_univ_succ]
  · funext x y
    fin_cases x <;> fin_cases y <;>
      norm_num [second, put, witness, sign, Fin.sum_univ_succ]
  · unfold factor
    rw [mul_comm (2 : ℂ) (-1)]
  · norm_num

end EdgePoles
