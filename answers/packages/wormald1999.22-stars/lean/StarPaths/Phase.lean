module

public import StarPaths.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarPaths

variable {V : Type}

/-- Drift of the normalized isolate fraction. See `lem:depletion`. -/
theorem depletion (y : ℝ) (h : y ≤ 1) :
    -1 + 2*y - 2*y/(2-y) ≤ -(1/2) := by
  have ht : 0 < 2-y := by linarith
  field_simp
  nlinarith [sq_nonneg (8*y-5)]

/-- Accessible sizes of cycles obtained by matching path ends. See `lem:available`. -/
theorem available (j : ℕ) (h : 3 ≤ j) (hn : j ≠ 4) :
    ∃ a b c : ℕ, j = 3*a + 5*b + 7*c := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases h3 : j = 3
    · exact ⟨1,0,0,by omega⟩
    by_cases h5 : j = 5
    · exact ⟨0,1,0,by omega⟩
    by_cases h7 : j = 7
    · exact ⟨0,0,1,by omega⟩
    obtain ⟨a,b,c,he⟩ := ih (j-3) (by omega) (by omega) (by omega)
    exact ⟨a+1,b,c,by omega⟩

end StarPaths
