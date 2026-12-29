module

public import RangeTail.Walk

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

-- BEGIN WORD DEFINITIONS
namespace RangeTail

variable {V : Type}

/-- The coordinate process on finite words. Only indices below T are used. -/
def coord (V : Type) [Nonempty V] (T : ℕ) (i : ℕ) (ω : Fin T → V) : V :=
  if hi : i < T then ω ⟨i,hi⟩ else Classical.arbitrary V

/-- Word probability under initial distribution ν and transition kernel P, with deterministic
restarts to ν at all indices in R. -/
def wordMass [Nonempty V] (ν : V → ℝ) (P : V → V → ℝ) (R : ℕ → Prop)
    (T : ℕ) (ω : Fin T → V) : ℝ :=
  ∏ i ∈ range T, trans ν P R i (coord V T (i-1) ω) (coord V T i ω)

/-- Simple random walk, with holding at isolated vertices. -/
def simpleWalk [Fintype V] (E : V → V → Prop) (x y : V) : ℝ :=
  if (univ.filter (E x)).card = 0 then (hit x y : ℝ)
  else if E x y then 1 / ((univ.filter (E x)).card : ℝ) else 0

end RangeTail
-- END WORD DEFINITIONS
