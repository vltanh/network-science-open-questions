module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Finite experiments for occupation under deletion of a uniform star. -/

@[expose] public section

namespace SparseColours

open scoped BigOperators Classical

noncomputable section

/-- Uniform finite expectation. -/
def avg {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (Fintype.card A : ℝ)⁻¹ * ∑ a, f a

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Incidence as a real indicator. -/
def hit (touch : V → E → Bool) (v : V) (e : E) : ℝ :=
  if touch v e then 1 else 0

/-- Independent uniform occurrences, appended to a multiset. -/
def draws (g : Multiset E → ℝ) : ℕ → Multiset E → ℝ
  | 0, x => g x
  | n+1, x => avg fun e => draws g n (e ::ₘ x)

/-- The update of the history from which the whole star at v is deleted. -/
def censored (touch : V → E → Bool) (v : V) (e : E) (y : Multiset E) : Multiset E :=
  if touch v e then y else e ::ₘ y

/-- Expected sum of activity differences at all prefixes up to n, multiplied by
the final feasibility weight on the full history. Both histories see the same draws. -/
def loss (touch : V → E → Bool) (F G : Multiset E → ℝ) (v : V) :
    ℕ → Multiset E → Multiset E → ℝ
  | 0, x, y => (F x - F y) * G x
  | n+1, x, y => (F x - F y) * draws G (n+1) x +
      avg fun e => loss touch F G v n (e ::ₘ x) (censored touch v e y)

/-- Activity change from one extra occurrence at every prefix. -/
def gain (F G : Multiset E → ℝ) (e : E) : ℕ → Multiset E → ℝ
  | 0, x => (F (e ::ₘ x) - F x) * G (e ::ₘ x)
  | n+1, x => (F (e ::ₘ x) - F x) * draws G (n+1) (e ::ₘ x) +
      avg fun a => gain F G e n (a ::ₘ x)

/-- Expected difference for the star of a uniform root. -/
def starLoss (touch : V → E → Bool) (F G : Multiset E → ℝ)
    (n : ℕ) (x : Multiset E) : ℝ :=
  avg fun v => loss touch F G v n x x

end

end SparseColours
