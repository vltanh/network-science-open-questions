module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Field

/-! Finite directed nets with uniformly permuted outdegrees and independent target draws. -/

@[expose] public section

namespace BalancedNets

open Finset

variable {V : Type*}

/-- A row lists all destinations of lines out of a vertex. -/
abbrev Net (V : Type*) := V → Finset V

/-- A directed walk with at most the indicated number of edges. -/
inductive Route (g : Net V) : V → V → ℕ → Prop
  | stop (x : V) (t : ℕ) : Route g x x t
  | step {x y z : V} {t : ℕ} : y ∈ g x → Route g y z t → Route g x z (t + 1)

/-- A target can be reached from a seed within the given time. -/
def Hit (g : Net V) (S T : Finset V) (t : ℕ) : Prop :=
  ∃ x ∈ S, ∃ y ∈ T, Route g x y t

/-- Indicator of missing all targets through time `t`. -/
noncomputable def miss (S T : Finset V) (t : ℕ) (g : Net V) : ℝ := by
  classical
  exact if Hit g S T t then 0 else 1

variable [Fintype V]

/-- A draw can return a whole subset of destinations. Ordinary lines use singletons. -/
structure Draw (V : Type*) [Fintype V] where
  weight : Finset V → ℝ
  nonneg : ∀ A, 0 ≤ weight A
  total : ∑ A, weight A = 1

noncomputable def bit (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

/-- Containment probability for one draw. -/
noncomputable def cap (p : Draw V) (U : Finset V) : ℝ :=
  ∑ A, p.weight A * bit (A ⊆ U)

variable [DecidableEq V]

/-- Each singleton can occur on a single draw. -/
def Draw.Full (p : Draw V) : Prop := ∀ x, 0 < p.weight {x}

/-- Distribution of the union of the destinations of `d` independent draws. -/
noncomputable def row (p : Draw V) : ℕ → Finset V → ℝ
  | 0, A => if A = ∅ then 1 else 0
  | d + 1, A => ∑ B, ∑ C, if B ∪ C = A then p.weight B * row p d C else 0

/-- Probability of a net for a fixed assignment of degrees to vertices. -/
noncomputable def mass (p : Draw V) (d : V → ℕ) (g : Net V) : ℝ :=
  ∏ x, row p (d x) (g x)

/-- Place the degree at label `i` at vertex `σ i`. -/
def assign (σ : Equiv.Perm V) (d : V → ℕ) : V → ℕ := fun x => d (σ.symm x)

/-- Conditional failure probability for the given assignment. -/
noncomputable def loss (p : Draw V) (S T : Finset V) (t : ℕ) (d : V → ℕ) : ℝ :=
  ∑ g, mass p d g * miss S T t g

/-- Hit probability, averaged over a uniform assignment of the degree list. -/
noncomputable def chance (p : Draw V) (S T : Finset V) (t : ℕ) (d : V → ℕ) : ℝ :=
  1 - (∑ σ : Equiv.Perm V, loss p S T t (assign σ d)) / Fintype.card (Equiv.Perm V)

/-- Expected fraction reached by time `t`, including the seeds. -/
noncomputable def fraction (p : Draw V) (S : Finset V) (t : ℕ) (d : V → ℕ) : ℝ :=
  (∑ x : V, chance p S {x} t d) / Fintype.card V

/-- Replace the degrees at two labels. -/
def put (d : V → ℕ) (i j : V) (a b : ℕ) : V → ℕ :=
  Function.update (Function.update d i a) j b

/-- The largest and smallest degrees differ by at most one. -/
def Balanced (d : V → ℕ) : Prop := ∀ i j, d i ≤ d j + 1

/-- All draws belong to the indicated label. -/
def pile (i : V) (m : ℕ) : V → ℕ := fun j => if j = i then m else 0

/-- The actual set reached through the specified number of steps. -/
noncomputable def reached (g : Net V) (S : Finset V) (n : ℕ) : Finset V := by
  classical
  exact univ.filter fun x => Hit g S {x} n

/-- A line makes exactly one uniform choice, including the possibility of a loop. -/
noncomputable def uniform (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] : Draw V where
  weight A := ∑ x : V, if {x} = A then (Fintype.card V : ℝ)⁻¹ else 0
  nonneg A := by
    refine sum_nonneg fun x _ => ?_
    split
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl
  total := by
    rw [sum_comm]
    simp [nsmul_eq_mul]

/-- At most one label receives a positive degree, on a nonempty vertex set. -/
def Concentrated (d : V → ℕ) : Prop := ∃ i, d = pile i (∑ x, d x)

/-- Event that the reached sets through time §n§ agree with the given history. -/
def Observed (g : Net V) (S : Finset V) (R : ℕ → Finset V) (n : ℕ) : Prop :=
  ∀ i ≤ n, reached g S i = R i

/-- The initially active vertices are the seeds. Later frontiers are set differences. -/
def frontier (R : ℕ → Finset V) : ℕ → Finset V
  | 0 => R 0
  | n + 1 => R (n + 1) \ R n

end BalancedNets
