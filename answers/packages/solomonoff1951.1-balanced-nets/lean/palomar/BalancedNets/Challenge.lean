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

open BalancedNets

namespace BalancedNetsChallenge

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem mass_sum (p : Draw V) (d : V → ℕ) : ∑ g, mass p d g = 1 := by sorry

theorem uniform_full (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    (uniform V).Full := by sorry

theorem uniform_cap [Nonempty V] (U : Finset V) :
    cap (uniform V) U = (U.card : ℝ) / Fintype.card V := by sorry

theorem fraction_eq (p : Draw V) (S : Finset V) (t : ℕ) (d : V → ℕ) :
    fraction p S t d =
      (∑ σ, ∑ g, mass p (assign σ d) g * (reached g S t).card) /
        ((Fintype.card (Equiv.Perm V) : ℝ) * Fintype.card V) := by sorry

omit [DecidableEq V] in
theorem reach_final (g : Net V) (S T : Finset V) (t : ℕ) :
    Hit g S T t → Hit g S T (Fintype.card V - 1) := by sorry

theorem frontier_law (p : Draw V) (d : V → ℕ) (S : Finset V) (R : ℕ → Finset V) (n : ℕ) (J : Finset V) :
    (∑ g, mass p d g * bit (Observed g S R n ∧ reached g S (n + 1) \ reached g S n = J)) =
      (∑ g, mass p d g * bit (Observed g S R n)) *
        ∑ K ∈ J.powerset, (-1 : ℝ) ^ K.card *
          cap p (R n ∪ (J \ K)) ^ (∑ x ∈ frontier R n, d x) := by sorry

theorem uniform_transition [Nonempty V] (d : V → ℕ) (S : Finset V) (R : ℕ → Finset V) (n k : ℕ) :
    (∑ g, mass (uniform V) d g *
      bit (Observed g S R n ∧ (reached g S (n + 1)).card = (R n).card + k)) =
      (∑ g, mass (uniform V) d g * bit (Observed g S R n)) *
        ((Fintype.card V - (R n).card).choose k : ℝ) *
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          ((-1 : ℝ) ^ i * ((((R n).card + (k - i) : ℕ) : ℝ) / Fintype.card V) ^
            (∑ x ∈ frontier R n, d x)) := by sorry

theorem constant_fraction [Nonempty V] (r : ℕ) (S : Finset V) (n : ℕ) :
    fraction (uniform V) S n (fun _ => r) =
      (∑ k ∈ Finset.range (Fintype.card V + 1), (k : ℝ) *
        ∑ g, mass (uniform V) (fun _ => r) g * bit ((reached g S n).card = k)) /
      Fintype.card V := by sorry

theorem hit_transfer (p : Draw V) (S T : Finset V) (t : ℕ)
    (d : V → ℕ) (i j : V) (hij : i ≠ j) (a b : ℕ) (hab : b ≤ a) :
    chance p S T t (put d i j (a + 1) b) ≤
      chance p S T t (put d i j a (b + 1)) := by sorry

theorem transfer_bound (p : Draw V) (S T : Finset V) (hst : Disjoint S T) (t : ℕ) (htime : 0 < t)
    (d : V → ℕ) (i j : V) (hij : i ≠ j) (a b : ℕ) (hab : b ≤ a) :
    let q := cap p Tᶜ
    let m := ∑ x, put d i j 0 0 x
    (S.card : ℝ) * T.card * q ^ (m + b) * (1 - q) * (1 - q ^ (a - b)) ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
        (chance p S T t (put d i j a (b + 1)) - chance p S T t (put d i j (a + 1) b)) := by sorry

theorem hit_transfer_strict (p : Draw V) (S T : Finset V) (hs : S.Nonempty) (ht : T.Nonempty)
    (hst : Disjoint S T) (hq : 0 < cap p Tᶜ) (hq' : cap p Tᶜ < 1)
    (t : ℕ) (htime : 0 < t) (d : V → ℕ) (i j : V)
    (hij : i ≠ j) (a b : ℕ) (hab : b < a) :
    chance p S T t (put d i j (a + 1) b) <
      chance p S T t (put d i j a (b + 1)) := by sorry

theorem exterior_chance (p : Draw V) (z : V) (t : ℕ) (ht : 0 < t) (d : V → ℕ) :
    (Fintype.card V : ℝ) * (1 - chance p {z}ᶜ {z} t d) =
      ∑ i, cap p {z}ᶜ ^ ((∑ x, d x) - d i) := by sorry

theorem transfer_exact (p : Draw V) (z : V) (t : ℕ) (ht : 0 < t) (d : V → ℕ)
    (i j : V) (hij : i ≠ j) (a b : ℕ) (hab : b ≤ a) :
    let q := cap p {z}ᶜ
    let m := ∑ x, put d i j 0 0 x
    (Fintype.card V : ℝ) * (chance p {z}ᶜ {z} t (put d i j a (b + 1)) -
        chance p {z}ᶜ {z} t (put d i j (a + 1) b)) =
      q ^ (m + b) * (1 - q) * (1 - q ^ (a - b)) := by sorry

theorem balanced_exists (V : Type*) [Fintype V] [Nonempty V] (m : ℕ) :
    ∃ c : V → ℕ, Balanced c ∧ ∑ i, c i = m := by sorry

theorem hit_extrema (p : Draw V) (S T : Finset V) (t : ℕ)
    (d c : V → ℕ) (i : V) (hc : Balanced c) (hm : ∑ x, d x = ∑ x, c x) :
    chance p S T t (pile i (∑ x, d x)) ≤ chance p S T t d ∧
      chance p S T t d ≤ chance p S T t c := by sorry

theorem fraction_extrema (p : Draw V) (S : Finset V) (t : ℕ)
    (d c : V → ℕ) (i : V) (hc : Balanced c) (hm : ∑ x, d x = ∑ x, c x) :
    fraction p S t (pile i (∑ x, d x)) ≤ fraction p S t d ∧
      fraction p S t d ≤ fraction p S t c := by sorry

theorem hit_endpoints (p : Draw V) (S T : Finset V) (hs : S.Nonempty) (ht : T.Nonempty)
    (hst : Disjoint S T) (hq : 0 < cap p Tᶜ) (hq' : cap p Tᶜ < 1)
    (t : ℕ) (htime : 0 < t) (d c : V → ℕ) (i : V)
    (hc : Balanced c) (hm : ∑ x, d x = ∑ x, c x) :
    (chance p S T t d = chance p S T t (pile i (∑ x, d x)) ↔ Concentrated d) ∧
    (chance p S T t d = chance p S T t c ↔ Balanced d) := by sorry

theorem fraction_endpoints (p : Draw V) (S : Finset V) (hs : S.Nonempty) (x : V) (hx : x ∉ S)
    (hq : 0 < cap p {x}ᶜ) (hq' : cap p {x}ᶜ < 1) (t : ℕ) (htime : 0 < t)
    (d c : V → ℕ) (i : V) (hc : Balanced c) (hm : ∑ v, d v = ∑ v, c v) :
    (fraction p S t d = fraction p S t (pile i (∑ v, d v)) ↔ Concentrated d) ∧
    (fraction p S t d = fraction p S t c ↔ Balanced d) := by sorry

theorem fraction_transfer_interior (p : Draw V) (S : Finset V) (hs : S.Nonempty) (x : V)
    (hx : x ∉ S) (hq : 0 < cap p {x}ᶜ) (hq' : cap p {x}ᶜ < 1)
    (t : ℕ) (htime : 0 < t) (d : V → ℕ) (i j : V)
    (hij : i ≠ j) (a b : ℕ) (hab : b < a) :
    fraction p S t (put d i j (a + 1) b) <
      fraction p S t (put d i j a (b + 1)) := by sorry

theorem fraction_transfer_strict (p : Draw V) (hp : p.Full) (S : Finset V)
    (hs : S.Nonempty) (hproper : S ≠ Finset.univ) (t : ℕ) (htime : 0 < t)
    (d : V → ℕ) (i j : V) (hij : i ≠ j) (a b : ℕ) (hab : b < a) :
    fraction p S t (put d i j (a + 1) b) <
      fraction p S t (put d i j a (b + 1)) := by sorry

theorem concentrated_chance (p : Draw V) (S T : Finset V) (hst : Disjoint S T) (t : ℕ)
    (ht : 0 < t) (i : V) (m : ℕ) :
    (Fintype.card V : ℝ) * chance p S T t (pile i m) =
      (S.card : ℝ) * (1 - cap p Tᶜ ^ m) := by sorry

theorem uniform_minimum [Nonempty V] (S : Finset V) (t : ℕ)
    (ht : 0 < t) (i : V) (m : ℕ) :
    let N := (Fintype.card V : ℝ)
    let s := (S.card : ℝ)
    N ^ 2 * fraction (uniform V) S t (pile i m) =
      s * (N + (N - s) * (1 - ((N - 1) / N) ^ m)) := by sorry

end BalancedNetsChallenge
