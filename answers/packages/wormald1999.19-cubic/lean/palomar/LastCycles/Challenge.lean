module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN PROCESS DEFINITIONS
namespace LateClique

variable {V : Type}

abbrev Graph (V : Type) := V → V → Prop

def emptyGraph : Graph V := fun _ _ => False

/-- Addition of an undirected edge, presented by either ordered pair. -/
def link (G : Graph V) (x y : V) : Graph V := fun v w =>
  G v w ∨ (v = x ∧ w = y) ∨ (v = y ∧ w = x)

def Simple (G : Graph V) : Prop :=
  (∀ v, ¬ G v v) ∧ (∀ v w, G v w → G w v)

def separated (G : Graph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∉ S, ¬ G x y

/-- A nontrivial cut without an edge. -/
def disconnected (G : Graph V) : Prop :=
  ∃ S : Finset V, S.Nonempty ∧ (∃ v, v ∉ S) ∧ separated G S

variable [Fintype V]

def neighbors (G : Graph V) (v : V) := univ.filter (G v)

def deg (G : Graph V) (v : V) := #(neighbors G v)

def regular (d : ℕ) (G : Graph V) : Prop := ∀ v, deg G v = d

/-- The vertices of U that still have positive deficit. -/
def active (d : ℕ) (U : Finset V) (G : Graph V) := U.filter fun v => deg G v < d

/-- Every permissible undirected edge occurs in both orientations. -/
def options (d : ℕ) (U : Finset V) (G : Graph V) :=
  ((active d U G) ×ˢ (active d U G)).filter fun p => p.1 ≠ p.2 ∧ ¬ G p.1 p.2

/-- Expectation of a payoff after t steps of the random d-process.
A stopped graph stays fixed for all remaining steps. -/
def run (d : ℕ) (f : Graph V → ℝ) : ℕ → Graph V → ℝ
  | 0, G => f G
  | t+1, G =>
    if (options d univ G).Nonempty then
      (∑ p ∈ options d univ G, run d f t (link G p.1 p.2)) / #(options d univ G)
    else run d f t G

def indicator (E : Graph V → Prop) (G : Graph V) : ℝ := if E G then 1 else 0

/-- Terminal event probability. The horizon is the maximum possible number of edges. -/
def process (d : ℕ) (E : Graph V → Prop) : ℝ :=
  run d (indicator E) (d * Fintype.card V / 2) emptyGraph

def finish (n d : ℕ) : ℝ := process (V := Fin n) d (regular d)

def joint (n d : ℕ) : ℝ :=
  process (V := Fin n) d (fun G => regular d G ∧ disconnected G)

/-- Probability of a disconnected outcome given a regular finish, when finish is positive. -/
def conditional (n d : ℕ) : ℝ := joint n d / finish n d

/-- A simple partial graph confined to U with the required degree bound. -/
structure Valid (d : ℕ) (U : Finset V) (G : Graph V) : Prop where
  simple : Simple G
  inside : ∀ x y, G x y → x ∈ U
  bound : ∀ v, deg G v ≤ d

def deficit (d : ℕ) (U : Finset V) (G : Graph V) : ℕ :=
  ∑ v ∈ U, (d - deg G v)

/-- All vertices of U are saturated while all other vertices are untouched. -/
def prepared (d : ℕ) (U : Finset V) (G : Graph V) : Prop :=
  Valid d U G ∧ deficit d U G = 0

end LateClique
-- END PROCESS DEFINITIONS

-- BEGIN EXPOSURE DEFINITIONS
namespace LateClique

variable {V : Type} [Fintype V]

/-- Probability that a Poisson variable of mean x is less than r, for x nonnegative. -/
def poisson (r : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-x) * ∑ i ∈ range r, x^i / i.factorial

def ratio (d : ℕ) (G : Graph V) : ℝ :=
  (2:ℕ)*(#(active d univ G):ℝ) / #(options d univ G)

def stepSize (d : ℕ) (G : Graph V) : ℝ :=
  ratio d G + (4:ℕ)*(ratio d G)^2

end LateClique
-- END EXPOSURE DEFINITIONS

-- BEGIN COMPONENT LAW DEFINITIONS
namespace LateClique

/-- The even exterior volumes for the fixed degree. -/
def evenOrders (d : ℕ) : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {m | Even (d*m)}

def leftSide (k m : ℕ) : Finset (Fin k ⊕ Fin m) :=
  univ.image Sum.inl

def costScale (d n : ℕ) : ℝ := n * (Real.log n)^(d-1)

end LateClique
-- END COMPONENT LAW DEFINITIONS

-- BEGIN CYCLE DEFINITIONS
namespace LastCycles

open LateClique

variable {V : Type} [Fintype V]

/-- A rooted orientation of a simple cycle, permitting chords. -/
def around (l : ℕ) (G : Graph V) (f : Fin l ↪ V) : Prop :=
  ∀ w, G (f w) (f (finRotate l w))

def roots (l : ℕ) (G : Graph V) := univ.filter (around l G)

/-- Each unoriented cycle of length at least three has two orientations per root. -/
def cycles (l : ℕ) (G : Graph V) : ℝ := (#(roots l G):ℝ) / ((2:ℕ)*l:ℕ)

/-- Stop at the first state reaching exposure S, or at the terminal graph. -/
def runTo (d : ℕ) (f : Graph V → ℝ) (S : ℝ) : ℕ → Graph V → ℝ → ℝ
  | 0, G, _ => f G
  | t+1, G, x =>
    if (options d univ G).Nonempty ∧ x < S then
      (∑ p ∈ options d univ G, runTo d f S t (link G p.1 p.2) (x + stepSize d G)) /
        #(options d univ G)
    else f G

def finalMoment (d l r n : ℕ) : ℝ :=
  run d (fun G : Graph (Fin n) => cycles l G ^ r) (d*n/2) emptyGraph

def earlyMoment (d l r n : ℕ) (S : ℝ) : ℝ :=
  runTo d (fun G : Graph (Fin n) => cycles l G ^ r) S (d*n/2) emptyGraph 0

def regularMoment (d l r n : ℕ) : ℝ :=
  run d (fun G : Graph (Fin n) => cycles l G ^ r * indicator (regular d) G)
    (d*n/2) emptyGraph / finish n d

end LastCycles
-- END CYCLE DEFINITIONS

-- BEGIN LIMIT DEFINITIONS
namespace LastCycles

open LateClique

variable {A V : Type} [Fintype A] [Fintype V]

/-- Each undirected edge is represented once. -/
def oriented (E : Finset (A × A)) : Prop :=
  ∀ p ∈ E, p.swap ∉ E

def charged (q : A → ℕ) := univ.filter fun u => 0 < q u

def raise (q : A → ℕ) (u : A) (a : A) := q a + if a = u then 1 else 0

def reserve (q : A → ℕ) (e : A × A) := raise (raise q e.1) e.2

def present (E : Finset (A × A)) (f : A ↪ V) (G : Graph V) : Prop :=
  ∀ e ∈ E, G (f e.1) (f e.2)

/-- The labels must retain capacity for q further contacts. -/
def contains (d : ℕ) (E : Finset (A × A)) (q : A → ℕ) (f : A ↪ V)
    (G : Graph V) : Prop :=
  present E f G ∧ ∀ u, deg G (f u) + q u ≤ d

abbrev Profile (A : Type) := Finset (A × A) → (A → ℕ) → ℝ → ℝ

/-- The variable x is cumulative exposure. Each birth term deletes a required edge
and reserves one contact at each endpoint. -/
def flow (d : ℕ) (R : Profile A) : Prop :=
  ∀ (E : Finset (A × A)) (q : A → ℕ),
    (R E q 0 = if E = ∅ ∧ (∀ u, q u ≤ d) then 1 else 0) ∧
    (∀ x : ℝ, 0 ≤ x →
      HasDerivAt (R E q)
        (-(#(charged q):ℝ) * R E q x +
          (∑ u ∈ charged q, R E (raise q u) x) +
          (poisson d x)⁻¹ * ∑ e ∈ E, R (E.erase e) (reserve q e) x) x) ∧
    (¬ (∀ u, q u ≤ d) → ∀ x : ℝ, R E q x = 0)

def perimeter (l : ℕ) : Finset (Fin l × Fin l) :=
  univ.image fun w => (w,finRotate l w)

def cycleRate (l : ℕ) (R : Profile (Fin l)) (x : ℝ) :=
  R (perimeter l) (fun _ => 0) x / ((2:ℕ)*l:ℕ)

/-- Each occurrence of l in the list contributes the next falling factorial factor. -/
def factorialProduct (G : Graph V) : List ℕ → ℝ
  | [] => 1
  | l :: L => (cycles l G - L.count l) * factorialProduct G L

def mixed (d n : ℕ) (L : List ℕ) :=
  run d (fun G : Graph (Fin n) => factorialProduct G L) (d*n/2) emptyGraph

def mixedRegular (d n : ℕ) (L : List ℕ) :=
  run d (fun G : Graph (Fin n) => factorialProduct G L * indicator (regular d) G)
    (d*n/2) emptyGraph / finish n d

end LastCycles
-- END LIMIT DEFINITIONS

-- BEGIN COUNT DEFINITIONS
namespace LastCycles

open LateClique

variable {V : Type} [Fintype V] {r : ℕ}

def countEvent (a : Fin r ↪ ℕ) (z : Fin r → ℕ) (G : Graph V) : Prop :=
  ∀ i, cycles (a i) G = z i

def countMass (d n : ℕ) (a : Fin r ↪ ℕ) (z : Fin r → ℕ) : ℝ :=
  run d (V:=Fin n) (indicator (countEvent a z)) (d*n/2) emptyGraph

def countMassRegular (d n : ℕ) (a : Fin r ↪ ℕ) (z : Fin r → ℕ) : ℝ :=
  run d (fun G : Graph (Fin n) => indicator (countEvent a z) G * indicator (regular d) G)
    (d*n/2) emptyGraph / finish n d

def independent (μ : ℕ → ℝ) (a : Fin r ↪ ℕ) (z : Fin r → ℕ) : ℝ :=
  ∏ i, Real.exp (-μ (a i)) * μ (a i)^(z i) / (z i).factorial

/-- Polynomially weighted variation, expressed using arbitrary finite test sets. -/
def variation (s : ℕ) (T : Finset (Fin r → ℕ)) (p q : (Fin r → ℕ) → ℝ) : ℝ :=
  ∑ z ∈ T, (1 + ∑ i, (z i:ℝ))^s * |p z - q z|

end LastCycles
-- END COUNT DEFINITIONS

open LateClique LastCycles
open scoped Classical

namespace LastCyclesChallenge

theorem boundedMoments (d l r : ℕ) (hd : 2 ≤ d) (hl : 3 ≤ l) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, finalMoment d l r n ≤ C := by sorry

theorem lateMean (d l : ℕ) (hd : 2 ≤ d) (hl : 3 ≤ l) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
      0 ≤ finalMoment d l 1 n - earlyMoment d l 1 n S ∧
        finalMoment d l 1 n - earlyMoment d l 1 n S ≤ C / (1+(S:ℝ))^(l-1) := by sorry

theorem lateMoments (d l r : ℕ) (hd : 2 ≤ d) (hl : 3 ≤ l) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ S : ℕ in Filter.atTop, ∀ᶠ n : ℕ in Filter.atTop,
      |finalMoment d l r n - earlyMoment d l r n S| ≤ ε := by sorry

theorem conditionedMoments (d l r : ℕ) (hd : 2 ≤ d) (hl : 3 ≤ l) :
    Filter.Tendsto (fun n => regularMoment d l r n - finalMoment d l r n)
      (evenOrders d) (nhds 0) := by sorry

theorem flowExists (d : ℕ) (hd : 2 ≤ d) (A : Type) [Fintype A] :
    ∃ R : Profile A, flow d R := by sorry

theorem patternLimit (d : ℕ) (hd : 2 ≤ d)
    {A : Type} [Fintype A] (R : Profile A) (hR : flow d R)
    (E : Finset (A × A)) (he : oriented E) (q : A → ℕ) (S : ℝ) (hS : 0 ≤ S) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, ∀ f : A ↪ Fin n,
      |(n:ℝ)^(#E) * runTo d (indicator (contains d E q f)) S (d*n/2) emptyGraph 0 -
        R E q S| ≤ ε := by sorry

theorem poissonMoments (d : ℕ) (hd : 2 ≤ d) :
    ∃ μ : ℕ → ℝ,
      (∀ l : ℕ, 3 ≤ l → 0 < μ l ∧ ∀ R : Profile (Fin l), flow d R →
        Filter.Tendsto (cycleRate l R) Filter.atTop (nhds (μ l))) ∧
      (∀ L : List ℕ, (∀ l ∈ L, 3 ≤ l) →
        Filter.Tendsto (fun n => mixed d n L) Filter.atTop (nhds (L.map μ).prod) ∧
        Filter.Tendsto (fun n => mixedRegular d n L) (evenOrders d) (nhds (L.map μ).prod)) := by sorry

theorem poissonLaw (d : ℕ) (hd : 2 ≤ d) :
    ∃ μ : ℕ → ℝ,
      (∀ l : ℕ, 3 ≤ l → 0 < μ l ∧ ∀ R : Profile (Fin l), flow d R →
        Filter.Tendsto (cycleRate l R) Filter.atTop (nhds (μ l))) ∧
      ∀ (r : ℕ) (a : Fin r ↪ ℕ), (∀ i, 3 ≤ a i) → ∀ s : ℕ, ∀ ε : ℝ, 0 < ε →
        (∀ᶠ n in Filter.atTop, ∀ T, variation s T (countMass d n a) (independent μ a) ≤ ε) ∧
        (∀ᶠ n in evenOrders d, ∀ T,
          variation s T (countMassRegular d n a) (independent μ a) ≤ ε) := by sorry

theorem boundaryMean (d l : ℕ) (hd : 2 ≤ d) (hl : 3 ≤ l) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ S : ℝ, Real.log n / 2 ≤ S →
      0 ≤ finalMoment d l 1 n - earlyMoment d l 1 n S ∧
        finalMoment d l 1 n - earlyMoment d l 1 n S ≤
          C * (Real.log (Real.log n)^l + max 0 (Real.log n - S)) / Real.log n^l := by sorry

theorem catalanTail (d l : ℕ) (hd : 2 ≤ d) (hl : 3 ≤ l) :
    ∃ μ : ℝ, 0 < μ ∧
      Filter.Tendsto (finalMoment d l 1) Filter.atTop (nhds μ) ∧
      Filter.Tendsto (regularMoment d l 1) (evenOrders d) (nhds μ) ∧
      ∀ R : Profile (Fin l), flow d R →
        (∀ x : ℝ, 0 ≤ x → Filter.Tendsto (fun n => earlyMoment d l 1 n x)
          Filter.atTop (nhds (cycleRate l R x))) ∧
        Filter.Tendsto (fun x : ℝ => x^l * deriv (cycleRate l R) x) Filter.atTop
          (nhds (((d:ℝ)-1)^l * catalan (l-1) / 2)) ∧
        Filter.Tendsto (fun x : ℝ => x^(l-1) * (μ - cycleRate l R x)) Filter.atTop
          (nhds (((d:ℝ)-1)^l * catalan (l-1) / (2*((l:ℝ)-1)))) := by sorry

end LastCyclesChallenge
