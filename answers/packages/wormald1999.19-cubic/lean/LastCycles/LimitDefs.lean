module

public import LastCycles.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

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
