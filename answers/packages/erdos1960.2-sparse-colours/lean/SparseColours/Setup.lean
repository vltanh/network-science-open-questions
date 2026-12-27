module

public import SparseColours.Definitions
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi

/-! Ordinary colouring and observations on finite paths of uniform ordered pairs. -/

@[expose] public section

namespace SparseColours

open scoped BigOperators Classical

noncomputable section

variable {V : Type*} [Fintype V]

/-- A uniform ordered edge, excluding the diagonal. -/
abbrev Pair (V : Type*) [Fintype V] := ↥(Finset.univ : Finset V).offDiag

def incident (v : V) (e : Pair V) : Bool := decide (v = e.val.1 ∨ v = e.val.2)

variable (q : ℕ) [NeZero q]

/-- Monochromatic occurrences counted with multiplicity. -/
def cost (x : Multiset (Pair V)) (c : V → Fin q) : ℕ :=
  (x.map (fun e => if c e.val.1 = c e.val.2 then 1 else 0)).sum

def opt (x : Multiset (Pair V)) : ℕ :=
  (Finset.univ.image (cost q x)).min' (Finset.univ_nonempty.image _)

def fatal (x : Multiset (Pair V)) (e : Pair V) : Prop :=
  opt q x < opt q (e ::ₘ x)

def active (x : Multiset (Pair V)) : Finset V :=
  Finset.univ.filter (fun v => ∃ e : Pair V, incident v e = true ∧ fatal q x e)

def fraction (x : Multiset (Pair V)) : ℝ :=
  ((active q x).card : ℝ) / Fintype.card V

def stage (r : ℕ) (x : Multiset (Pair V)) : ℝ :=
  if opt q x < r then 0 else if opt q x = r then fraction q x else 1

def feasible (r : ℕ) (x : Multiset (Pair V)) : ℝ :=
  if opt q x ≤ r then 1 else 0

def charged (r : ℕ) (x : Multiset (Pair V)) (e : Pair V) : ℝ :=
  if opt q x = r ∧ fatal q x e then 1 else 0

def activity (r : ℕ) (x : Multiset (Pair V)) : ℝ :=
  stage q r x * feasible q r x

variable {A E : Type*} [Fintype A]

def variance (f : A → ℝ) : ℝ := avg (fun a => f a ^ 2) - avg f ^ 2

/-- Prefix states including the starting multiset. -/
def history : {n : ℕ} → Multiset E → (Fin n → E) → Fin (n+1) → Multiset E
  | 0, x, _ => fun _ => x
  | _n+1, x, ω => Fin.cons x (history (ω 0 ::ₘ x) (Fin.tail ω))

/-- Sum of a state observable over every prefix in the finite horizon. -/
def total {n : ℕ} (F : Multiset E → ℝ) (x : Multiset E) (ω : Fin n → E) : ℝ :=
  ∑ i, F (history x ω i)

/-- Subsets of [0,M) of size l+r+1 with the element of rank l+1 at m. -/
def rankSets (M m l r : ℕ) : Finset (Finset ℕ) :=
  ((Finset.range M).powersetCard (l+r+1)).filter (fun s => m ∈ s ∧
    (s ∩ Finset.range m).card = l)


end

end SparseColours
