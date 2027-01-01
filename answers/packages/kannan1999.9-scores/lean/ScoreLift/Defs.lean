module

public import Mathlib.Data.Fin.Tuple.Sort

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Vandermonde

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Nat.Size
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
open Finset
open scoped Classical BigOperators
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace ScoreLift

abbrev Arcs (V : Type) := V → V → Bool

def Tournament {V : Type} (F : Arcs V) : Prop :=
  (∀ x, F x x = false) ∧ (∀ x y, x ≠ y → F y x = !(F x y))

def wins {V : Type} [Fintype V] (F : Arcs V) (x : V) : ℕ :=
  ∑ y, (F x y).toNat

abbrev Fiber {V : Type} [Fintype V] (s : V → ℕ) :=
  {F : Arcs V // Tournament F ∧ wins F = s}

def stable {V G : Type} (τ : G → V → V) (F : Arcs V) : Prop :=
  ∀ g x y, F (τ g x) (τ g y) = F x y

abbrev Fixed {V G : Type} [Fintype V] (s : V → ℕ) (τ : G → V → V) :=
  {F : Fiber s // stable τ F.val}

def half (n : ℕ) := (n-1)/2

abbrev Cyclic (n : ℕ) [NeZero n] :=
  {D : Fin n → Bool // D 0 = false ∧ ∀ d, d ≠ 0 → D (-d) = !(D d)}

def regular (n : ℕ) : Fin n → ℕ := fun _ => half n

def orderWins (m : ℕ) : Arcs (Fin m) := fun i j => decide (j < i)

variable {m l p : ℕ}

abbrev Sheet (m l : ℕ) := Fin m → Fin l → Bool

def rows (X : Sheet m l) (i : Fin m) := ∑ j, (X i j).toNat

def cols (X : Sheet m l) (j : Fin l) := ∑ i, (X i j).toNat

abbrev Tables (r : Fin m → ℕ) (c : Fin l → ℕ) :=
  {X : Sheet m l // rows X = r ∧ cols X = c}

abbrev Players (m l p : ℕ) := Fin m ⊕ (Fin l × Fin p)

def query (p : ℕ) (r : Fin m → ℕ) (c : Fin l → ℕ) : Players m l p → ℕ
  | .inl i => i.val + p * r i
  | .inr (j,_) => half p + p * half l + (m - c j)

variable [NeZero p]

def rotate (m : ℕ) (g : Fin l → Fin p) : Players m l p → Players m l p
  | .inl i => .inl i
  | .inr (j,a) => .inr (j,a + g j)

def build (R : Arcs (Fin m)) (C : Arcs (Fin l)) (X : Sheet m l)
    (D : Fin l → Cyclic p) : Arcs (Players m l p)
  | .inl i, .inl k => R i k
  | .inl i, .inr (j,_) => X i j
  | .inr (j,_), .inl i => !(X i j)
  | .inr (j,a), .inr (k,b) => if j = k then (D j).val (b-a) else C j k

end ScoreLift

namespace ScoreLift

/-- One delimiter per entry followed by the unary magnitude. -/
def unaryLength (xs : List ℕ) : ℕ := xs.length + xs.sum

def balanced (r c : List ℕ) : Bool :=
  r.all (fun x => decide (x ≤ c.length)) && c.all (fun y => decide (y ≤ r.length)) &&
    (r.sum == c.sum)

def primeLimit (m n : ℕ) : ℕ := 32 * (m+n+2 + m*n + 2)^2

def primeList (m n : ℕ) : List ℕ :=
  (List.range (primeLimit m n + 1)).filter (fun p => decide (m+n+2 < p ∧ p.Prime))

def chosen (r c : List ℕ) : List ℕ :=
  if balanced r c && !r.isEmpty && !c.isEmpty then primeList r.length c.length else []

/-- Row labels followed by column labels in block order. -/
def asList {m l p : ℕ} (s : Players m l p → ℕ) : List ℕ :=
  let e : Players m l p ≃ Fin (m+l*p) :=
    (Equiv.sumCongr (Equiv.refl (Fin m)) finProdFinEquiv).trans finSumFinEquiv
  List.ofFn (s ∘ e.symm)

def scoresAt (k : ℕ) (r c : List ℕ) (p : ℕ) : List ℕ :=
  let b := (p^k-c.length)/2
  let z := p^k-c.length-b
  asList (query p (fun i => r.get i + b)
    (Fin.append (Fin.append c.get (fun _ : Fin b => r.length)) (fun _ : Fin z => 0)))

def batch (k : ℕ) (r c : List ℕ) : List (List ℕ) :=
  (chosen r c).map (scoresAt k r c)

/-- The inverse base includes the power of two and the complementary modulus. -/
def inverseBase (k M p : ℕ) : ℕ :=
  ((M / p % p) * Nat.powMod 2 (half (p^(k+1))) p) % p

def contribution (k M p a : ℕ) : ℕ :=
  (M / p) * Nat.powMod (inverseBase k M p) (p-2) p * (a % p)

def crtTerms (k : ℕ) (P answers : List ℕ) : List ℕ :=
  List.zipWith (contribution k P.prod) P answers

/-- The answers correspond to the score lists in batch order. -/
def decode (k : ℕ) (r c answers : List ℕ) : ℕ :=
  if balanced r c then
    if r.isEmpty || c.isEmpty then 1 else
      let P := chosen r c
      (crtTerms k P answers).sum % P.prod
  else 0

def queryCount (s : List ℕ) := Nat.card (Fiber s.get)

def band (s : List ℕ) (E : ℝ) : Prop :=
  ∀ i, |(s.get i : ℝ) - ((s.length:ℝ)-1)/2| ≤ E

/-- The sets have the same positive size and their scores differ by m. -/
def symmetricGroups (m : ℕ) (s : List ℕ) (E : ℝ) : Prop :=
  ∃ L H : Finset (Fin s.length), Disjoint L H ∧ 0 < #L ∧ #L = #H ∧
    ((#(L ∪ H)ᶜ : ℕ) : ℝ) ≤ E ∧
    (∀ i ∈ L, 2*s.get i + 1 + m = s.length) ∧ (∀ i ∈ H, 2*s.get i + 1 = s.length + m)

def promised (m : ℕ) (s : List ℕ) (E : ℝ) : Prop :=
  Nonempty (Fiber s.get) ∧ band s E ∧ symmetricGroups m s E ∧
    ∀ (F : Fiber s.get) (i j : Fin s.length),
      Relation.ReflTransGen (fun x y => F.val x y = true) i j

/-- Decreasing content, padded with all the zeros in the labelled input. -/
def content (s : List ℕ) : List ℕ :=
  List.ofFn (s.get ∘ Tuple.sortDesc s.get)

/-- Schur polynomial of staircase shape in n variables by the alternant formula.
Both determinants have their columns in increasing exponent order. -/
def stairSchur (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  let X := (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℤ)
  Classical.epsilon fun P => (Matrix.vandermonde (fun i => X i ^ 2)).det =
    (Matrix.vandermonde X).det * P

def kostka (s : List ℕ) : ℕ :=
  ((stairSchur s.length).coeff (Finsupp.equivFunOnFinite.symm s.get)).toNat

end ScoreLift
-- END SHARED DEFINITIONS
