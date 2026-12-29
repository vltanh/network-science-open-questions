module

public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Max

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace DirectedClan

variable {V : Type}

/-- Walks of at most the given length, with waiting steps permitted. -/
def Near (G : V → V → Prop) (S : Set V) (x y : V) : ℕ → Prop
  | 0 => x ∈ S ∧ x = y
  | k+1 => x ∈ S ∧ ∃ z, (x = z ∨ G x z) ∧ Near G S z y k

def Ambient (G : V → V → Prop) (S : Set V) (n : ℕ) :=
  ∀ x ∈ S, ∀ y ∈ S, Near G Set.univ x y n

def Inside (G : V → V → Prop) (S : Set V) (m : ℕ) :=
  ∀ x ∈ S, ∀ y ∈ S, Near G S x y m

def Clique (G : V → V → Prop) (S : Set V) (n : ℕ) :=
  Ambient G S n ∧ ∀ U, S ⊆ U → Ambient G U n → U ⊆ S

def Club (G : V → V → Prop) (S : Set V) (n : ℕ) :=
  Inside G S n ∧ ∀ U, S ⊆ U → Inside G U n → U ⊆ S

def Clan (G : V → V → Prop) (S : Set V) (m n : ℕ) :=
  0 < n ∧ n ≤ m ∧ S.Nonempty ∧ Ambient G S n ∧ Inside G S m ∧
    (∀ U, S ⊆ U → Ambient G U n → U ⊆ S) ∧
    (∀ U, S ⊆ U → Inside G U m → U ⊆ S)

def Profile (G : V → V → Prop) (S : Set V) (m n a D : ℕ) :=
  Clan G S m n ∧ Ambient G S a ∧ Inside G S D ∧
  (∀ t, Ambient G S t → a ≤ t) ∧ (∀ t, Inside G S t → D ≤ t)

def Possible (m n a D : ℕ) :=
  ∃ V : Type, Finite V ∧ ∃ (G : V → V → Prop) (S : Set V),
    (∀ v, ¬ G v v) ∧ Profile G S m n a D

def Admissible (m n a D : ℕ) :=
  0 < n ∧ n ≤ m ∧ a ≤ n ∧ D ≤ m ∧ a ≤ D ∧
    (a < D → 2 ≤ a ∧ 2*n < 3*a ∧ m+2 ≤ D+a ∧ m+3 ≤ 3*a)

abbrev Core (D : ℕ) := Fin (D+1)

variable {D a : ℕ}

def cyclic (x y : Core D) :=
  if x.val ≤ y.val then y.val - x.val else D+1+y.val-x.val

def prevV (x : Core D) : Core D :=
  if x.val = 0 then ⟨D,by omega⟩ else ⟨x.val-1,by omega⟩

def nextV (x : Core D) : Core D :=
  if h : x.val < D then ⟨x.val+1,by omega⟩ else ⟨0,by omega⟩

abbrev Port (D a : ℕ) := {p : Core D × Core D // a < cyclic p.1 p.2}

abbrev Label (D a : ℕ) := Core D ⊕ (Port D a × Fin (a-1))

def Base (D a : ℕ) : Set (Label D a) := Set.range Sum.inl

def Arc : Label D a → Label D a → Prop
  | .inl x, .inl y => cyclic x y = 1
  | .inl x, .inr (p,i) => x = p.val.1 ∧ i.val = 0
  | .inr (p,i), .inl y => p.val.2 = y ∧ i.val+2 = a
  | .inr (p,i), .inr (q,j) => p = q ∧ i.val+1 = j.val

def Used (U : Set (Label D a)) (p : Port D a) :=
  ∃ i, Sum.inr (p,i) ∈ U

def Cap (U : Set (Label D a)) (w : Core D) (b : ℕ) :=
  ∀ p, Used U p → b ≤ a + cyclic p.val.2 w

end DirectedClan
-- END SHARED DEFINITIONS
