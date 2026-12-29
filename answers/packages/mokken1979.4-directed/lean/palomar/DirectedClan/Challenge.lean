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

open DirectedClan
open scoped Classical

namespace DirectedClanChallenge

theorem ordinary {V : Type} {G : V → V → Prop} {S : Set V} {n : ℕ}
    (hn : 0 < n) (hs : S.Nonempty) :
    (Clan G S n n ↔ Clique G S n ∧ Inside G S n) ∧
    (Clan G S n n ↔ Clique G S n ∧ Club G S n) := by sorry

theorem minimum {V : Type} {G : V → V → Prop} {S : Set V} {m n a D : ℕ}
    (h : Profile G S m n a D) :
    ∃ f : Core D → V, Function.Injective f ∧ ∀ i, f i ∈ S := by sorry

theorem ceiling {V : Type} {G : V → V → Prop} {S : Set V} {m n a D : ℕ}
    (h : Profile G S m n a D) : Admissible m n a D := by sorry

theorem distances {D a : ℕ} (ha : a = D ∨ 2 ≤ a)
    (x y : Core D) (t : ℕ) :
    (Near (@Arc D a) (Base D a) (.inl x) (.inl y) t ↔ cyclic x y ≤ t) ∧
    (Near (@Arc D a) Set.univ (.inl x) (.inl y) t ↔ min a (cyclic x y) ≤ t) := by sorry

theorem outside {D a : ℕ} (p : Port D a) (i : Fin (a-1)) :
    ∃ x y : Core D, ∀ t,
      (Near Arc Set.univ (.inl x) (.inr (p,i)) t → a + (i.val+1) ≤ t) ∧
      (Near Arc Set.univ (.inr (p,i)) (.inl y) t → a + (a-1-i.val) ≤ t) := by sorry

theorem terminals {D a m : ℕ} {U : Set (Label D a)}
    (hs : Base D a ⊆ U) (hi : Inside Arc U m)
    (p : Port D a) (hp : Used U p) :
    (∃ i : Fin (a-1), i.val = 0 ∧ Sum.inr (p,i) ∈ U) ∧
      ∃ j : Fin (a-1), j.val+2 = a ∧ Sum.inr (p,j) ∈ U := by sorry

theorem cluster {D a m : ℕ} {U : Set (Label D a)}
    (hs : Base D a ⊆ U) (hi : Inside Arc U m)
    (ht : m+3 ≤ 3*a) (hd : m+2 ≤ D+a)
    (p : Port D a) (hp : Used U p) :
    ∀ q, Used U q → cyclic q.val.2 p.val.1 + a ≤ D := by sorry

theorem barrier {D a m : ℕ} {U : Set (Label D a)}
    (hs : Base D a ⊆ U) (hi : Inside Arc U m)
    (ht : m+3 ≤ 3*a) (hd : m+2 ≤ D+a) :
    U ⊆ Base D a := by sorry

theorem realization {m n a D : ℕ} (h : Admissible m n a D) :
    Profile Arc (Base D a) m n a D := by sorry

theorem classification (m n a D : ℕ) :
    Possible m n a D ↔ Admissible m n a D := by sorry

theorem equalBound {n a D : ℕ} (h : Possible n n a D) :
    D - a ≤ (n-1)/3 := by sorry

theorem equalSharp {n : ℕ} (hn : 0 < n) :
    Possible n n (n - (n-1)/3) n := by sorry

end DirectedClanChallenge
