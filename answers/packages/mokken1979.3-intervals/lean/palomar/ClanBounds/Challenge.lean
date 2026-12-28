module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Max

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace ClanBounds

variable {V : Type}

/-- Walks of at most the given length, with waiting steps permitted. -/
def Near (G : SimpleGraph V) (S : Set V) (x y : V) : ℕ → Prop
  | 0 => x ∈ S ∧ x = y
  | k+1 => x ∈ S ∧ ∃ z, (x = z ∨ G.Adj x z) ∧ Near G S z y k

def Ambient (G : SimpleGraph V) (S : Set V) (n : ℕ) :=
  ∀ x ∈ S, ∀ y ∈ S, Near G Set.univ x y n

def Inside (G : SimpleGraph V) (S : Set V) (m : ℕ) :=
  ∀ x ∈ S, ∀ y ∈ S, Near G S x y m

def Clan (G : SimpleGraph V) (S : Set V) (m n : ℕ) :=
  0 < n ∧ n ≤ m ∧ S.Nonempty ∧ Ambient G S n ∧ Inside G S m ∧
    (∀ U, S ⊆ U → Ambient G U n → U ⊆ S) ∧
    (∀ U, S ⊆ U → Inside G U m → U ⊆ S)

def Boundary (G : SimpleGraph V) (S : Set V) :=
  ∃ x ∈ S, ∃ y ∉ S, G.Adj x y

def Feasible (m n : ℕ) :=
  ∃ V : Type, Finite V ∧ ∃ (G : SimpleGraph V) (S : Set V), Clan G S m n ∧ Boundary G S

abbrev Word (m : ℕ) := Fin m → Fin 5

abbrev Pair (m : ℕ) := Word m × Word m

abbrev Label (m n : ℕ) := Word m ⊕ (Pair m × Fin (n-1))

variable {m n : ℕ}

def Base (m n : ℕ) : Set (Label m n) := Set.range Sum.inl

def Link (a : Word m) (p : Pair m) (i : Fin (n-1)) :=
  (i.val = 0 ∧ a = p.1) ∨ (i.val + 2 = n ∧ a = p.2)

def Edge : Label m n → Label m n → Prop
  | .inl a, .inl b => hammingDist a b = 1
  | .inl a, .inr (p,i) => Link a p i
  | .inr (p,i), .inl a => Link a p i
  | .inr (p,i), .inr (q,j) => p = q ∧ (i.val+1 = j.val ∨ j.val+1 = i.val)

def host (m n : ℕ) : SimpleGraph (Label m n) where
  Adj := Edge
  symm := ⟨by
    rintro (a | ⟨p,i⟩) (b | ⟨q,j⟩) h
    · exact (hammingDist_comm b a).trans h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (a | ⟨p,i⟩) h
    · simp [Edge] at h
    · simp [Edge] at h⟩

def Full (U : Set (Label m n)) (p : Pair m) :=
  ∀ i, Sum.inr (p,i) ∈ U

def gap (p : Pair m) (a : Word m) :=
  min (hammingDist p.1 a) (hammingDist p.2 a)

end ClanBounds
-- END SHARED DEFINITIONS

open ClanBounds
open scoped Classical

namespace ClanBoundsChallenge

theorem tight {V : Type} {G : SimpleGraph V} {S : Set V} {m n : ℕ}
    (h : Clan G S m n) (b : Boundary G S) :
    ¬ Ambient G S (n-1) ∧ ¬ Inside G S (m-1) := by sorry

theorem closed {V : Type} {G : SimpleGraph V} {S : Set V} {m n : ℕ}
    (hn : 0 < n) (hm : n ≤ m) (hs : S.Nonempty) (hb : ¬ Boundary G S) :
    Clan G S m n ↔ Inside G S n := by sorry

theorem ceiling {V : Type} {G : SimpleGraph V} {S : Set V} {m n : ℕ}
    (h : Clan G S m n) (b : Boundary G S) (hgap : n < m) :
    m + 2 ≤ 2*n := by sorry

theorem antipode {m : ℕ} (a b c d : Word m) :
    ∃ w : Word m, hammingDist w a = m ∧ hammingDist w b = m ∧
      hammingDist w c = m ∧ hammingDist w d = m := by sorry

theorem ground {m n : ℕ} (hn : 2 ≤ n) (hm : n ≤ m) :
    Inside (host m n) (Base m n) m ∧ Ambient (host m n) (Base m n) n ∧
      ∀ U, Base m n ⊆ U → Ambient (host m n) U n → U ⊆ Base m n := by sorry

theorem middle {m n : ℕ} {U : Set (Label m n)} {p q : Pair m}
    (hn : 2 ≤ n) (hu : m + 2 ≤ 2*n) (hi : Inside (host m n) U m)
    (hp : Full U p) (hq : Full U q) :
    min (gap p q.1) (gap p q.2) < n := by sorry

theorem barrier {m n : ℕ} (hn : 2 ≤ n) (hm : n ≤ m) (hu : m + 2 ≤ 2*n)
    (U : Set (Label m n)) (hs : Base m n ⊆ U) (hi : Inside (host m n) U m) :
    U ⊆ Base m n := by sorry

theorem construction {m n : ℕ} (hn : 2 ≤ n) (hm : n ≤ m) (hu : m + 2 ≤ 2*n) :
    Clan (host m n) (Base m n) m n ∧ Boundary (host m n) (Base m n) := by sorry

theorem spectrum (m n : ℕ) :
    Feasible m n ↔ 0 < n ∧ n ≤ m ∧ (m = n ∨ m + 2 ≤ 2*n) := by sorry

end ClanBoundsChallenge
