module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TupleAgreement

variable {X A B : Type} {m : ℕ}

/-- A panel has two endpoints and an ordered list of m anchors, all distinct. -/
abbrev Panel (X : Type) (m : ℕ) := Option (Option (Fin m)) ↪ X

def left (p : Panel X m) := p none
def right (p : Panel X m) := p (some none)
def anchor (p : Panel X m) (i : Fin m) := p (some (some i))
def anchors (p : Panel X m) := List.ofFn (anchor p)

/-- The first anchor to distinguish the endpoints supplies the comparison. -/
def scan (u : X → A) (s t : X) : List X → ℚ
  | [] => 0
  | r :: rs =>
    if u r = u s ∧ u r ≠ u t then 1
    else if u r = u t ∧ u r ≠ u s then -1
    else scan u s t rs

def vote (u : X → A) (p : Panel X m) := scan u (left p) (right p) (anchors p)

def signed (u : X → A) (v : X → B) (p : Panel X m) := vote u p * vote v p

def same (u : X → A) (v : X → B) := ∀ s t, u s = u t ↔ v s = v t

def mate (u : X → A) (s : X) := ∃ r, r ≠ s ∧ u r = u s

def proper (u : X → A) := ∃ s t, mate u s ∧ u s ≠ u t

/-- All objects outside S are singletons. -/
def oneBlock (u : X → A) (S : Finset X) :=
  ∀ s t, u s = u t ↔ s = t ∨ (s ∈ S ∧ t ∈ S)

def exception (s : X) (t : X) := decide (t = s)

inductive Mode
  | all
  | first
  | second
  | joint
  | larger
  deriving DecidableEq

variable [Fintype X]

def active (m : ℕ) (u : X → A) : Finset (Panel X m) :=
  univ.filter fun p => vote u p ≠ 0

def outcome (m : ℕ) (u : X → A) (v : X → B) (r : ℚ) : Finset (Panel X m) :=
  univ.filter fun p => signed u v p = r

def raw (m : ℕ) (u : X → A) (v : X → B) : ℚ :=
  ∑ p : Panel X m, signed u v p

/-- The support on which to condition a uniform panel. -/
def window (m : ℕ) (u : X → A) (v : X → B) : Mode → Finset (Panel X m)
  | .all => univ
  | .first => active m u
  | .second => active m v
  | .joint => active m u ∩ active m v
  | .larger => if #(active m u) < #(active m v) then active m v else active m u

/-- Use a nonempty window for the probability interpretation. -/
def index (m : ℕ) (u : X → A) (v : X → B) (w : Mode) : ℚ :=
  raw m u v / #(window m u v w)

end TupleAgreement
