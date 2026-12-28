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

/-!
# Concordance on ordered object tuples

A partition compares distinct endpoints by the first distinguishing anchor.
The raw product, conditional laws and fixed-margin null involve all panels.
-/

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

open TupleAgreement

namespace TupleAgreementChallenge

theorem triple {X A : Type} (u : X → A) (p : Panel X 1) :
    vote u p = (if u (anchor p 0) = u (left p) then 1 else 0) -
      (if u (anchor p 0) = u (right p) then 1 else 0) := by sorry

theorem counts {X A B : Type} [Fintype X] (m : ℕ) (u : X → A) (v : X → B) :
    raw m u v = (#(outcome m u v 1) : ℚ) - #(outcome m u v (-1)) ∧
    #(window m u v .joint) = #(outcome m u v 1) + #(outcome m u v (-1)) := by sorry

theorem conditional {X A B : Type} [Fintype X] (m : ℕ) (u : X → A) (v : X → B) (w : Mode)
    (h : (window m u v w).Nonempty) :
    let W := window m u v w
    index m u v w = (#(W ∩ outcome m u v 1) : ℚ) / #W -
      (#(W ∩ outcome m u v (-1)) : ℚ) / #W ∧
    -1 ≤ index m u v w ∧ index m u v w ≤ 1 := by sorry

theorem centered {X A B : Type} [Fintype X] (m : ℕ) (u : X → A) (v : X → B) :
    ∑ π : Equiv.Perm X, raw m u (v ∘ π) = 0 := by sorry

theorem chance {X A B : Type} [Fintype X] (m : ℕ) (u : X → A) (v : X → B)
    {w : Mode} (hw : w ≠ .joint) :
    ∑ π : Equiv.Perm X, index m u (v ∘ π) w = 0 := by sorry

theorem singletonLaw {X : Type} [Fintype X] {m : ℕ} (hm : 1 ≤ m)
    (hn : m + 2 ≤ Fintype.card X) (s t : X) :
    (window m (exception s) (exception t) .joint).Nonempty ∧
      index m (exception s) (exception t) .joint = if s = t then 1 else -1 := by sorry

theorem bias {X : Type} [Fintype X] {m : ℕ} (hm : 1 ≤ m)
    (hn : m + 2 ≤ Fintype.card X) (s : X) :
    (∑ t : X, index m (exception s) (exception t) .joint) / Fintype.card X =
      2 / (Fintype.card X : ℚ) - 1 := by sorry

theorem detects {X A : Type} [Fintype X] {m : ℕ} (hm : 1 ≤ m)
    (hn : m + 2 ≤ Fintype.card X) (u : X → A) (s t : X) :
    (∃ p : Panel X m, left p = s ∧ right p = t ∧ vote u p = 1) ↔ mate u s ∧ u s ≠ u t := by sorry

theorem extremum {X A B : Type} [Fintype X] {m : ℕ} (hm : 1 ≤ m)
    (hn : m + 2 ≤ Fintype.card X) {u : X → A} {v : X → B} (hu : proper u) (hv : proper v)
    {σ : ℚ} (hσ : σ = 1 ∨ σ = -1) :
    index m u v .larger = σ ↔ ∀ p : Panel X m, vote u p = σ * vote v p := by sorry

theorem identity {X A B : Type} [Fintype X] {m : ℕ} (hm : 1 ≤ m)
    (hn : m + 2 ≤ Fintype.card X) {u : X → A} {v : X → B} (hu : proper u) (hv : proper v) :
    index m u v .larger = 1 ↔ same u v := by sorry

theorem opposite {X A B : Type} [Fintype X] {m : ℕ} (hm : 1 ≤ m)
    (hn : m + 2 ≤ Fintype.card X) {u : X → A} {v : X → B} (hu : proper u) (hv : proper v) :
    index m u v .larger = -1 ↔
      ∃ S : Finset X, oneBlock u S ∧ oneBlock v Sᶜ ∧ #S ≤ m ∧ #Sᶜ ≤ m := by sorry

theorem kernel {X A I : Type} [Fintype X] [Fintype I] {m : ℕ} (hm : 1 ≤ m)
    (hn : m + 2 ≤ Fintype.card X) (u : I → X → A) (h : ∀ i, proper (u i)) (w : I → ℚ) :
    0 ≤ ∑ i : I, ∑ j : I, w i * w j * index m (u i) (u j) .larger := by sorry

theorem blockLaw {X B : Type} [Fintype X] {m : ℕ} (hm : 1 ≤ m)
    (hn : m + 2 ≤ Fintype.card X) {v : X → B} {S : Finset X} (hv : oneBlock v S)
    (hr : 2 ≤ #S) (hr' : #S < Fintype.card X) (s : X) :
    (window m (exception s) v .joint).Nonempty ∧
      index m (exception s) v .joint = if s ∈ S then -1 else 1 := by sorry

theorem blockBias {X B : Type} [Fintype X] {m : ℕ} (hm : 1 ≤ m)
    (hn : m + 2 ≤ Fintype.card X) {v : X → B} {S : Finset X} (hv : oneBlock v S)
    (hr : 2 ≤ #S) (hr' : #S < Fintype.card X) :
    (∑ s : X, index m (exception s) v .joint) / Fintype.card X =
      1 - 2 * (#S:ℚ) / (Fintype.card X : ℚ) := by sorry

theorem meanSupport {X A B : Type} [Fintype X] (m : ℕ) (u : X → A) (v : X → B) :
    (Fintype.card (Panel X m):ℚ) *
        (∑ π : Equiv.Perm X, (#(window m u (v ∘ π) .joint):ℚ)) =
      (Fintype.card (Equiv.Perm X):ℚ) * #(active m u) * #(active m v) := by sorry

theorem biasBound {X A B : Type} [Fintype X] {m : ℕ} (hm : 1 ≤ m)
    (hn : m + 2 ≤ Fintype.card X) {u : X → A} {v : X → B} (hu : proper u) (hv : proper v) :
    let H := (univ : Finset (Equiv.Perm X)).filter fun π : Equiv.Perm X => (window m u (v ∘ π) .joint).Nonempty
    let μ := (∑ π ∈ H, index m u (v ∘ π) .joint) / (#H:ℚ)
    let t := (↑(max #(active m u) #(active m v)):ℚ) / Fintype.card (Panel X m)
    H.Nonempty ∧ t - 1 ≤ μ ∧ μ ≤ 1 - t := by sorry

end TupleAgreementChallenge
