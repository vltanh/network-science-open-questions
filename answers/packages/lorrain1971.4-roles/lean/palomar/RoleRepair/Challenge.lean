module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace RoleRepair

/-- A finite incidence tensor and partial multiplication table, possibly noisy. -/
structure Table (V M : Type) where
  tie : M × V × V → Bool
  op : M × M → Option M

variable {V M : Type}

/-- Lorrain and White's category laws, including the domain of definition. -/
structure Laws (X : Table V M) : Prop where
  occurs : ∀ m, ∃ x y, X.tie (m,x,y) = true
  definedAt : ∀ m n, X.op (m,n) ≠ none ↔
    ∃ x y z, X.tie (m,x,y) = true ∧ X.tie (n,y,z) = true
  chain : ∀ m n p x y z, X.op (m,n) = some p →
    X.tie (m,x,y) = true → X.tie (n,y,z) = true → X.tie (p,x,z) = true
  assoc : ∀ m n p x y z u, X.tie (m,x,y) = true → X.tie (n,y,z) = true →
    X.tie (p,z,u) = true →
    (X.op (m,n)).bind (fun h => X.op (h,p)) = (X.op (n,p)).bind (fun h => X.op (m,h))

/-- The incidence of an actor with another actor under a named relation. -/
def side (d : Bool) (x : V) (i : M × V) : M × V × V :=
  if d then (i.1,x,i.2) else (i.1,i.2,x)

/-- The raw table entry with one operand fixed. -/
def slot (d : Bool) (m i : M) : M × M := if d then (m,i) else (i,m)

def lift (R : M → M → Prop) : Option M → Option M → Prop
  | some x, some y => R x y
  | none, none => True
  | _, _ => False

def people (X : Table V M) (x y : V) :=
  ∀ d i, X.tie (side d x i) = X.tie (side d y i)

def stage (X : Table V M) : ℕ → M → M → Prop
  | 0, m, n => ∀ i, X.tie (m,i) = X.tie (n,i)
  | k+1, m, n => stage X k m n ∧
      ∀ d i, lift (stage X k) (X.op (slot d m i)) (X.op (slot d n i))

def roles (X : Table V M) (m n : M) := ∀ k, stage X k m n

/-- A lossless partition pair on a repaired table. -/
structure Compatible (X : Table V M) (P : V → V → Prop) (R : M → M → Prop) : Prop where
  actor : Equivalence P
  role : Equivalence R
  link : ∀ {m n x y u v}, R m n → P x y → P u v → X.tie (m,x,u) = X.tie (n,y,v)
  comp : ∀ {m n i j}, R m n → R i j → lift R (X.op (m,i)) (X.op (n,j))

def finer {I : Type} (P R : I → I → Prop) := ∀ ⦃x y⦄, P x y → R x y

/-- A surjective quotient retaining incidence and reflecting definedness. -/
structure Projects {A B : Type} (X : Table V M) (Y : Table A B) (f : V → A)
    (g : M → B) : Prop where
  actors : Function.Surjective f
  labels : Function.Surjective g
  link : ∀ m x y, X.tie (m,x,y) = Y.tie (g m,f x,f y)
  comp : ∀ m n, (X.op (m,n)).map g = Y.op (g m,g n)

def bad {I A : Type} [Fintype I] (r : A → A → Prop) (a b : I → A) :=
  univ.filter (fun i => ¬ r (a i) (b i))

def block {I : Type} [Fintype I] (r : I → I → Prop) (x : I) :=
  univ.filter (r x)

variable [Fintype V] [Fintype M]

/-- Charge all differing bits and all product errors visible after identifying labels. -/
def dist (X D : Table V M) (R : M → M → Prop) :=
  (bad Eq X.tie D.tie).card + (bad (lift R) X.op D.op).card

def actorsAt (D : Table V M) (t : ℕ) (x y : V) :=
  ∀ d, (bad Eq (D.tie ∘ side d x) (D.tie ∘ side d y)).card ≤ t

def labelsAt (D : Table V M) (t : ℕ) : ℕ → M → M → Prop
  | 0, m, n => (bad Eq (fun i => D.tie (m,i)) (fun i => D.tie (n,i))).card ≤ t
  | k+1, m, n => labelsAt D t k m n ∧ ∀ d,
      (bad (lift (labelsAt D t k)) (D.op ∘ slot d m) (D.op ∘ slot d n)).card ≤ t

def sizes (X : Table V M) (b c : ℕ) :=
  (∀ x, b ≤ (block (people X) x).card) ∧ (∀ m, c ≤ (block (roles X) m).card)

/-- Either supports already distinguish the roles or contexts have enough witnesses. -/
def margin (X : Table V M) (t b c : ℕ) :=
  sizes X b c ∧ 2*t < b*b ∧ 2*t < b*c ∧ 2*t < c*c ∧
    (2*t < c ∨ finer (stage X 0) (roles X))

end RoleRepair
-- END SHARED DEFINITIONS

open RoleRepair
open scoped Classical

namespace RoleRepairChallenge

theorem category {V M A B : Type} {X : Table V M} {Y : Table A B}
    {f : V → A} {g : M → B} (h : Projects X Y f g) (l : Laws X) : Laws Y := by sorry

theorem canonical {V M : Type} (X : Table V M) :
    Compatible X (people X) (roles X) ∧
      ∀ P R, Compatible X P R → finer P (people X) ∧ finer R (roles X) := by sorry

theorem penalty {V M : Type} [Fintype V] [Fintype M] (X C D : Table V M)
    {R : M → M → Prop} (hr : Equivalence R) :
    dist X D R ≤ dist C D Eq + dist X C R := by sorry

theorem sound {V M : Type} [Fintype V] [Fintype M] (X D : Table V M)
    {P : V → V → Prop} {R : M → M → Prop} {t : ℕ}
    (h : Compatible X P R) (e : dist X D R ≤ t) :
    finer P (actorsAt D t) ∧ ∀ k, finer R (labelsAt D t k) := by sorry

theorem decoder {V M : Type} [Fintype V] [Fintype M] (X D : Table V M)
    {t b c : ℕ} (g : margin X t b c) (e : dist X D (roles X) ≤ t) :
    actorsAt D t = people X ∧
      (∀ k, labelsAt D t k = stage X k) ∧
      (fun m n => ∀ k, labelsAt D t k m n) = roles X := by sorry

theorem refine {V M : Type} [Fintype V] [Fintype M] (X D Y : Table V M)
    {t b c : ℕ} {P : V → V → Prop} {R : M → M → Prop}
    (g : margin X t b c) (e : dist X D (roles X) ≤ t)
    (h : Compatible Y P R) (j : dist Y D R ≤ t) :
    finer P (people X) ∧ finer R (roles X) := by sorry

theorem agreement {V M : Type} [Fintype V] [Fintype M] (X D Y : Table V M)
    {t b c : ℕ} (g : margin X t b c) (e : dist X D (roles X) ≤ t)
    (h : Compatible Y (people X) (roles X)) (j : dist Y D (roles X) ≤ t) :
    X.tie = Y.tie ∧ ∀ m n, lift (roles X) (X.op (m,n)) (Y.op (m,n)) := by sorry

theorem quotient {V M A B : Type} {X : Table V M} {f : V → A} {g : M → B}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : Compatible X (fun x y => f x = f y) (fun m n => g m = g n)) (l : Laws X) :
    ∃ Y, Projects X Y f g ∧ Laws Y := by sorry

end RoleRepairChallenge
