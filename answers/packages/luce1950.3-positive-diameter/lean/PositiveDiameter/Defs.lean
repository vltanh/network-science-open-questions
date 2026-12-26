module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset
open scoped Classical

namespace PositiveDiameter

variable {V W : Type*} {n : ℕ}

inductive Walk (G : V → V → Prop) : V → V → ℕ → Prop
  | stop (x : V) : Walk G x x 0
  | next {x y z : V} {t : ℕ} (w : Walk G x y t) (e : G y z) : Walk G x z (t + 1)

/-- Every pair, including a diagonal pair, has a nonempty walk within the budget. -/
def Within (G : V → V → Prop) (n : ℕ) : Prop :=
  ∀ x y, ∃ t, 0 < t ∧ t ≤ n ∧ Walk G x y t

def Exact (G : V → V → Prop) (n : ℕ) : Prop :=
  Within G n ∧ ¬ Within G (n - 1)

def Loopless (G : V → V → Prop) : Prop := ∀ x, ¬ G x x

/-- Internal positions are nonempty. The terminal position may be the initial root. -/
structure Profile (V : Type*) (n : ℕ) where
  root : V
  terminal : V
  level : V → ℕ
  initial : level root = 0
  finalLevel : terminal ≠ root → level terminal = n
  interior : ∀ v, v ≠ root → v ≠ terminal → 0 < level v ∧ level v < n
  filled : ∀ i, 0 < i → i < n → ∃ v, level v = i

/-- The terminal is at height n when used as a target, even for a return. -/
noncomputable def Profile.target (P : Profile V n) (v : V) : ℕ :=
  if v = P.terminal then n else P.level v

def Profile.permits (P : Profile V n) (x y : V) : Prop :=
  x ≠ y ∧ P.target y ≤ P.level x + 1

def Profile.Fits (P : Profile V n) (G : V → V → Prop) : Prop :=
  ∀ x y, G x y → P.permits x y

noncomputable def Profile.diag (P : Profile V n) : ℕ :=
  if P.terminal = P.root then 1 else 0

/-- A choice of one vertex at each internal height, indexed from zero. -/
noncomputable def Profile.point (P : Profile V n) (i : ℕ) : V :=
  if h : i + 1 < n then Classical.choose (P.filled (i + 1) (Nat.succ_pos _) h)
  else P.root

noncomputable def Profile.spine (P : Profile V n) : Finset V :=
  insert P.terminal (insert P.root ((range (n - 1)).image P.point))

/-- True twins have equal closed neighborhoods in both directions. -/
def Twins (G : V → V → Prop) (x y : V) : Prop :=
  (∀ z, (x = z ∨ G x z) ↔ (y = z ∨ G y z)) ∧
  (∀ z, (x = z ∨ G z x) ↔ (y = z ∨ G z y))

def Profile.Clean (P : Profile V n) (G : V → V → Prop) (x : V) : Prop :=
  (∀ y, P.permits x y → G x y) ∧ (∀ y, P.permits y x → G y x)

/-- A projection that merges true twins and retains a digon at every merged image. -/
def Projection (G : V → V → Prop) (H : W → W → Prop) (π : V → W) : Prop :=
  Function.Surjective π ∧
  (∀ x y, G x y ↔ x ≠ y ∧ (π x = π y ∨ H (π x) (π y))) ∧
  (∀ x y, x ≠ y → π x = π y → ∃ z, H (π x) z ∧ H z (π x))

variable [Fintype V]

noncomputable def size (G : V → V → Prop) : ℕ :=
  (univ.filter fun p : V × V => G p.1 p.2).card

noncomputable def Profile.extras (P : Profile V n) : Finset V := P.spineᶜ

/-- Arcs allowed by the profile but absent in the graph. -/
noncomputable def Profile.holes (P : Profile V n) (G : V → V → Prop) : Finset (V × V) :=
  univ.filter fun p => P.permits p.1 p.2 ∧ ¬ G p.1 p.2

/-- Each extra pair with a height gap of at least two contributes once. -/
noncomputable def Profile.gaps (P : Profile V n) : Finset (V × V) :=
  (P.extras ×ˢ P.extras).filter fun p => P.level p.1 + 1 < P.level p.2

noncomputable def block (G : V → V → Prop) (x : V) : Finset V :=
  univ.filter fun y => Twins G x y

/-- Maximum size at positive diameter n and order m > n ≥ 3. -/
def upper (m n : ℕ) : ℕ :=
  m * (m - 1) - n * (n - 1) / 2 - (n - 2) * (m - n - 1)

end PositiveDiameter
