module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.BigOperators.Option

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

namespace PositiveDiameter

variable {V : Type*}

/-- The new point is a true twin of x. -/
def clone (G : V → V → Prop) (x : V) : Option V → Option V → Prop
  | none, none => False
  | none, some v => x = v ∨ G x v
  | some u, none => u = x ∨ G u x
  | some u, some v => G u v

variable [Fintype V]

/-- Total degree with a formal loop counted twice. -/
noncomputable def closedDegree (G : V → V → Prop) (x : V) : ℕ :=
  (∑ y, if x = y ∨ G x y then 1 else 0) +
  (∑ y, if y = x ∨ G y x then 1 else 0)

noncomputable def without (G : V → V → Prop) (x : V) : ℕ :=
  (((univ.erase x) ×ˢ (univ.erase x)).filter fun p => G p.1 p.2).card

end PositiveDiameter

open PositiveDiameter

namespace PositiveDiameterChallenge

universe u

section
variable {V W : Type*} {G : V → V → Prop} {H : W → W → Prop} {π : V → W}
  {n d c : ℕ} {x y z : V} {P : Profile V n}

theorem exact_iff (hn : 2 ≤ n) (hl : Loopless G) :
    Exact G n ↔ Within G n ∧ ∃ P : Profile V n, P.Fits G := by sorry

theorem completion (P : Profile V n) (hn : 3 ≤ n) : Exact P.permits n := by sorry

theorem clean_class (hn : 3 ≤ n) (hf : P.Fits G)
    (hi : 0 < P.level x ∧ P.level x < n) (hc : P.Clean G x) :
    Twins G x y ↔ P.level y = P.level x ∧ P.Clean G y := by sorry

theorem within_projection (hn : 2 ≤ n) (hl : Loopless H) (hp : Projection G H π) :
    Within G n ↔ Within H n := by sorry

theorem exact_projection (hn : 3 ≤ n) (hl : Loopless H) (hp : Projection G H π) :
    Exact G n ↔ Exact H n := by sorry

theorem twin_projection (hp : Projection G H π) :
    Twins G x y ↔ Twins H (π x) (π y) := by sorry

theorem clone_projection (hl : Loopless G) (ht : ∃ y, G x y ∧ G y x) :
    Projection (clone G x) G (fun v => v.getD x) := by sorry

variable [Fintype V]

theorem order (P : Profile V n) (hn : 1 ≤ n) :
    Fintype.card V + P.diag = n + 1 + P.extras.card := by sorry

theorem accounting (hn : 2 ≤ n) (hf : P.Fits G) :
    size G + (P.holes G).card + n * (n - 1) / 2 +
      (n - 2) * P.extras.card + P.gaps.card =
      Fintype.card V * (Fintype.card V - 1) + P.diag := by sorry

theorem deficit (hn : 3 ≤ n) (hm : n < Fintype.card V) (hf : P.Fits G) :
    upper (Fintype.card V) n =
      size G + (P.holes G).card + P.gaps.card + (n - 3) * P.diag := by sorry

theorem maximum_bound (hn : 3 ≤ n) (hm : n < Fintype.card V) (hl : Loopless G)
    (h : Exact G n) : size G ≤ upper (Fintype.card V) n := by sorry

theorem maximum_iff (hn : 3 ≤ n) (hm : n < Fintype.card V) (hf : P.Fits G) :
    size G = upper (Fintype.card V) n ↔
      P.holes G = ∅ ∧ P.gaps = ∅ ∧ (n = 3 ∨ P.terminal ≠ P.root) := by sorry

theorem completed_size (P : Profile V n) (hn : 3 ≤ n) (hm : n < Fintype.card V) :
    size P.permits = upper (Fintype.card V) n ↔
      P.gaps = ∅ ∧ (n = 3 ∨ P.terminal ≠ P.root) := by sorry

theorem block_incidence (P : Profile V n) (G : V → V → Prop) (x : V) :
    ((block G x).filter fun y => ¬ P.Clean G y).card ≤ (P.holes G).card := by sorry

theorem large_block (hn : 3 ≤ n) (hf : P.Fits G)
    (hx : (P.holes G).card + 2 ≤ (block G x).card) :
    (0 < P.level x ∧ P.level x < n) ∧ P.Clean G x ∧
      ∀ y, y ∈ block G x ↔ P.level y = P.level x ∧ P.Clean G y := by sorry

theorem localized (hn : 3 ≤ n) (hf : P.Fits G)
    (hx : (P.holes G).card + P.gaps.card + 2 ≤ (block G x).card) (hy : y ∈ P.extras) :
    P.level x ≤ P.level y + 1 ∧ P.level y ≤ P.level x + 1 := by sorry

theorem at_most_two (hn : 3 ≤ n) (hf : P.Fits G)
    (hx : (P.holes G).card + P.gaps.card + 2 ≤ (block G x).card)
    (hy : (P.holes G).card + P.gaps.card + 2 ≤ (block G y).card)
    (hz : (P.holes G).card + P.gaps.card + 2 ≤ (block G z).card) :
    Twins G x y ∨ Twins G x z ∨ Twins G y z := by sorry

theorem distinguish (hn : 3 ≤ n) (hf : P.Fits G)
    (hx : (P.holes G).card + 2 ≤ (block G x).card)
    (hy : (P.holes G).card + 2 ≤ (block G y).card)
    (hl : P.level x < P.level y) :
    (∀ v, x = v ∨ G x v → y = v ∨ G y v) ∧
      ∃ v, (y = v ∨ G y v) ∧ ¬ (x = v ∨ G x v) := by sorry

theorem capped_order (hn : 3 ≤ n) (hf : P.Fits G) (hc : 1 ≤ c)
    (hcap : ∀ x, (block G x).card ≤ c) :
    Fintype.card V + P.diag + 1 ≤ n + 2 * c + 2 * (P.holes G).card + P.gaps.card := by sorry

theorem core_bound (hn : 3 ≤ n) (hm : n < Fintype.card V) (hl : Loopless G)
    (h : Exact G n) (hd : size G + d = upper (Fintype.card V) n)
    (hcap : ∀ x, (block G x).card ≤ d + 2) : Fintype.card V ≤ n + 4 * d + 3 := by sorry

theorem clone_size (G : V → V → Prop) (x : V) :
    size (clone G x) = size G + closedDegree G x := by sorry

theorem without_size (hl : Loopless G) (x : V) :
    without G x + closedDegree G x = size G + 2 := by sorry

theorem growth (hn : 3 ≤ n) (hm : n < Fintype.card V) (hl : Loopless G)
    (h : Exact G n) (hd : size G + d = upper (Fintype.card V) n)
    (hx : d + 2 ≤ (block G x).card) :
    Loopless (clone G x) ∧ Exact (clone G x) n ∧
      size (clone G x) + d = upper (Fintype.card (Option V)) n := by sorry

theorem reduction (hn : 3 ≤ n) (hm : n < Fintype.card V) (hl : Loopless G)
    (h : Exact G n) (hd : size G + d = upper (Fintype.card V) n)
    (hx : d + 3 ≤ (block G x).card) :
    Exact (fun u v : {v // v ≠ x} => G u.val v.val) n ∧
    n < Fintype.card V - 1 ∧
    size (fun u v : {v // v ≠ x} => G u.val v.val) + d = upper (Fintype.card V - 1) n := by sorry

variable [Fintype W]

theorem expansion (hn : 3 ≤ n) (hl : Loopless G) (hh : Loopless H)
    (hm : n < Fintype.card W) (h : Exact H n) (hd : size H + d = upper (Fintype.card W) n)
    (hp : Projection G H π)
    (hc : ∀ x y, x ≠ y → π x = π y → d + 2 ≤ (block H (π x)).card) :
    Exact G n ∧ size G + d = upper (Fintype.card V) n := by sorry

variable {U : Type*} [Fintype U] {K : U → U → Prop} {σ : V → U}

omit [Fintype V] in
theorem unique_core (hl : Loopless H) (hk : Loopless K)
    (hp : Projection G H π) (hs : Projection G K σ)
    (hc : ∀ v, (block H (π v)).card = (block K (σ v)).card) :
    ∃ e : W ≃ U, ∀ a b, H a b ↔ K (e a) (e b) := by sorry

end

variable {n d : ℕ}

theorem classification {V : Type u} [Fintype V] {G : V → V → Prop} (hn : 3 ≤ n)
    (hm : n < Fintype.card V) (hl : Loopless G) :
    Exact G n ∧ size G + d = upper (Fintype.card V) n ↔
    ∃ (W : Type u) (_ : Fintype W) (H : W → W → Prop) (π : V → W),
      Projection G H π ∧ Loopless H ∧ Exact H n ∧
      n < Fintype.card W ∧ Fintype.card W ≤ n + 4*d + 3 ∧
      size H + d = upper (Fintype.card W) n ∧
      ∀ v, (block H (π v)).card = min (d + 2) (block G v).card := by sorry

end PositiveDiameterChallenge
