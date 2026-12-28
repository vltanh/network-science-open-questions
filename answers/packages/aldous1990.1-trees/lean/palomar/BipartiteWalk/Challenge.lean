module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A code for the complete bipartite discovery process

Two marks convert a pair of tree words into the labelled updates of Algorithm 4.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace BipartiteWalk

variable {V : Type}

/-- The last vertex before crossing into the covered set, with a self-loop at each root. -/
inductive Gate (s : Finset V) (p : V → V) : V → V → Prop
  | stop {v : V} (h : p v ∈ s) : Gate s p v v
  | next {v u : V} (h : p v ∉ s) (tail : Gate s p (p v) u) : Gate s p v u

/-- A residual forest oriented into the covered set. -/
def Forest (c : V → Bool) (s : Finset V) (p : V → V) : Prop :=
  (∀ v ∈ s, p v = v) ∧ (∀ v ∉ s, c (p v) = !c v) ∧ ∀ v, ∃ u, Gate s p v u

def gate (s : Finset V) (p : V → V) (v : V) : V :=
  if h : ∃ u, Gate s p v u then h.choose else v

def owner (s : Finset V) (p : V → V) (v : V) : V := p (gate s p v)

/-- The mark whose path to a root determines the next edge. -/
def tip (c : V → Bool) (s : Finset V) (p : V → V) (a b : V) : V :=
  if c (owner s p b) = c a then b else a

def Mark (c : V → Bool) (s : Finset V) (p : V → V) (x a b : V) : Prop :=
  c a = c x ∧ c b = !c x ∧ c (owner s p a) = c a ∧ owner s p (tip c s p a b) = x

def Ready (c : V → Bool) (s : Finset V) (p : V → V) (a b : V) : Prop :=
  c b = !c a ∧ c (owner s p a) = c a ∧ (a ∉ s ∨ c (owner s p b) = c a)

inductive Mode | direct | via | same
  deriving DecidableEq

abbrev Step (V : Type) := Mode × V × V
abbrev State (V : Type) := (V → V) × V × V
abbrev Ticket (V : Type) := State V × V × V
abbrev Marks (V : Type) := (V × V) × V × V
abbrev Packet (V : Type) := Mode × Marks V

variable [LinearOrder V]

def inside (c : V → Bool) (s : Finset V) (t : Bool) : Finset V := s.filter fun v ↦ c v = t

def shade (c : V → Bool) (x : V) : Mode → Bool
  | .direct | .via => c x
  | .same => !c x

def parents (c : V → Bool) (s : Finset V) (x : V) : Mode → Finset V
  | .direct => {x}
  | .via => inside c s (c x)
  | .same => inside c s (!c x)

/-- Supply one fresh pair outside the covered rectangle. -/
def prepare (c : V → Bool) (s : Finset V) (p : V → V) (x : V) (w : Marks V) : Packet V :=
  let ((a,b),u,v) := w
  if Ready c s p a b then (.direct, w)
  else if b ∈ s ∧ c (owner s p u) = c x then
    if Ready c s p u v then (.via, (u,v), b,x)
    else (.same, (v,u), b,x)
  else (.same, (b,u), v,x)

def restore (s : Finset V) (x : V) (w : Packet V) : Marks V :=
  let (k,(a,b),u,_) := w
  match k with
  | .direct => w.2
  | .via => ((x,u), a,b)
  | .same => if b ∈ s ∧ u ∈ s then ((x,u), b,a) else ((x,a), b,u)

def close (p : V → V) (y : V) : V → V := Function.update p y y

/-- Discover the child on the selected path. Its marks are presented in the new orientation. -/
def advance (c : V → Bool) (s : Finset V) (x : V) (t : Ticket V) : Step V × Ticket V :=
  let ((p,a,b),d) := t
  let (k,(u,v),w) := prepare c s p x ((a,b),d)
  let y := gate s p (tip c s p u v)
  ((k,p y,y),(close p y,v,u),w)

def back (s : Finset V) (x : V) (o : Step V × Ticket V) : Ticket V :=
  let ((k,z,y),(q,v,u),w) := o
  let (ab,d) := restore s x (k,(u,v),w)
  ((Function.update q y z,ab),d)

variable [Fintype V]

def side (c : V → Bool) (t : Bool) : Finset V := inside c univ t

def degree (c : V → Bool) (x : V) : ℕ := #(side c (!c x))

def draw (c : V → Bool) (s : Finset V) (x : V) : Finset (V × V) :=
  ((side c (c x)) ×ˢ (side c (!c x))) \ (inside c s (c x) ×ˢ inside c s (!c x))

def spare (c : V → Bool) (s : Finset V) (x : V) : Mode → Finset (V × V)
  | .direct => draw c s x
  | .via => inside c s (!c x) ×ˢ {x}
  | .same => side c (!c x) ×ˢ {x}

def decorated (c : V → Bool) (s : Finset V) (x : V) : Finset (State V) :=
  univ.filter fun ⟨p,a,b⟩ ↦ Forest c s p ∧ Mark c s p x a b

def inputs (c : V → Bool) (s : Finset V) (x : V) : Finset (Ticket V) :=
  decorated c s x ×ˢ draw c s x

def moves (c : V → Bool) (s : Finset V) (x : V) : Finset (Step V) :=
  ({Mode.direct,.via,.same} : Finset Mode).biUnion fun k ↦
    (parents c s x k ×ˢ inside c sᶜ (!(shade c x k))).image fun t ↦ (k,t)

def targets (c : V → Bool) (s : Finset V) (x : V) (e : Step V) : Finset (Ticket V) :=
  decorated c (insert e.2.2 s) e.2.2 ×ˢ spare c s x e.1

def outputs (c : V → Bool) (s : Finset V) (x : V) : Finset (Step V × Ticket V) :=
  (moves c s x).biUnion fun e ↦ (targets c s x e).image fun t ↦ (e,t)

/-- The least nonroot with no remaining children. -/
def leaf (r : V) (p : V → V) (s : Finset V) : V :=
  if h : (s \ s.image p).Nonempty then (s \ s.image p).min' h else r

/-- Two leaf-deletion words. The first has a final fixed letter, the root. -/
def peel (c : V → Bool) (r : V) (p : V → V) : ℕ → Finset V → List V × List V
  | 0, _ => ([],[])
  | n+1, s =>
    let v := leaf r p s
    let w := peel c r p n (s.erase v)
    if c v = c r then (w.1, p v :: w.2)
    else (p v :: w.1, w.2)

def encode (c : V → Bool) (r : V) (p : V → V) : List V × List V :=
  peel c r p #(univ.erase r) (univ.erase r)

def strings (A : Finset V) : ℕ → Finset (List V)
  | 0 => {[]}
  | n+1 => (A ×ˢ strings A n).image fun t ↦ t.1 :: t.2

def words (c : V → Bool) (r : V) : Finset (List V × List V) :=
  (((strings (side c (c r)) (degree c r - 1)).image fun l ↦ l ++ [r]) ×ˢ
    strings (side c (!c r)) (#(side c (c r)) - 1))

def trees (c : V → Bool) (r : V) : Finset (V → V) :=
  univ.filter fun p ↦ Forest c {r} p

/-- Legal discoveries ending at a specified marked continuation. -/
def Legal (c : V → Bool) (s : Finset V) (x : V) : List (Step V) → State V → Prop
  | [], f => f ∈ decorated c s x
  | e :: l, f => e ∈ moves c s x ∧ Legal c (insert e.2.2 s) e.2.2 l f

def slots (c : V → Bool) (s : Finset V) (x : V) : List (Step V) → ℕ
  | [] => 1
  | e :: l => #(spare c s x e.1) * slots c (insert e.2.2 s) e.2.2 l

def rebuild : List (Step V) → (V → V) → V → V
  | [], p => p
  | e :: l, p => Function.update (rebuild l p) e.2.2 e.2.1

/-- Count all input tickets following a transcript, with an initial weight per state. -/
def flow (c : V → Bool) (s : Finset V) (x : V) (w : State V → ℕ) :
    List (Step V) → State V → ℕ
  | [], f => w f
  | e :: l, f =>
    flow c (insert e.2.2 s) e.2.2
      (fun g ↦ ∑ t ∈ (inputs c s x).filter
        (fun t ↦ (advance c s x t).1 = e ∧ (advance c s x t).2.1 = g), w t.1) l f

end BipartiteWalk

open BipartiteWalk

namespace BipartiteWalkChallenge

theorem transport {V : Type} [LinearOrder V] [Fintype V] {c : V → Bool}
    {s : Finset V} {x : V} (hx : x ∈ s) :
    Set.BijOn (advance c s x) ↑(inputs c s x) ↑(outputs c s x) ∧
    Set.InvOn (back s x) (advance c s x) ↑(inputs c s x) ↑(outputs c s x) ∧
    ∀ t ∈ inputs c s x, let o := advance c s x t
      t.1.1 o.1.2.2 = o.1.2.1 ∧ o.2.1.1 = close t.1.1 o.1.2.2 := by sorry

theorem multiplicity {V : Type} [LinearOrder V] [Fintype V] {c : V → Bool}
    {s : Finset V} {x : V} (hx : x ∈ s)
    {e : Step V} (he : e ∈ moves c s x) {f : State V}
    (hf : f ∈ decorated c (insert e.2.2 s) e.2.2) :
    #((inputs c s x).filter fun t ↦
      let o := advance c s x t
      o.1 = e ∧ o.2.1 = f) = #(spare c s x e.1) := by sorry

theorem mass {V : Type} [LinearOrder V] [Fintype V] {c : V → Bool}
    {s : Finset V} {x : V} (hx : x ∈ s) :
    let m := #(side c (c x))
    let n := degree c x
    let i := #(inside c s (c x))
    let j := #(inside c s (!c x))
    let D := m * n - i * j
    let w := fun k : Mode ↦ ∑ e ∈ moves c s x, if e.1 = k then #(spare c s x k) else 0
    #(draw c s x) = D ∧ w .direct = (n - j) * D ∧ w .via = i * j * (n - j) ∧
      w .same = j * n * (m - i) ∧ (∑ e ∈ moves c s x, #(spare c s x e.1)) = n * D := by sorry

theorem completion {V : Type} [LinearOrder V] [Fintype V] {c : V → Bool}
    {s : Finset V} {x : V} (hc : ∀ b, (side c b).Nonempty)
    (hx : x ∈ s) :
    #(decorated c s x) = degree c x * ∏ y ∈ sᶜ, degree c y := by sorry

theorem exactKernel {V : Type} [LinearOrder V] [Fintype V] {c : V → Bool}
    {s : Finset V} {x : V} (hc : ∀ b, (side c b).Nonempty)
    (hx : x ∈ s) {e : Step V} (he : e ∈ moves c s x) :
    let W := ∏ y ∈ sᶜ, degree c y
    0 < W ∧ 0 < #(draw c s x) ∧ #(inputs c s x) = W * degree c x * #(draw c s x) ∧
    #(decorated c (insert e.2.2 s) e.2.2) = W ∧
    #((inputs c s x).filter fun t ↦ (advance c s x t).1 = e) = W * #(spare c s x e.1) := by sorry

theorem endpoints {V : Type} [LinearOrder V] [Fintype V] {c : V → Bool} (r : V) :
    decorated c {r} r = trees c r ×ˢ (side c (c r) ×ˢ side c (!c r)) ∧
    decorated c univ r = {id} ×ˢ ({r} ×ˢ side c (!c r)) := by sorry

theorem enumeration {V : Type} [LinearOrder V] [Fintype V] {c : V → Bool}
    (hc : ∀ b, (side c b).Nonempty) (r : V) :
    Set.BijOn (encode c r) ↑(trees c r) ↑(words c r) ∧
      #(trees c r) = #(side c (c r)) ^ (degree c r - 1) * degree c r ^ (#(side c (c r)) - 1) := by sorry

theorem firstStep (m n i j a b d : ℚ) (hn : 0 < n) (h : i*j < m*n) :
    let D := m*n - i*j
    (n*a = n-j ∧ m*n*b = i*j*(a+b) ∧ m*n*d = j*(m-i) + i*j*d) ↔
    (a = (n-j)*D/(n*D) ∧ b = i*j*(n-j)/(n*D) ∧ d = j*n*(m-i)/(n*D) ∧ a+b+d = 1) := by sorry

theorem transcript {V : Type} [LinearOrder V] [Fintype V] {c : V → Bool}
    {s : Finset V} {x : V} (hx : x ∈ s)
    {l : List (Step V)} {f : State V} (h : Legal c s x l f) (w : (V → V) → ℕ) :
    flow c s x (fun g ↦ w g.1) l f = slots c s x l * w (rebuild l f.1) := by sorry

end BipartiteWalkChallenge
