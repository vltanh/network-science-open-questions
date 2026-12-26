module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

open Finset Relation

namespace Permeability

variable {V : Type*}

def addRoutes (R H : V → V → Prop) (x y : V) := R x y ∨ H x y

inductive Reaches (R : V → V → Prop) (x : V) : ℕ → V → Prop
  | here : Reaches R x 0 x
  | step {k u v} : Reaches R x k u → R u v → Reaches R x (k+1) v

def Hits (R : V → V → Prop) (x : V) (r : V → ℕ) (n : ℕ) : Prop :=
  ∃ y, ReflTransGen R x y ∧ r y = n

def Wet (R : V → V → Prop) (x : V) := {y | ReflTransGen R x y}

def MetricFrom (R : V → V → Prop) (x : V) (r : V → ℕ) : Prop :=
  r x = 0 ∧ (∀ u v, R u v → r v ≤ r u + 1) ∧ ∀ y, Reaches R x (r y) y

/-- A change is confined to the farthest layer of a cell.
A cell containing the observer off its base is left untouched. -/
structure Fringe (x : V) (root : V → V) (r : V → ℕ)
    (R H : V → V → Prop) : Prop where
  crossing : ∀ u v, R u v → root u ≠ root v → u = root u ∧ v = root v
  local_edge : ∀ u v, H u v → root u = root v
  external : ∀ u v, H u v → root x ≠ root u ∨ x = root x
  terminal : ∀ u v, H u v → ∀ t, root t = root u → r t ≤ r u

/-- Values on integer levels of a tree oriented towards an end. -/
abbrev Pattern := ℤ → Bool

def bit (s : Pattern) (i : ℤ) : ℤ := if s i then 1 else 0

def shell (s : Pattern) (k : ℕ) : ℤ :=
  if k = 0 then bit s 0 else
    2^k * bit s k + bit s (-(k : ℤ)) +
      ∑ j ∈ range k, (2 : ℤ)^(k-1-j) * bit s (k-1-2*(j : ℤ))

def Agrees (s t : Pattern) (k : ℕ) : Prop :=
  ∀ i : ℤ, -(k : ℤ) ≤ i → i ≤ k → s i = t i

/-- Walk counts indexed from the earliest coefficient on which the decorations differ. -/
def response (B F : ℕ → ℤ) (s : Pattern) (n : ℕ) :=
  B n + ∑ k ∈ range (n/2+1), shell s k * F (n-2*k)

/-- A binary pendant tree of depth three, with a terminal cycle. -/
def cellEdges (b : Bool) : List (ℕ × ℕ) :=
  [(0,1),(1,2),(1,3),(2,4),(2,5),(3,6),(3,7)] ++
    if b then [(4,5),(5,6),(6,7),(7,4)] else [(4,6),(6,5),(5,7),(7,4)]

def next (b : Bool) (u : ℕ) :=
  (cellEdges b).filterMap fun (x,y) ↦
    if x = u then some y else if y = u then some x else none

/-- Count walks by extending to a neighbor outside the visited list. -/
def paths (b : Bool) (u : ℕ) (seen : List ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => (((next b u).filter (fun v ↦ v ∉ seen)).map
      fun v ↦ paths b v (v :: seen) n).sum

def cellCount (b : Bool) (n : ℕ) := paths b 0 [0] n

/-- Failure of all bonds in a finite set when q is the closure probability. -/
def dry {E : Type*} (q : ℝ) (A : Finset E) := q^A.card


/-- Sum of the normalized likelihood scores against adjoining hypotheses. -/
noncomputable def total {I Ω : Type*} [Fintype I] (W : I → Ω → ℝ) (y : Ω) :=
  ∑ i, W i y

/-- A finite experiment with common rules for choosing the next observation.
The state can record the entire history. -/
noncomputable def moment {X Ω : Type*} [Fintype Ω] (k : X → Ω → ℝ)
    (nextState : X → Ω → X) (f : X → Ω → ℝ) : ℕ → X → ℝ
  | 0, _ => 1
  | t+1, x => ∑ y, k x y * f x y * moment k nextState f t (nextState x y)

/-- Figure 5 of Aliste-Prieto, Crew, Spirkl and Zamora, with labels
shifted down by one. The switch edge has endpoints 5 and 6. -/
def panel (b : Bool) (i : Fin 12) : Fin 8 × Fin 8 :=
  let k : Fin 8 := if b then 5 else 6
  match i.val with
  | 0 => (0,1) | 1 => (1,2) | 2 => (2,3) | 3 => (3,4)
  | 4 => (3,7) | 5 => (4,7) | 6 => (1,5) | 7 => (2,5)
  | 8 => (2,6) | 9 => (4,6) | 10 => (0,k) | _ => (3,k)

def rotate (g : Bool) (v : Fin 8) : Fin 8 :=
  if g then v else
    match v.val with
    | 0 => 6 | 1 => 4 | 2 => 3 | 3 => 5
    | 4 => 1 | 5 => 7 | 6 => 2 | _ => 0

def reorder (g : Bool) (i : Fin 12) : Fin 12 :=
  if g then i else
    match i.val with
    | 0 => 9 | 1 => 3 | 2 => 11 | 3 => 6
    | 4 => 10 | 5 => 0 | 6 => 5 | 7 => 4
    | 8 => 2 | 9 => 1 | 10 => 8 | _ => 7

def collapse (g : Bool) (v : Fin 8) : Fin 8 :=
  if g && v == 6 then 5 else v

def pairImage (f : Fin 8 → Fin 8) (e : Fin 8 × Fin 8) :=
  (min (f e.1) (f e.2), max (f e.1) (f e.2))

/-- Positions range from 0 to 7. The value 8 starts an empty word. -/
def panelAdj (b : Bool) (x y : ℕ) : Bool :=
  if x < 8 then
    let a := min x y
    let c := max x y
    (a == 5 && c == 6) ||
      (List.finRange 12).any fun i ↦
        (panel b i).1.val == a && (panel b i).2.val == c
  else false

def radix : ℕ := 2^24

/-- Appending an unused vertex starts a run or continues it over a bond.
A word with h letters in j runs contributes radix^(9h+j). -/
def packings (b : Bool) (last used : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => 1 + radix^9 * ((List.range 8).map fun v ↦
      if used.testBit v then 0 else
        (radix + (if panelAdj b last v then 1 else 0)) *
        (match used ||| 2^v with
        | 0 => 0
        | m+1 => packings b v (m+1) k)).sum

def panelCode (b : Bool) := packings b 8 0 8

end Permeability

open Permeability
namespace PermeabilityChallenge

theorem metric {V : Type*} {x : V} {root : V → V} {r : V → ℕ} {R H : V → V → Prop}
    (h : Fringe x root r R H) (d : MetricFrom R x r) :
    MetricFrom (addRoutes R H) x r := by sorry

theorem metric_minimal {V : Type*} {x : V} {r : V → ℕ} {R : V → V → Prop}
    (d : MetricFrom R x r) {k : ℕ} {y : V}
    (w : Reaches R x k y) : r y ≤ k := by sorry

theorem confinement {V : Type*} {x : V} {root : V → V} {r : V → ℕ} {R H : V → V → Prop}
    (h : Fringe x root r R H) {y : V}
    (p : ReflTransGen (addRoutes R H) x y) :
    ReflTransGen R x y ∨
      (ReflTransGen R x (root y) ∧
        ∃ t, ReflTransGen R x t ∧ root t = root y ∧
          ∀ z, root z = root y → r z ≤ r t) := by sorry

theorem same_hits {V : Type*} {x : V} {root : V → V} {r : V → ℕ} {R H : V → V → Prop}
    (h : Fringe x root r R H) (o : r x = 0)
    (b : ∀ u v, R u v → r v ≤ r u + 1) (n : ℕ) :
    Hits (addRoutes R H) x r n ↔ Hits R x r n := by sorry

theorem same_finiteness {V : Type*} {x : V} {root : V → V} {r : V → ℕ} {R H : V → V → Prop}
    (h : Fringe x root r R H)
    (fin : ∀ u, {v | root v = root u}.Finite) :
    (Wet (addRoutes R H) x).Finite ↔ (Wet R x).Finite := by sorry

theorem short_cell (n : ℕ) (hn : n < 5) :
    cellCount false n = cellCount true n := by sorry

theorem gap_cell : cellCount false 5 = 16 ∧ cellCount true 5 = 12 := by sorry

theorem terminal_time {L i j a : ℕ} (r : ℕ → ℕ) (o : r 0 = 0)
    (step : ∀ n, r (n+1) ≤ r n + 1) (back : ∀ n, r n ≤ r (n+1) + 1)
    (cycle : i + 2*a+1 ≤ j) (rep : r i = r j) (t : ℕ) (ht : t < j)
    (hit : L ≤ r t) (hor : L ≤ r (t+1)) :
    L+a+1 ≤ j ∧ (j = L+a+1 → i+a = L) := by sorry

theorem shell_window (s t : Pattern) (k : ℕ) :
    (∀ j ≤ k, shell s j = shell t j) ↔ Agrees s t k := by sorry

theorem decode {B F : ℕ → ℤ}
    (nz : F 0 ≠ 0) (s t : Pattern) (k : ℕ) :
    (∀ j ≤ k, response B F s (2*j) = response B F t (2*j)) ↔ Agrees s t k := by sorry

theorem full_window {B F : ℕ → ℤ}
    (nz : F 0 ≠ 0) (s t : Pattern) (n : ℕ) :
    (∀ j ≤ n, response B F s j = response B F t j) ↔ Agrees s t (n/2) := by sorry

theorem periodic_decode {B F : ℕ → ℤ}
    (nz : F 0 ≠ 0) (s t : Pattern) (P : ℕ) (hp : 0 < P)
    (hs : ∀ i, s i = s (i % (P : ℤ))) (ht : ∀ i, t i = t (i % (P : ℤ)))
    (e : ∀ j ≤ P / 2, response B F s (2*j) = response B F t (2*j)) :
    s = t := by sorry

theorem near_hits {V : Type*} {x : V} {r : V → ℕ} {R S : V → V → Prop}
    {M : ℕ}
    (o : r x = 0) (b : ∀ u v, R u v → r v ≤ r u + 1)
    (layer : ∀ u v, S u v → r u = M) (n : ℕ) (hn : n ≤ M) :
    Hits (addRoutes R S) x r n ↔ Hits R x r n := by sorry

theorem far_hits {V : Type*} {x : V} {r : V → ℕ} {R S T : V → V → Prop}
    {I K : V → Prop} {M : ℕ}
    (hx : ¬ I x)
    (ext : ∀ u v, R u v → (I u → K u) ∧ (I v → K v))
    (locS : ∀ u v, S u v → I u ∧ I v) (locT : ∀ u v, T u v → I u ∧ I v)
    (transfer : ∀ u v, K u → K v → (ReflTransGen S u v ↔ ReflTransGen T u v))
    (inside : ∀ u, I u → r u ≤ M) (n : ℕ) (hn : M < n) :
    Hits (addRoutes R S) x r n ↔ Hits (addRoutes R T) x r n := by sorry

theorem reverse_ports {V : Type*} {S T : V → V → Prop}
    (f : V ≃ V) (a b : V) (fa : f a = b) (fb : f b = a)
    (symm : ∀ u v, S u v → S v u) (iso : ∀ u v, S u v ↔ T (f u) (f v))
    (u v : V) (hu : u = a ∨ u = b) (hv : v = a ∨ v = b) :
    ReflTransGen S u v ↔ ReflTransGen T u v := by sorry

theorem touch_time {L i j g : ℕ} (r : ℕ → ℕ) (o : r 0 = 0)
    (step : ∀ n, r (n+1) ≤ r n + 1) (back : ∀ n, r n ≤ r (n+1) + 1)
    (cycle : i + g ≤ j) (rep : r i = r j) (t : ℕ) (ht : t ≤ j) (hit : L ≤ r t) :
    2*L+g ≤ 2*j := by sorry

theorem panel_switch (g : Bool) :
    Function.Bijective (rotate g) ∧ Function.Bijective (reorder g) ∧
    (∀ i, pairImage (collapse g ∘ rotate g) (panel false i) =
      pairImage (collapse g) (panel true (reorder g i))) := by sorry

theorem packing_gap :
    panelCode true = panelCode false + (8*radix^64 + 16*radix^65 +
      10*radix^73 + 40*radix^74 + 48*radix^75) := by sorry

theorem dry_product {E : Type*} [DecidableEq E]
    (q : ℝ) (A B : Finset E) :
    dry q A * dry q B = dry q (A ∪ B) * q ^ (A ∩ B).card := by sorry

theorem identify {E : Type*} [DecidableEq E] {q : ℝ}
    {E' : Type*} [DecidableEq E'] (h0 : 0 < q) (h1 : q < 1)
    (A B : Finset E) (C D : Finset E')
    (a : dry q A = dry q C) (b : dry q B = dry q D)
    (c : dry q (A ∪ B) = dry q (C ∪ D)) :
    (A ∩ B).card = (C ∩ D).card := by sorry

theorem joint_lower {q : ℝ}
    {D m : ℕ} (hD : 0 < D) (hm : m ≤ 2*D)
    (hq : q = 1 - 1/(2*(D : ℝ))) :
    1/4 ≤ q^m := by sorry

theorem covariance {E : Type*} [DecidableEq E] {q : ℝ}
    {D : ℕ} (hD : 0 < D) (hq : q = 1 - 1/(2*(D : ℝ)))
    (A B : Finset E) (ha : A.card ≤ D) (hb : B.card ≤ D)
    (simple : (A ∩ B).card ≤ 1) :
    ((A ∩ B).card = 0 ∧ dry q (A ∪ B) - dry q A * dry q B = 0) ∨
    ((A ∩ B).card = 1 ∧ 1/(8*(D : ℝ)) ≤ dry q (A ∪ B) - dry q A * dry q B) := by sorry

theorem threshold {a b c a' b' c' e : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b') (hb1 : b' ≤ 1)
    (he : 0 < e) (ea : |a'-a| ≤ e) (eb : |b'-b| ≤ e) (ec : |c'-c| ≤ e) :
    (c - a*b = 0 → c'-a'*b' < 4*e) ∧ (8*e ≤ c-a*b → 4*e < c'-a'*b') := by sorry

theorem adaptive_bound {X Ω : Type*} [Fintype Ω]
    (k : X → Ω → ℝ) (nextState : X → Ω → X) (f : X → Ω → ℝ)
    {u : ℝ} (hu : 0 ≤ u) (hk : ∀ x y, 0 ≤ k x y) (hf : ∀ x y, 0 ≤ f x y)
    (h : ∀ x, ∑ y, k x y * f x y ≤ u) (t : ℕ) (x : X) :
    moment k nextState f t x ≤ u^t := by sorry

theorem adaptive_mean {X Ω : Type*} [Fintype Ω]
    (k : X → Ω → ℝ) (nextState : X → Ω → X) (f : X → Ω → ℝ)
    (h : ∀ x, ∑ y, k x y * f x y = 1) (t : ℕ) (x : X) :
    moment k nextState f t x = 1 := by sorry

theorem concentration {Ω I : Type*} [Fintype Ω] [Fintype I]
    (P : Ω → ℝ) (W : I → Ω → ℝ)
    {B U V : ℝ} (b : B = Fintype.card I)
    (p : ∑ y, P y = 1) (e : ∀ i, ∑ y, P y * W i y = 1)
    (u : 0 ≤ U)
    (d : ∀ i, ∑ y, P y * (W i y * W i y) ≤ V)
    (o : ∀ i j, i ≠ j → ∑ y, P y * (W i y * W j y) ≤ U) :
    ∑ y, P y * (total W y - B)^2 ≤ B*V + B^2*(U-1) := by sorry

theorem decision {Ω I H : Type*} [Fintype Ω] [Fintype I] [Fintype H]
    (P : H → Ω → ℝ) (W : H → I → Ω → ℝ) (dec : Ω → H)
    (alt : H → I → H) (inj : ∀ h, Function.Injective (alt h))
    {a B E : ℝ} (ha : 0 < a) (hb : 0 < B)
    (hp : ∀ h y, 0 ≤ P h y) (p : ∀ h, ∑ y, P h y = 1)
    (cost : ∀ h, ∑ y, P h y * (total (W h) y - B)^2 ≤ E)
    (change : ∀ h i y, a * P h y * W h i y ≤ P (alt h i) y) :
    a*B^2 * (∑ y, P (dec y) y) ≤
      (Fintype.card H : ℝ) * (4*a*E + 2*B) := by sorry

end PermeabilityChallenge
