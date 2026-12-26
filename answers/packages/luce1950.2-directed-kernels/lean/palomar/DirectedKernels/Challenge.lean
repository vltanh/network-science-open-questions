module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Nodup

@[expose] public section

namespace DirectedKernels

variable {V E : Type*}

/-- The links of a heart have their own labels. Parallel links and loops are allowed. -/
structure Heart (V E : Type*) where
  tail : E → V
  head : E → V

/-- A route follows directed links of the heart. The empty route has cost zero. -/
inductive Route (K : Heart V E) : V → List E → V → Prop
  | stop (v : V) : Route K v [] v
  | more (e : E) {es : List E} {v : V} (rest : Route K (K.head e) es v) :
      Route K (K.tail e) (e :: es) v

def cost (w : E → ℕ) (l : List E) : ℕ := (l.map w).sum

/-- Nonempty outgoing incidence permits a positive return even for a single branch. -/
def Strong (K : Heart V E) : Prop :=
  (∀ u v, ∃ l, Route K u l v) ∧ ∀ u, ∃ e, K.tail e = u

inductive Point (V E : Type*) where
  | branch (v : V)
  | inside (e : E) (i : ℕ)

open Point

def Valid (w : E → ℕ) : Point V E → Prop
  | branch _ => True
  | inside e i => 0 < i ∧ i < w e

/-- The i-th position on the expanded link e, used for 0 ≤ i ≤ w e. -/
def pos (K : Heart V E) (w : E → ℕ) (e : E) (i : ℕ) : Point V E :=
  if i = 0 then branch (K.tail e)
  else if i < w e then inside e i
  else branch (K.head e)

def depart (K : Heart V E) : Point V E → V
  | branch u => u
  | inside e _ => K.head e

def entry (K : Heart V E) : Point V E → V
  | branch u => u
  | inside e _ => K.tail e

def remaining (w : E → ℕ) : Point V E → ℕ
  | branch _ => 0
  | inside e i => w e - i

def offset : Point V E → ℕ
  | branch _ => 0
  | inside _ i => i

def Direct (x y : Point V E) (t : ℕ) : Prop :=
  ∃ e i j, x = inside e i ∧ y = inside e j ∧ i + t = j

def Adj (K : Heart V E) (w : E → ℕ) (x y : Point V E) : Prop :=
  ∃ e i, i < w e ∧ x = pos K w e i ∧ y = pos K w e (i + 1)

/-- Walks in the expanded digraph, counted in individual arcs. -/
inductive Walk (K : Heart V E) (w : E → ℕ) : Point V E → Point V E → ℕ → Prop
  | stop (x : Point V E) : Walk K w x x 0
  | next {x y z : Point V E} {t : ℕ} (path : Walk K w x y t)
      (arc : Adj K w y z) : Walk K w x z (t + 1)

/-- Every ordered pair, including each diagonal pair, needs a positive walk.
    Writing the bound as t + d ≤ N permits the choice d = r + s and N = p. -/
def Allows (K : Heart V E) (w : E → ℕ) (d N : ℕ) : Prop :=
  ∀ x y : Point V E, Valid w x → Valid w y →
    ∃ t, 0 < t ∧ t + d ≤ N ∧ Walk K w x y t

variable [DecidableEq E]

/-- A route from x to y with forced links F and a credit for interior endpoints. -/
def Pass (K : Heart V E) (w : E → ℕ) (d N : ℕ)
    (x y : V) (F : Finset E) (credit : ℕ) : Prop :=
  ∃ l, Route K x l y ∧ cost w l + (∑ e ∈ F, w e) + d ≤ N + credit

/-- Positive returns at branches use a choice of first link. An interior return
    traverses the entire link, while a transfer loses one arc per interior end. -/
def Tests (K : Heart V E) (w : E → ℕ) (d N : ℕ) : Prop :=
  (∀ u v, Pass K w d N u v ∅ 0) ∧
  (∀ u, ∃ e, K.tail e = u ∧ Pass K w d N (K.head e) (K.tail e) {e} 0) ∧
  (∀ e, 2 ≤ w e → Pass K w d N (K.head e) (K.tail e) {e} 0) ∧
  (∀ e v, 2 ≤ w e → Pass K w d N (K.head e) v {e} 1) ∧
  (∀ u e, 2 ≤ w e → Pass K w d N u (K.tail e) {e} 1) ∧
  (∀ e f, 2 ≤ w e → 2 ≤ w f → e ≠ f →
    Pass K w d N (K.head e) (K.tail f) {e, f} 2)

def Forced (K : Heart V E) (x y : V) (F : Finset E) : Prop :=
  ∀ e ∈ F, K.head e = x ∨ K.tail e = y

/-- Truncation at s + 1 retains the unit links. -/
def cap (s : ℕ) (w : E → ℕ) (e : E) : ℕ := min (w e) (s + 1)

variable [Fintype E]

def total (w : E → ℕ) : ℕ := ∑ e, w e

/-- At excess r the positive diameter must be at most the order minus s. -/
def Threshold (K : Heart V E) (w : E → ℕ) (r s : ℕ) : Prop :=
  Allows K w (r + s) (total w)

/-- Branches and interior vertices in the expanded graph. -/
def order [Fintype V] (_K : Heart V E) (w : E → ℕ) : ℕ :=
  Fintype.card V + ∑ e, (w e - 1)

/-- A positive excess heart retains only branches of total degree at least three. -/
def Reduced [DecidableEq V] (K : Heart V E) : Prop :=
  ∀ v, 3 ≤ (Finset.univ.filter fun e => K.tail e = v).card +
    (Finset.univ.filter fun e => K.head e = v).card

/-- Loopless simple expansion, with positive lengths. -/
def Legal (K : Heart V E) (w : E → ℕ) : Prop :=
  (∀ e, 0 < w e) ∧ (∀ e, w e = 1 → K.tail e ≠ K.head e) ∧
  ∀ e f, w e = 1 → w f = 1 → K.tail e = K.tail f → K.head e = K.head f → e = f

namespace Three

variable [Fintype V] [DecidableEq V]

/-- Direct, two-arc and three-arc possibilities with positive returns. -/
def Within (G : V → Finset V) : Prop :=
  ∀ x y, y ∈ G x ∨ (∃ z ∈ G x, y ∈ G z) ∨ ∃ z ∈ G x, ∃ t ∈ G z, y ∈ G t

def rev (G : V → Finset V) (x : V) : Finset V :=
  Finset.univ.filter fun y => x ∈ G y

def size (G : V → Finset V) : ℕ := ∑ x, (G x).card

def low (G : V → Finset V) : Finset V :=
  Finset.univ.filter fun x => (G x).card = 1

def high (G : V → Finset V) : Finset V := (low G)ᶜ

def centers (G : V → Finset V) : Finset V := (low G).biUnion G

def arcs (G : V → Finset V) (X Y : Finset V) : ℕ :=
  ∑ x ∈ X, (G x ∩ Y).card

end Three

end DirectedKernels

open DirectedKernels DirectedKernels.Point DirectedKernels.Three

namespace DirectedKernelsChallenge

section
variable {V E : Type*} {K : Heart V E} {w w' : E → ℕ}
  {x y : Point V E} {u v : V} {a b d N r n s : ℕ} {l : List E} {F : Finset E}

theorem decompose (h : Walk K w x y a) :
    Direct x y a ∨ ∃ l, Route K (depart K x) l (entry K y) ∧
      a = remaining w x + cost w l + offset y := by sorry

theorem simplify (w : E → ℕ) (h : Route K u l v) :
    ∃ m, Route K u m v ∧ (u :: m.map K.head).Nodup ∧ cost w m ≤ cost w l := by sorry

theorem cap_legal (hs : 1 ≤ s) (hw : Legal K w) : Legal K (cap s w) := by sorry

section
variable [DecidableEq E]

theorem metric (hw : ∀ e, 0 < w e) :
    Allows K w d N ↔ Tests K w d N := by sorry

theorem capped_sum (hw : ∀ e, 0 < w e) (C : Finset E) (hc : 2 * r ≤ 2 * C.card + b)
    (hs : r + s ≤ (∑ e ∈ C, w e) + b) : r + s ≤ (∑ e ∈ C, cap s w e) + b := by sorry

end

variable [Fintype V] [Fintype E]

theorem parameters (hsize : Fintype.card E = Fintype.card V + r)
    (hw : ∀ e, 0 < w e) : total w = order K w + r := by sorry

theorem heart_size [DecidableEq V] (hsize : Fintype.card E = Fintype.card V + r)
    (h : Reduced K) : Fintype.card V ≤ 2 * r ∧ Fintype.card E ≤ 3 * r := by sorry

theorem cap_size [DecidableEq V] (hsize : Fintype.card E = Fintype.card V + r)
    (h : Reduced K) (s : ℕ) (w : E → ℕ) : total (cap s w) ≤ 3 * r * (s + 1) := by sorry

variable [DecidableEq E]

theorem omitted (hsize : Fintype.card E = Fintype.card V + r)
    (h : Route K u l v) (hs : (u :: l.map K.head).Nodup)
    (hf : Forced K u v F) (hb : 2 * F.card ≤ b + 2) :
    let C := (l.toFinset ∪ F)ᶜ
    2 * r ≤ 2 * C.card + b ∧
    ∀ w : E → ℕ, cost w l + (∑ e ∈ F, w e) + (∑ e ∈ C, w e) = total w := by sorry

theorem monotone (hsize : Fintype.card E = Fintype.card V + r)
    (hw : ∀ e, 0 < w e) (hle : ∀ e, w e ≤ w' e) (hi : ∀ e, w e = 1 → w' e = 1)
    (h : Threshold K w r s) : Threshold K w' r s := by sorry

theorem truncation (hs : 1 ≤ s) (hsize : Fintype.card E = Fintype.card V + r)
    (hw : ∀ e, 0 < w e) : Threshold K w r s ↔ Threshold K (cap s w) r s := by sorry

theorem long_bound (hr : 1 ≤ r) (hsize : Fintype.card E = Fintype.card V + r)
    (h : Strong K) (ha : 2 ≤ a) (hw : ∀ e, a ≤ w e) :
    Allows K w ((r - 1) * a + 2) (total w) := by sorry

theorem all_long (hr : 1 ≤ r) (hsize : Fintype.card E = Fintype.card V + r)
    (h : Strong K) (hw : ∀ e, 2 ≤ w e) : Threshold K w r r := by sorry

theorem failure (hsize : Fintype.card E = Fintype.card V + r)
    (h : Strong K) (hw : ∀ e, 0 < w e) (hn : ¬ Threshold K w r s) :
    ∃ (C : Finset E) (b : ℕ), 2 * r ≤ 2 * C.card + b ∧ b ≤ 2 ∧
      (∑ e ∈ C, w e) + b < r + s := by sorry

theorem ceiling (hsize : Fintype.card E = Fintype.card V + r)
    (h : Strong K) (hw : ∀ e, 0 < w e) : Threshold K w r 0 := by sorry

theorem classification (hs : 1 ≤ s)
    (hsize : Fintype.card E = Fintype.card V + r)
    (hw : ∀ e, 0 < w e) (hm : order K w = n + s) :
    Allows K w 0 n ↔ Tests K (cap s w) (r + s) (total (cap s w)) := by sorry

theorem exact_classification (hs : 1 ≤ s) (hn : 1 ≤ n)
    (hsize : Fintype.card E = Fintype.card V + r)
    (hw : ∀ e, 0 < w e) (hm : order K w = n + s) :
    Allows K w 0 n ∧ ¬ Allows K w 0 (n - 1) ↔
      Tests K (cap s w) (r + s) (total (cap s w)) ∧
      ¬ Tests K (cap (s + 1) w) (r + (s + 1)) (total (cap (s + 1) w)) := by sorry

theorem exact_ceiling (hn : 1 ≤ n)
    (hsize : Fintype.card E = Fintype.card V + r) (h : Strong K)
    (hw : ∀ e, 0 < w e) (hm : order K w = n) :
    Allows K w 0 n ∧ ¬ Allows K w 0 (n - 1) ↔
      ¬ Tests K (cap 1 w) (r + 1) (total (cap 1 w)) := by sorry

end

section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : V → Finset V} {x : V}

theorem three_neighbors (h : Within G) (hs : size G + 4 ≤ 2 * Fintype.card V)
    (ha : 2 ≤ (centers G).card) (hx : x ∈ centers G) : 3 ≤ (G x ∩ high G).card := by sorry

theorem rectangle (h : Within G) :
    (centers (rev G)).card * (centers G).card ≤
      arcs G (centers G) (centers (rev G)) +
        (centers G ∩ centers (rev G)).card + arcs G (low G) (low (rev G)) := by sorry

theorem lower (h : Within G) : 2 * Fintype.card V ≤ size G + 3 := by sorry

end

end DirectedKernelsChallenge
