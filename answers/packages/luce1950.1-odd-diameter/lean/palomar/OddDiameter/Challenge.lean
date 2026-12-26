module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter

variable {V : Type*}

inductive Walk (G : V → Finset V) : V → V → ℕ → Prop
  | stop (v : V) : Walk G v v 0
  | step {a b c : V} {t : ℕ} (e : b ∈ G a) (w : Walk G b c t) : Walk G a c (t+1)

/-- A nonempty walk is required even for a vertex returning to itself. -/
def Within (G : V → Finset V) (n : ℕ) : Prop :=
  ∀ a b, ∃ t, 0 < t ∧ t ≤ n ∧ Walk G a b t

/-- Ordinary diameter permits the empty walk from a vertex to itself. -/
def Ordinary (G : V → Finset V) (n : ℕ) : Prop :=
  ∀ a b, ∃ t, t ≤ n ∧ Walk G a b t

/-- Each step of a run leaves a vertex of outdegree one. -/
inductive Run (G : V → Finset V) : V → V → ℕ → Prop
  | stop (v : V) : Run G v v 0
  | step {a b c : V} {t : ℕ} (e : G a = {b}) (r : Run G b c t) : Run G a c (t+1)

def HasRun (G : V → Finset V) (k : ℕ) : Prop := ∃ a b, Run G a b k

def Branch (G : V → Finset V) (v : V) : Prop := 2 ≤ (G v).card

def Full (G : V → Finset V) (k : ℕ) (v : V) : Prop :=
  Branch G v ∧ ∀ w ∈ G v, ∃ u, Run G w u k

def load (G : V → Finset V) (v : V) : ℕ := (G v).card - 1

def moore (T n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 1 (fun _ s => 1 + T*s) n

/-- S indexes disjoint runs by the last univalent vertex of each run.
The successor after the last vertex may be shared. -/
def Packing (G : V → Finset V) (k : ℕ) (S : Finset V) : Prop :=
  ∃ f : V → V,
    (∀ y ∈ S, (∃ w, G y = {w}) ∧ Run G (f y) y (k-1)) ∧
    ∀ y ∈ S, ∀ z ∈ S, ∀ i < k, ∀ j < k, ∀ v,
      Walk G (f y) v i → Walk G (f z) v j → y = z ∧ i = j

noncomputable def fullCount (G : V → Finset V) (k : ℕ) (c : V) : ℕ :=
  ((G c).filter (Full G k)).card

variable [Fintype V]

/-- An ordinary budget is used below the order minus one. -/
def Budget (G : V → Finset V) (n : ℕ) : Prop :=
  Within G n ∨ (n+1 < Fintype.card V ∧ Ordinary G n)

noncomputable def rev (G : V → Finset V) (v : V) : Finset V := univ.filter fun u => v ∈ G u

def size (G : V → Finset V) : ℕ := ∑ v, (G v).card

def excess (G : V → Finset V) : ℕ := ∑ v, load G v

noncomputable def branches (G : V → Finset V) := univ.filter (Branch G)

/-- The flower size with the saving at a subdivided triangle. -/
def oddMinimum (k m : ℕ) :=
  m + (m-3)/k - if k%3 = 0 ∧ m = 4*k+3 then 1 else 0

namespace Triangle

abbrev Edge := {e : Fin 3 × Fin 3 // e.1 ≠ e.2}

abbrev Vertex (s : ℕ) := Fin 3 ⊕ (Edge × Fin s)

def exits (v : Fin 3) : Finset Edge := univ.filter (fun e => e.val.1 = v)

def point (s : ℕ) (e : Edge) (i : ℕ) : Vertex s :=
  if h : i < s then .inr (e, ⟨i, h⟩) else .inl e.val.2

def graph (s : ℕ) : Vertex s → Finset (Vertex s) :=
  Sum.elim (fun v => (exits v).image fun e => point s e 0)
    (fun p => {point s p.1 (p.2.val+1)})

end Triangle

end OddDiameter

open OddDiameter

namespace OddDiameterChallenge

variable {m n k : ℕ}

theorem attain (hk : 2 ≤ k) (hm : 2*k+1 < m) :
    ∃ (W : Type) (_ : Fintype W) (A : W → Finset W),
      Fintype.card W = m ∧ (∀ a, a ∉ A a) ∧ Within A (2*k+1) ∧ ¬ Ordinary A (2*k) ∧
      size A = m + (m-3)/k ∧ HasRun A k := by sorry

theorem triangle_attains (hk : 2 ≤ k) (he : k%3 = 0) :
    let s := 2*k/3
    Fintype.card (Triangle.Vertex s) = 4*k+3 ∧
      (∀ v, v ∉ Triangle.graph s v) ∧ Within (Triangle.graph s) (2*k+1) ∧
      ¬ Ordinary (Triangle.graph s) (2*k) ∧
      size (Triangle.graph s) = oddMinimum k (4*k+3) := by sorry

theorem minimum_attained (hk : 2 ≤ k) (hm : 2*k+1 < m) :
    ∃ (W : Type) (_ : Fintype W) (A : W → Finset W),
      Fintype.card W = m ∧ (∀ a, a ∉ A a) ∧ Within A (2*k+1) ∧
      ¬ Ordinary A (2*k) ∧ size A = oddMinimum k m := by sorry

variable {V : Type*} [Fintype V] {G : V → Finset V} {x y b c w : V}

theorem run_bound (h : Budget G n) (hm : n < Fintype.card V) (hr : HasRun G k) :
    Fintype.card V ≤ (n-k) * excess G + k+1 := by sorry

theorem terminal_comparison (hk : 2 ≤ k) (h : Budget G (2*k+1))
    (hbad : k * excess G + k+2 < Fintype.card V)
    (hs : ¬ HasRun G (k+1)) (hb : Run G x b k) (hc : Run G y c k) (he : c ≠ b)
    (hwf : Full G k w) (hxe : x ∈ G w) :
    fullCount G k c + (if c ∉ G b ∨ b ∈ G c then 1 else 0) ≤ fullCount G k b := by sorry

theorem either_run (hk : 2 ≤ k) (h : Budget G (2*k+1))
    (hm : 2*k+1 < Fintype.card V) (hr : HasRun G k ∨ HasRun (rev G) k) :
    Fintype.card V ≤ k * excess G + k+2 := by sorry

theorem short_gap (h : Budget G 5) (hl : ∀ a, a ∉ G a)
    (hs : ¬ HasRun G 2) (hr : ¬ HasRun (rev G) 2) :
    Fintype.card V + (branches G).card ≤ 2 * excess G + 4 + (branches (rev G)).card := by sorry

theorem diameter_five (h : Budget G 5) (hl : ∀ a, a ∉ G a)
    (hm : 5 < Fintype.card V) : 3 * Fintype.card V ≤ 2 * size G + 4 := by sorry

theorem stability (hk : 2 ≤ k) (h : Budget G (2*k+1)) (T : ℕ) :
    ∃ S, (Packing G k S ∨ Packing (rev G) k S) ∧ k * S.card ≤ Fintype.card V ∧
      T * (2*Fintype.card V + excess G) ≤
        T * (2*k*excess G + 2*moore T (2*k+1) + S.card) + (2*k+1)*excess G := by sorry

theorem no_run_gap (hk : 2 ≤ k) (h : Budget G (2*k+1))
    (hs : ¬ HasRun G k) (hr : ¬ HasRun (rev G) k) :
    2*(2*k+2)*Fintype.card V + excess G ≤
      2*(2*k+2)*(k*excess G + moore (2*k+2) (2*k+1)) := by sorry

theorem large_no_run (hk : 2 ≤ k) (h : Budget G (2*k+1))
    (hb : 2*k*(2*k+2)*moore (2*k+2) (2*k+1) ≤ Fintype.card V)
    (ha : ¬ (HasRun G k ∨ HasRun (rev G) k)) :
    Fintype.card V ≤ k * excess G := by sorry

theorem eventual (hk : 2 ≤ k) (h : Budget G (2*k+1))
    (hm : 2*k+1 < Fintype.card V)
    (hb : 2*k*(2*k+2)*moore (2*k+2) (2*k+1) ≤ Fintype.card V) :
    Fintype.card V ≤ k * excess G + k+2 := by sorry

theorem optimum (hk : 2 ≤ k) (h : Budget G (2*k+1)) (hl : ∀ a, a ∉ G a)
    (hm : 2*k+1 < Fintype.card V)
    (hr : k = 2 ∨ HasRun G k ∨ HasRun (rev G) k ∨
      2*k*(2*k+2)*moore (2*k+2) (2*k+1) ≤ Fintype.card V) :
    Fintype.card V + (Fintype.card V - 3)/k ≤ size G := by sorry

theorem optimal_runs (hk : 2 ≤ k) (h : Budget G (2*k+1))
    (hb : 2*k*(2*k+2)*moore (2*k+2) (2*k+1) ≤ Fintype.card V)
    (hp : size G ≤ Fintype.card V + (Fintype.card V - 3)/k) :
    (HasRun G k ∨ HasRun (rev G) k) ∧ ¬ HasRun G (k+2) ∧ ¬ HasRun (rev G) (k+2) := by sorry

theorem below_flower (hk : 2 ≤ k) (h : Budget G (2*k+1)) (hm : 2*k+1 < Fintype.card V)
    (hp : size G < Fintype.card V + (Fintype.card V - 3)/k) :
    k%3 = 0 ∧ Fintype.card V = 4*k+3 ∧ size G = Fintype.card V+3 := by sorry

theorem minimum_lower (hk : 2 ≤ k) (h : Budget G (2*k+1)) (hm : 2*k+1 < Fintype.card V) :
    oddMinimum k (Fintype.card V) ≤ size G := by sorry

theorem below_flower_unique (hk : 2 ≤ k) (h : Budget G (2*k+1)) (hm : 2*k+1 < Fintype.card V)
    (hp : size G < Fintype.card V + (Fintype.card V - 3)/k) :
    ∃ f : Triangle.Vertex (2*k/3) ≃ V,
      ∀ u v, v ∈ Triangle.graph (2*k/3) u ↔ f v ∈ G (f u) := by sorry

theorem exceptional_unique (hk : 2 ≤ k) (h : Budget G (2*k+1))
    (he : k%3 = 0) (hm : Fintype.card V = 4*k+3)
    (hp : size G = oddMinimum k (Fintype.card V)) :
    ∃ f : Triangle.Vertex (2*k/3) ≃ V,
      ∀ u v, v ∈ Triangle.graph (2*k/3) u ↔ f v ∈ G (f u) := by sorry

end OddDiameterChallenge
