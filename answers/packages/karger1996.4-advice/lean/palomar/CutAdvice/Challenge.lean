module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace CutAdvice

variable {I : Type} [Fintype I]

/-- Capacity of the crossing edges in the old graph. -/
def cross (w : I → I → ℝ) (S : Finset I) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ Sᶜ, w i j

/-- A cut that puts the extra terminals on the same side, away from S. -/
def away (w : I → I → ℝ) (x y : I → ℝ) (S : Finset I) :=
  cross w S + ∑ i ∈ S, (x i + y i)

/-- A separating cut with S on the source side. -/
def splitCost (w : I → I → ℝ) (x y : I → ℝ) (z : ℝ) (S : Finset I) :=
  z + (∑ i ∈ Sᶜ, x i) + (∑ i ∈ S, y i) + cross w S

def offset (w : I → I → ℝ) (x y : I → ℝ) (D : ℝ) (i : I) :=
  (D - (x i + y i + ∑ j, w i j)) / 2

def port (s : I) (K : ℝ) (i : I) : ℝ := if i = s then K else 0

def skew (r : I → I → ℝ) := ∀ i j, r i j = -r j i

def bounded (w r : I → I → ℝ) := ∀ i j, |r i j| ≤ w i j

def balanced (f g : I → ℝ) (r : I → I → ℝ) :=
  ∀ i, ∑ j, r i j = f i - g i

/-- Flows at the terminals are signed from the source and towards the sink. -/
def feasible (w : I → I → ℝ) (x y : I → ℝ) (z : ℝ)
    (r : I → I → ℝ) (f g : I → ℝ) (v : ℝ) :=
  skew r ∧ bounded w r ∧ balanced f g r ∧ |v| ≤ z ∧
    (∀ i, |f i| ≤ x i) ∧ (∀ i, |g i| ≤ y i)

def value (f : I → ℝ) (v : ℝ) := v + ∑ i, f i

/-- Prescribed flow on the internal vertices with no auxiliary edges. -/
def sends (w r : I → I → ℝ) (s t : I) (K : ℝ) :=
  skew r ∧ bounded w r ∧ balanced (port s K) (port t K) r

/-- A decrease of magnitudes without a change of direction. -/
def trims (a b : ℝ) : Prop := min a 0 ≤ b ∧ b ≤ max a 0

end CutAdvice
-- END SHARED DEFINITIONS

open CutAdvice
open scoped Classical

namespace CutAdviceChallenge

theorem parallelPath (u v b r : ℝ) (hf : v ≤ u) (hb : b ≤ r)
    (h : u + r ≤ v + b) : v = u ∧ b = r := by sorry

theorem height (I : Type) [Fintype I] (w : I → I → ℝ) (x y : I → ℝ)
    (D : ℝ) (i : I) (hd : x i + y i + ∑ j, w i j ≤ D/4) :
    3 * D / 8 ≤ offset w x y D i ∧
    x i + offset w x y D i + (y i + offset w x y D i) + (∑ j, w i j) = D := by sorry

theorem awayValue (I : Type) [Fintype I] (w : I → I → ℝ) (x y : I → ℝ)
    (D : ℝ) (S : Finset I) :
    away w (x + offset w x y D) (y + offset w x y D) S =
    (S.card : ℝ) * D - ∑ i ∈ S, ∑ j ∈ S, w i j := by sorry

theorem stars (I : Type) [Fintype I] (w : I → I → ℝ) (x y : I → ℝ)
    (D : ℝ) (S : Finset I) (hs : S.Nonempty) (hd : 0 < D)
    (hw : ∀ i j, 0 ≤ w i j) (hz : ∀ i, w i i = 0)
    (hr : ∀ i, ∑ j, w i j ≤ D/4) :
    D ≤ away w (x + offset w x y D) (y + offset w x y D) S ∧
    (away w (x + offset w x y D) (y + offset w x y D) S = D ↔ S.card = 1) := by sorry

theorem translates (I : Type) [Fintype I] (w : I → I → ℝ) (x y h : I → ℝ)
    (z D : ℝ) (S : Finset I) :
    splitCost w (x+h) (y+h) (z+D) S = splitCost w x y z S + (D+∑ i, h i) := by sorry

theorem leafCuts (I : Type) [Fintype I] (w : I → I → ℝ)
    (s t : I) (K : ℝ) (S : Finset I) :
    splitCost w (port s K) (port t K) 0 S = cross w S +
      (if s ∈ S then 0 else K) + (if t ∈ S then K else 0) := by sorry

theorem terminalStars (I : Type) [Fintype I] (w : I → I → ℝ)
    (s t : I) (K : ℝ) (S : Finset I) (h : I → ℝ) (D : ℝ)
    (hk : 0 < K) (hp : ∀ A : Finset I, A.Nonempty → A ≠ univ → 0 < cross w A)
    (hf : ∀ A : Finset I, s ∈ A → t ∉ A → K < cross w A) :
    (K+(D+∑ i, h i) ≤ splitCost w (port s K+h) (port t K+h) (0+D) S) ∧
    (splitCost w (port s K+h) (port t K+h) (0+D) S = K+(D+∑ i, h i)
      ↔ S = ∅ ∨ S = univ) := by sorry

theorem lift (I : Type) [Fintype I] (w r : I → I → ℝ) (x y f g h : I → ℝ)
    (z v D : ℝ) (hf : feasible w x y z r f g v)
    (hh : ∀ i, 0 ≤ h i) (hd : 0 ≤ D) :
    feasible w (x+h) (y+h) (z+D) r (f+h) (g+h) (v+D) ∧
    value (f+h) (v+D) = value f v + (D+∑ i, h i) := by sorry

theorem sinkValue (I : Type) [Fintype I] (r : I → I → ℝ) (f g : I → ℝ)
    (hs : skew r) (hb : balanced f g r) : ∑ i, f i = ∑ i, g i := by sorry

theorem tightStar (I : Type) [Fintype I] (x f : I → ℝ) (z v : ℝ)
    (hz : |v| ≤ z) (hf : ∀ i, |f i| ≤ x i) (ht : value x z ≤ value f v) :
    v = z ∧ f = x := by sorry

theorem bothStars (I : Type) [Fintype I] (w r : I → I → ℝ)
    (s t : I) (h f g : I → ℝ) (K D v : ℝ)
    (ha : feasible w (port s K+h) (port t K+h) D r f g v)
    (hv : K+(D+∑ i, h i) ≤ value f v) :
    v = D ∧ f = port s K+h ∧ g = port t K+h ∧ sends w r s t K := by sorry

theorem equivalence (I : Type) [Fintype I] (w r : I → I → ℝ)
    (s t : I) (h : I → ℝ) (K D : ℝ)
    (ha : 0 ≤ K) (hb : ∀ i, 0 ≤ h i) (hc : 0 ≤ D) :
    sends w r s t K ↔ ∃ f g v, feasible w (port s K+h) (port t K+h) D r f g v ∧
       value f v = K+(D+∑ i, h i) := by sorry

theorem initial (I : Type) [Fintype I] (r : I → I → ℝ)
    (s : I) (p : I → ℝ)
    (hr : ∀ i j, 0 < r i j → p i < p j)
    (hd : ∀ i, i ≠ s → ∑ j, r i j ≤ 0) (hs : skew r) :
    ∀ i, r s i ≥ 0 := by sorry

theorem restore (I : Type) [Fintype I] (w r R : I → I → ℝ)
    (x y h f g F G : I → ℝ) (z D v V : ℝ)
    (ha : feasible w (x+h) (y+h) (z+D) r f g v)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hz : 0 ≤ z)
    (hs : skew R) (hb : balanced F G R)
    (hf : ∀ i, 0 ≤ F i ∧ trims (f i-h i) (F i))
    (hg : ∀ i, 0 ≤ G i ∧ trims (g i-h i) (G i))
    (hv : 0 ≤ V ∧ trims (v-D) V)
    (hr : ∀ i j, trims (r i j) (R i j))
    (he : value F V = value (f-h) (v-D)) :
    feasible w x y z R F G V ∧ value F V = value f v - (D+∑ i, h i) := by sorry

theorem crossBound (I : Type) [Fintype I] (w r : I → I → ℝ)
    (s t : I) (K : ℝ) (S : Finset I) (hi : s ∈ S) (ho : t ∉ S)
    (hs : sends w r s t K) : K ≤ cross w S := by sorry

theorem halfUnit (k c : ℤ) : (k : ℝ) - 1/2 < c ↔ k ≤ c := by sorry

theorem returnValue (k m : ℤ) (hc : -(m : ℝ) ≤ -((k : ℝ)-1/2))
    (hu : m ≤ k) : m = k := by sorry

theorem pathProjection (I : Type) (U : I → Prop) (v : I → ℝ) (u : I)
    (r b : ℝ) (hr : 0 ≤ r) (hu : U u) (hb : b ≤ r) :
    (∀ i, U i → ∀ z : ℝ, -r ≤ z → z ≤ r → v i + z ≤ v u + b) ↔
    b = r ∧ ∀ i, U i → v i ≤ v u := by sorry

theorem maximum (I : Type) [Fintype I] (w : I → I → ℝ)
    (x y h F G : I → ℝ) (z D V M : ℝ) (R : I → I → ℝ)
    (hh : ∀ i, 0 ≤ h i) (hd : 0 ≤ D)
    (hmax : ∀ r f g v, feasible w (x+h) (y+h) (z+D) r f g v → value f v ≤ M)
    (hp : feasible w x y z R F G V ∧ value F V = M - (D + ∑ i, h i)) :
    feasible w x y z R F G V ∧
    ∀ r f g v, feasible w x y z r f g v → value f v ≤ value F V := by sorry

end CutAdviceChallenge
