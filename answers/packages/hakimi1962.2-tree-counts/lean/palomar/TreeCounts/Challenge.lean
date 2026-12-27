module

public import Mathlib.Analysis.Matrix.Order

@[expose] public section

open Matrix
open scoped Classical

namespace TreeCounts

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def total (p : V → ℝ) := ∑ i, p i ^ 2

noncomputable def pairs (V : Type*) [Fintype V] : ℝ :=
  ((Fintype.card V : ℝ)^2 - Fintype.card V) / 2

noncomputable def centre (p : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => if i = j then 0 else (p i * p j)^2 / total p

noncomputable def degree (X : Matrix V V ℝ) (i : V) := ∑ j, X i j

noncomputable def lap (X : Matrix V V ℝ) := diagonal (degree X) - X

noncomputable def count (h : V) (X : Matrix V V ℝ) := (lap X).adjugate h h

structure Feasible (p : V → ℝ) (X : Matrix V V ℝ) : Prop where
  symm : X.IsHermitian
  loopless : ∀ i, X i i = 0
  nonneg : ∀ i j, 0 ≤ X i j
  rows : ∀ i, degree X i = degree (centre p) i

def Whole (X : Matrix V V ℝ) := ∀ i j, ∃ z : ℤ, X i j = z

structure Calibrated (p : V → ℝ) (d : V → ℕ) : Prop where
  pos : ∀ i, 0 < p i
  positive : ∀ i, 0 < d i
  prescribed : ∀ i, degree (centre p) i = d i
  even : Even (∑ i, d i)

noncomputable def deviation (p : V → ℝ) (X : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => (X i j - centre p i j) / (p i * p j)

noncomputable def energy (C : Matrix V V ℝ) := ∑ i, ∑ j, (C i j)^2

structure Interior (d : V → ℕ) : Prop where
  positive : ∀ i, 0 < d i
  even : Even (∑ i, d i)
  strict : ∀ i, 2 * d i < ∑ j, d j

structure Realizes (d : V → ℕ) (X : Matrix V V ℝ) : Prop where
  symm : X.IsHermitian
  loopless : ∀ i, X i i = 0
  nonneg : ∀ i j, 0 ≤ X i j
  rows : ∀ i, degree X i = d i

structure Winner (d : V → ℕ) (h : V) (X : Matrix V V ℝ) : Prop extends Realizes d X where
  integral : Whole X
  greatest : ∀ Y, Realizes d Y → Whole Y → count h Y ≤ count h X

structure Minimizes (d : V → ℕ) (h : V) (X : Matrix V V ℝ) : Prop extends Realizes d X where
  integral : Whole X
  least : ∀ Y, Realizes d Y → Whole Y → count h X ≤ count h Y

noncomputable def quad (a b c e : ℝ) := a*c*(b+e) + b*e*(a+c)

def Balanced (d : V → ℕ) (S : Finset V) : Prop :=
  S.Nonempty ∧ Even (∑ i ∈ S, d i) ∧ ∀ i ∈ S, 2*d i ≤ ∑ j ∈ S, d j

def Split (d : V → ℕ) (h : V) (r : ℕ) : Prop :=
  ∃ S, h ∉ S ∧ Balanced d S ∧ (∑ i ∈ S, d i) ≤ 2*r

noncomputable def triple (a b c : ℝ) : ℝ := ((2:ℕ)*(a*b+a*c+b*c)-a^2-b^2-c^2)/(4:ℕ)

noncomputable def penalty (k : ℕ) : ℝ :=
  triple (if 0 < k then (2:ℕ) else 1) (if 1 < k then (2:ℕ) else 1) (if 2 < k then (2:ℕ) else 1)

end TreeCounts

open TreeCounts

namespace TreeCountsChallenge

variable {V : Type*} [Fintype V] [DecidableEq V] {A G : Matrix V V ℝ}
  {p : V → ℝ} {d : V → ℕ} {h : V} {r : ℕ} {I : Type*} [Fintype I]

theorem normalized_count (hp : ∀ i, 0 < p i) (ha : Feasible p A) (h : V) :
    total p * count h A = (1 - deviation p A).det * (∏ i, p i)^2 := by sorry

theorem round_centre (h : Calibrated p d) :
    ∃ Y, Feasible p Y ∧ Whole Y ∧ energy (deviation p Y) ≤ 4 * pairs V / total p := by sorry

theorem proximity (hd : Interior d) (h : V) :
    ∃ p, Calibrated p d ∧ Realizes d (centre p) ∧
      (∀ X, Realizes d X → X ≠ centre p → count h X < count h (centre p)) ∧
      (∃ X, Winner d h X) ∧
      (∀ X, Winner d h X → ∀ i j, |X i j - centre p i j| ≤ 18 * pairs V) := by sorry

theorem displacement {h : V} (hc : Calibrated p d) (ha : Winner d h A)
    (ht : 72 * pairs V ≤ total p) :
    ∃ r : V × Bool → ℕ, Function.Injective r ∧ (∀ i, r i < 2 * Fintype.card V) ∧
      (∑ i, ∑ j, |(r (i,true) : ℝ)-r (j,false)| * |A i j - centre p i j|) ≤
        64 * Fintype.card V * pairs V := by sorry

theorem no_perturbation (ha : Minimizes d h A) (hp : 0 < count h A)
    (hg : G.IsHermitian) (hw : Whole G) (hz : ∀ i, ∑ j, G i j = 0)
    (hb : ∀ i j, |G i j| ≤ A i j) : G = 0 := by sorry

theorem transfer {a b c e : ℝ} (ha : 0 < a) (hc : 0 < c) (he : 0 < e)
    (hab : a ≤ b) (hcb : c ≤ b) :
    let t := min a c
    quad (a-t) (b+t) (c-t) (e+t) < quad a b c e := by sorry

theorem split_iff (hh : ∀ i, d i ≤ d h) (ht : ∑ i, d i = 2*(d h+r)) :
    Split d h r ↔ ∃ S, h ∉ S ∧ Balanced d S ∧ Balanced d Sᶜ := by sorry

theorem superincreasing (hn : ¬Split d h r) :
    ∃ f : V, ∀ i, i ≠ h → i ≠ f → 2*d i ≤ r →
      ∀ S : Finset V, h ∉ S → i ∉ S → f ∉ S → (∀ j ∈ S, d j ≤ d i) →
      (∑ j ∈ S, d j) < d i := by sorry

omit [Fintype V] [DecidableEq V] in
theorem large_card {S : Finset V} (ht : (∑ j ∈ S, d j) ≤ 2*r)
    (hl : ∀ j ∈ S, r < 2*d j) : S.card ≤ 3 := by sorry

theorem triple_weight (x y z : ℝ) :
    triple (x+y) (x+z) (y+z) = x*y+x*z+y*z := by sorry

theorem triple_gap {j : I → ℕ} (hj : ∀ i, j i ≤ 3)
    (ht : ∑ i, j i = Fintype.card I) (hf : ∃ i, j i ≠ 1) :
    (21:ℝ)/16 ≤ ∏ i, penalty (j i) := by sorry

end TreeCountsChallenge
