module

public import StarGap.IncidenceDefs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarGap

variable {B R M E Ω : Type}

/-- A finite sample of long blocks and the bridges between them. -/
abbrev BlockSample (B R : Type) (n : ℕ) :=
  (Fin (n+1) → B) × (Fin n → R)

/-- A finite law conditioned on an event of positive probability. -/
def conditioned (S : Finset Ω) (w : Ω → ℝ) (A : Ω → Prop) (x : Ω) : ℝ :=
  w x * hit (A x) / eventMass S w A

/-- Ambient sample space. The restrictions on the increments enter through the weights. -/
def blockSpace (n : ℕ) (U : Finset B) (V : Finset R) : Finset (BlockSample B R n) :=
  (Fintype.piFinset fun _ : Fin (n+1) => U) ×ˢ (Fintype.piFinset fun _ : Fin n => V)

/-- Condition the long blocks independently. Given the blocks, condition each bridge
on acceptance by its two adjacent blocks. -/
def blockLaw (n : ℕ) (U : Finset B) (V : Finset R) (b : B → ℝ) (r : R → ℝ)
    (good : B → Prop) (accept : B → B → R → Prop) (ω : BlockSample B R n) : ℝ :=
  (∏ i, conditioned U b good (ω.1 i)) *
    ∏ i, conditioned V r (accept (ω.1 i.castSucc) (ω.1 i.succ)) (ω.2 i)

/-- The mark at an earlier time is listed before a mark at a later time. -/
def orderedCost (K : M → M → ℝ) : (M → ℝ) → List M → ℝ
  | _, [] => 1
  | f, m :: L => f m * orderedCost K (K m) L

/-- The first mark has weight f. Each later mark has the transition weight K
from the previous mark. -/
def markCost [LinearOrder M] (f : M → ℝ) (K : M → M → ℝ) (A : Finset M) : ℝ :=
  orderedCost K f (A.sort (· ≤ ·))

/-- Simultaneous occurrence of marks in a prescribed finite list. -/
def allMarked (mark : Ω → M → Prop) (S : Finset M) (ω : Ω) : Prop :=
  ∀ m ∈ S, mark ω m

def marked (mark : Ω → M → Prop) (A : Finset M) (ω : Ω) : Finset M :=
  A.filter (mark ω)

/-- Every common unoriented edge is named by exactly one realized mark. -/
def describes (A : Finset M) (mark : Ω → M → Prop) (edge : M → E)
    (P : Finset E) (Q : Ω → Finset E) (ω : Ω) : Prop :=
  (marked mark A ω).image edge = P ∩ Q ω ∧ Set.InjOn edge ↑(marked mark A ω)

/-- Joint contact estimates for a finite path sample. -/
def contactBound [LinearOrder M] (S : Finset Ω) (w : Ω → ℝ)
    (A : Finset M) (mark : Ω → M → Prop) (f : M → ℝ) (K : M → M → ℝ) : Prop :=
  ∀ L ∈ A.powerset, eventMass S w (allMarked mark L) ≤ markCost f K L

/-- Uniform control of the first-contact and transition row sums. -/
def rowBound (A : Finset M) (f : M → ℝ) (K : M → M → ℝ) (F L : ℝ) : Prop :=
  (∀ m ∈ A, 0 ≤ f m) ∧ (∀ m ∈ A, ∀ m' ∈ A, 0 ≤ K m m') ∧
  (∑ m ∈ A, f m) ≤ F ∧ ∀ m ∈ A, (∑ m' ∈ A, K m m') ≤ L

end StarGap
