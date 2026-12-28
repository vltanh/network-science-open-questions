module

public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# A recurrence for strongly connected cubic multidigraphs

Inject incoming slots into outgoing slots. Signed inclusion and
exclusion on source components and the component of a marked vertex
give triangular recurrences on vertex counts. At equal type counts
the injections are bijections and the graph has total degree three.
-/

@[expose] public section
open Function Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace StrongCubic

/-- False labels a vertex with two outgoing slots. True labels one with two incoming slots. -/
abbrev Vertex := ℕ × Bool

abbrev Slot := Vertex × Bool
abbrev Vertices := Finset Vertex

/-- Vertices of one specified type. -/
def species (c : Bool) (V : Vertices) := V.filter (fun v => v.2 = c)

/-- Every vertex gets the first slot. Those of the specified type get another. -/
def slots (c : Bool) (V : Vertices) : Finset Slot :=
  V.image (fun v => (v,false)) ∪ (species c V).image (fun v => (v,true))

abbrev heads := slots true
abbrev tails := slots false

/-- Each incoming slot is paired to a different outgoing slot. -/
abbrev Pairing (V : Vertices) := ↥(heads V) ↪ ↥(tails V)

/-- All arcs ending in the set start there. -/
def Closed {V : Vertices} (f : Pairing V) (U : Vertices) : Prop :=
  ∀ i : ↥(heads V), i.val.1 ∈ U → (f i).val.1 ∈ U

/-- A source component is minimal among nonempty sets closed to incoming arcs. -/
def Source (C : Vertices → Prop) (U : Vertices) : Prop :=
  U.Nonempty ∧ C U ∧ ∀ W ⊆ U, W.Nonempty → C W → U ⊆ W

/-- All source components contained in a vertex set. -/
def atoms (C : Vertices → Prop) (U : Vertices) :=
  U.powerset.filter (Source C)

/-- Signed weight of a union of source components, zero for other sets. -/
def charge (C : Vertices → Prop) (U : Vertices) : ℤ :=
  if (atoms C U).biUnion id = U then (-1)^(atoms C U).card else 0

/-- Total signed weight for the given labels. -/
def signed (V : Vertices) : ℤ := ∑ f : Pairing V, charge (Closed f) V

/-- Number of strongly connected pairings, with the empty graph excluded. -/
def strong (V : Vertices) : ℤ :=
  ∑ f : Pairing V, if Source (Closed f) V then (1 : ℤ) else 0

/-- Number of vertices in a type. -/
abbrev splits (V : Vertices) := (species false V).card
abbrev merges (V : Vertices) := (species true V).card

/-- The number of label choices. -/
def ways (a b u v : ℕ) : ℤ := (a.choose u : ℤ) * b.choose v

/-- Number of extensions of a fixed pairing on a closed subset. -/
def extCount (a b u v : ℕ) : ℤ :=
  ((2*a+b-(u+2*v)).descFactorial (a+2*b-(u+2*v)) : ℤ)

/-- Iteration by total number of vertices computes the signed counts. -/
def signedStep : ℕ → ℕ → ℕ → ℤ
  | 0 => fun _ _ => 0
  | k+1 => fun a b => if a+b = 0 then 1 else
      -∑ u ∈ range (a+1), ∑ v ∈ range (b+1),
        if u+v < a+b then ways a b u v * signedStep k u v * extCount a b u v else 0

def table (a b : ℕ) : ℤ := signedStep (a+b+1) a b

/-- Removing the block of a marked vertex gives an exact integer division. -/
def strongStep : ℕ → ℕ → ℕ → ℤ
  | 0 => fun _ _ => 0
  | k+1 => fun a b => if a+b = 0 then 0 else
      -table a b - (∑ u ∈ range (a+1), ∑ v ∈ range (b+1),
        if u+v < a+b then ways a b u v * (u+v : ℤ) * strongStep k u v *
          table (a-u) (b-v) else 0) / (a+b : ℤ)

def count (a b : ℕ) : ℤ := strongStep (a+b+1) a b

end StrongCubic
-- END SHARED DEFINITIONS

open StrongCubic
open scoped Classical

namespace StrongCubicChallenge

theorem cancellation {V : Vertices} (f : Pairing V) (h : V.Nonempty) :
    ∑ U ∈ V.powerset, charge (Closed f) U = 0 := by sorry

theorem marked {V : Vertices} (f : Pairing V) :
    -(V.card : ℤ) * charge (Closed f) V =
    ∑ U ∈ V.powerset,
      if Source (Closed f) U then (U.card : ℤ) * charge (Closed f) (V \ U) else 0 := by sorry

theorem extendSum {V U : Vertices} (h : U ⊆ V) :
    (∑ f : Pairing V, charge (Closed f) U) =
      signed U * extCount (splits V) (merges V) (splits U) (merges U) := by sorry

theorem blockSum {V U : Vertices} (h : U ⊆ V) :
    (∑ f : Pairing V, if Source (Closed f) U then charge (Closed f) (V \ U) else 0) =
      strong U * signed (V \ U) := by sorry

theorem sourceRow (V : Vertices) (h : V.Nonempty) :
    (∑ U ∈ V.powerset, signed U *
      extCount (splits V) (merges V) (splits U) (merges U)) = 0 := by sorry

theorem blockRow (V : Vertices) :
    -(V.card : ℤ) * signed V =
    ∑ U ∈ V.powerset, (U.card : ℤ) * strong U * signed (V \ U) := by sorry

theorem groupLabels (V : Vertices) (g : ℕ → ℕ → ℤ) :
    (∑ U ∈ V.powerset, g (splits U) (merges U)) =
      ∑ u ∈ range (splits V+1), ∑ v ∈ range (merges V+1),
        ways (splits V) (merges V) u v * g u v := by sorry

theorem signedCounts (V : Vertices) : signed V = table (splits V) (merges V) := by sorry

theorem strongCounts (V : Vertices) : strong V = count (splits V) (merges V) := by sorry

theorem cubic (V : Vertices) {r : ℕ} (hu : splits V = r) (hv : merges V = r) :
    count r r = ((Finset.univ.filter
      (fun f : ↥(heads V) ≃ ↥(tails V) => Source (Closed f.toEmbedding) V)).card : ℤ) := by sorry

theorem diagonal (V : Vertices) {r : ℕ} (hu : splits V = r) (hv : merges V = r) :
    -(r : ℤ) * table r r =
      ∑ u ∈ range (r+1), ways r r u u * u * count u u * table (r-u) (r-u) := by sorry

end StrongCubicChallenge
