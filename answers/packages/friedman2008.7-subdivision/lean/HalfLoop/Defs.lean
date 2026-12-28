module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace HalfLoop

/-- A graph with a positive integral length on each reversal orbit. -/
structure Graph (V E : Type) where
  tail : E → V
  rev : E → E
  inv : Function.Involutive rev
  len : E → ℕ
  pos : ∀ e, 0 < len e
  same : ∀ e, len (rev e) = len e

variable {V E : Type}

/-- The next dart continues the walk without reversing. -/
def turn (G : Graph V E) (e f : E) : Prop :=
  G.tail (G.rev e) = G.tail f ∧ G.rev e ≠ f

/-- Weighted positive supervector bound for the nonbacktracking operator. -/
def cap [Fintype E] (G : Graph V E) (r : ℝ) : Prop :=
  ∃ x : E → ℝ, (∀ e, 0 < x e) ∧ ∀ e,
    (∑ f, if turn G e f then x f else 0) ≤ r ^ G.len e * x e

/-- Switch sheets on the prescribed darts. -/
def sheet (s i : Bool) := if s then !i else i

/-- The lifted edge has its original length. -/
def lift (G : Graph V E) (s : E → Bool) (h : ∀ e, s (G.rev e) = s e) :
    Graph (V × Bool) (E × Bool) where
  tail p := (G.tail p.1, p.2)
  rev p := (G.rev p.1, sheet (s p.1) p.2)
  inv := by
    rintro ⟨e,i⟩
    change (G.rev (G.rev e), sheet (s (G.rev e)) (sheet (s e) i)) = (e,i)
    rw [G.inv e, h e]
    cases s e <;> simp [sheet]
  len p := G.len p.1
  pos p := G.pos p.1
  same p := G.same p.1

/-- An oriented unit segment in the subdivision. -/
abbrev Segment (G : Graph V E) := Σ e : E, Fin (G.len e)

/-- Reverse a segment and reflect its index in the chain. -/
def back (G : Graph V E) (p : Segment G) : Segment G :=
  ⟨G.rev p.1, ⟨G.len p.1 - 1 - p.2.val,
    ((Nat.sub_le _ _).trans_lt (Nat.sub_lt (G.pos p.1) Nat.one_pos)).trans_eq (G.same p.1).symm⟩⟩

/-- Each internal vertex has the unordered pair of its two outgoing segment codes. -/
def origin (G : Graph V E) (p : Segment G) : V ⊕ Set (E × ℕ) :=
  if p.2.val = 0 then Sum.inl (G.tail p.1)
  else Sum.inr {(p.1, p.2.val), (G.rev p.1, G.len p.1 - p.2.val)}

/-- First segment of a dart. -/
def start (G : Graph V E) (e : E) : Segment G := ⟨e, ⟨0, G.pos e⟩⟩

/-- The ordinary unit subdivision. A fixed dart of length greater than one is excluded
in the subdivision theorem. -/
def unit (G : Graph V E) : Graph (V ⊕ Set (E × ℕ)) (Segment G) where
  tail := origin G
  rev := back G
  inv := fun p => Sigma.ext (G.inv p.1)
    ((Fin.heq_ext_iff (congrArg G.len (G.inv p.1))).2
      ((congrArg (fun n => n-1-(G.len p.1-1-p.2.val)) (G.same p.1)).trans
        (Nat.sub_sub_self ((Nat.le_pred_of_lt p.2.isLt).trans_eq Nat.pred_eq_sub_one))))
  len _ := 1
  pos _ := Nat.one_pos
  same _ := rfl

/-- The cover with its ordinary edges subdivided into unit chains. -/
def model (G : Graph V E) (s : E → Bool) (h : ∀ e, s (G.rev e) = s e) :=
  unit (lift G s h)

/-- Every reversal-fixed dart can be left unsubdivided. -/
def admissible (G : Graph V E) : Prop := ∀ e, G.rev e = e → G.len e = 1

/-- Turn sum against a vector on darts. -/
def row [Fintype E] (G : Graph V E) (x : E → ℝ) (e : E) :=
  ∑ f, if turn G e f then x f else 0

/-- Infimum of the positive rates admitting a supervector. -/
def rate [Fintype E] (G : Graph V E) :=
  sInf {r : ℝ | 0 < r ∧ cap G r}

/-- Leading data for the polynomial comparison. -/
def low (P : Polynomial ℤ) (b : ℕ) : Prop :=
  P.coeff 0 = 1 ∧ ∀ k : ℕ, 0 < k → k ≤ b → P.coeff k = 0

/-- A return polynomial with nonpositive nonconstant coefficients. -/
def negative (Q : Polynomial ℤ) : Prop :=
  Q.coeff 0 = 1 ∧ ∀ k : ℕ, 0 < k → Q.coeff k ≤ 0

end HalfLoop
