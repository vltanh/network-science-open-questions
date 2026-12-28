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

/-!
# Unit realizations of even half-loops

The finite realization theorem uses the positive supervector characterization
of the growth rate. The additional results support the lower bound for the
size of a replacement at a single vertex. The extremal graph argument, the
identification with walk growth, and the extension to infinite graphs are
manuscript proofs.
-/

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

open HalfLoop

namespace HalfLoopChallenge

theorem liftTurn {V E : Type} (G : Graph V E) (s : E → Bool)
    (h : ∀ e, s (G.rev e) = s e) (e f : E) (i j : Bool) :
    turn (lift G s h) (e,i) (f,j) ↔ turn G e f ∧ j = sheet (s e) i := by sorry

theorem liftRow {V E : Type} [Fintype E] (G : Graph V E) (s : E → Bool)
    (h : ∀ e, s (G.rev e) = s e) (x : E × Bool → ℝ) (e : E) (i : Bool) :
    row (lift G s h) x (e,i) = row G (fun f => x (f, sheet (s e) i)) e := by sorry

theorem lifting {V E : Type} [Fintype E] (G : Graph V E) (s : E → Bool)
    (h : ∀ e, s (G.rev e) = s e) (r : ℝ) :
    cap (lift G s h) r ↔ cap G r := by sorry

theorem innerTurn {V E : Type} (G : Graph V E) (ha : admissible G)
    (e : E) (i : Fin (G.len e)) (hi : i.val + 1 < G.len e) (q : Segment G) :
    turn (unit G) ⟨e,i⟩ q ↔ q = ⟨e, ⟨i.val+1, hi⟩⟩ := by sorry

theorem endTurn {V E : Type} (G : Graph V E) (e : E)
    (i : Fin (G.len e)) (hi : i.val + 1 = G.len e) (f : E) (j : Fin (G.len f)) :
    turn (unit G) ⟨e,i⟩ ⟨f,j⟩ ↔ j.val = 0 ∧ turn G e f := by sorry

theorem innerRow {V E : Type} [Fintype E] (G : Graph V E) (ha : admissible G)
    (x : Segment G → ℝ) (e : E) (i : Fin (G.len e)) (hi : i.val + 1 < G.len e) :
    row (unit G) x ⟨e,i⟩ = x ⟨e, ⟨i.val+1,hi⟩⟩ := by sorry

theorem endRow {V E : Type} [Fintype E] (G : Graph V E)
    (x : Segment G → ℝ) (e : E) (i : Fin (G.len e)) (hi : i.val + 1 = G.len e) :
    row (unit G) x ⟨e,i⟩ = row G (fun f => x (start G f)) e := by sorry

theorem subdivision {V E : Type} [Fintype E] (G : Graph V E)
    (ha : admissible G) (r : ℝ) (hr : 0 < r) :
    cap (unit G) r ↔ cap G r := by sorry

theorem unlock {V E : Type} (G : Graph V E) (s : E → Bool)
    (h : ∀ e, s (G.rev e) = s e)
    (hs : ∀ e, G.rev e = e → 1 < G.len e → s e = true) :
    admissible (lift G s h) := by sorry

theorem realization {V E : Type} [Fintype E] (G : Graph V E) (s : E → Bool)
    (h : ∀ e, s (G.rev e) = s e)
    (hs : ∀ e, G.rev e = e → 1 < G.len e → s e = true) :
    (∀ p, (model G s h).len p = 1) ∧
    (∀ r : ℝ, 0 < r → (cap (model G s h) r ↔ cap G r)) ∧
    rate (model G s h) = rate G := by sorry

theorem anchored (a b c d : ℕ) (hp : a = b + c) (hs : b^2 + c^2 ≤ d) :
    a^2 ≤ 2*d := by sorry

theorem cubicNorm (x y z : ℂ) :
    ‖y+z‖^2 + ‖x+z‖^2 + ‖x+y‖^2 =
    ‖x‖^2 + ‖y‖^2 + ‖z‖^2 + ‖x+y+z‖^2 := by sorry

theorem rootTest (x y z u v w : ℂ) (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (hw : ‖w‖ < 1)
    (hx : u*x = y+z) (hy : v*y = x+z) (hz : w*z = x+y) : False := by sorry

theorem lowMul (P R : Polynomial ℤ) (b : ℕ) (hp : low P b) (k : ℕ) (hk : k ≤ b) :
    (P*R).coeff k = R.coeff k := by sorry

theorem rigidity (P Q : Polynomial ℤ) (L : ℕ) (hL : 1 ≤ L)
    (hp : low P (L+1)) (hq : negative Q) (hp' : P.leadingCoeff = -2)
    (hq' : Q.leadingCoeff = -2) (hd : Q.natDegree ≤ P.natDegree + L)
    (hdiv : P ∣ (1 + Polynomial.X) * Q) : Q = P := by sorry

theorem powers (L n w e b : ℕ) (hn : L+5 ≤ n) (he : 2*e < b*(2*n-1))
    (hw : w^(2*n-1) ≤ 3^(2*e)) : w < 3^b := by sorry

theorem sizes (L n m : ℕ) (hn : L+5 ≤ n) (hm : m = 2*n+1) :
    2*(m+L) < 3*(2*n-1) ∧ 2*(2*m+L) < 5*(2*n-1) ∧
    2*(m+L) ≤ 4*n+2*L+2 := by sorry

theorem passage (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hx : 1 - a*b - a*x - b*x - 2*a*b*x = 0)
    (hy : 1 - a*b - a*y - b*y - 2*a*b*y = 0) : x = y := by sorry

theorem forced (a b c d T L p m e : ℕ)
    (ha : Odd a) (hb : Odd b) (hc : Odd c) (hd : Odd d)
    (hl : Even L) (ht : T + L = 2*p)
    (hm : a+b+2 = 2*m) (he : 2*e = 2*p+c+d+2)
    (h : ([c,d,T] : List ℕ).Perm [a,b,L]) :
    T = L ∧ p = L ∧ e = m + L ∧ (c = a ∧ d = b ∨ c = b ∧ d = a) := by sorry

end HalfLoopChallenge
