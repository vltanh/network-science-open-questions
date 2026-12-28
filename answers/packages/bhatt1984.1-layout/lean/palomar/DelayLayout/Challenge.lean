module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Finite bounds on short paths past disjoint bars

A moving family of tests on finite sets measures local contrasts.
The path bound assumes a trace with a controlled sum of squared
increments at each large step. The grid supplies these traces
through the geometric argument in the paper.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DelayLayout

/-- A profile is an average of translated values at the finer scale.
The translations may vary with scale. -/
structure Profile (X : Type) where
  u : ℕ → X → ℝ
  move : ℕ → Fin 4 → Equiv.Perm X
  mean : ∀ k x, ∑ a, u k (move k a x) = 4 * u (k+1) x
  bound : ∀ x, |u 0 x| ≤ 1

variable {X I : Type}

def energy [Fintype X] (p : Profile X) (k : ℕ) : ℝ := ∑ x, (p.u k x)^2

def contrast (p : Profile X) (k : ℕ) (x : X) : ℝ :=
  ∑ a, (p.u k (p.move k a x) - p.u (k+1) x)^2

/-- Tests use translated, weighted profile contrasts. -/
structure Tests (X I : Type) where
  profile : I → Profile X
  shift : I → ℕ → Equiv.Perm X
  weight : I → ℝ
  nonneg : ∀ i, 0 ≤ weight i

def score [Fintype I] (b : Tests X I) (x : X) (k : ℕ) : ℝ :=
  ∑ i, b.weight i * contrast (b.profile i) k (b.shift i k x)

/-- Duplicate each half of an interval to give four entries. -/
def halves (a b : ℝ) (i : Fin 4) : ℝ := if i.val < 2 then a else b

/-- Distances from a fixed origin along a finite path, with a bound
on each outward step. Values past the final vertex may be constant. -/
structure Journey where
  d : ℕ → ℝ
  bound : ℕ → ℝ
  base : ℝ
  t : ℕ → ℕ
  start : d 0 = 0
  step : ∀ i, d (i+1) - d i ≤ bound i
  pos : 0 < base

def radius (r : Journey) (k : ℕ) : ℝ := r.base * 2^k

def first (r : Journey) (k : ℕ) : Prop :=
  radius r k ≤ r.d (r.t k) ∧ ∀ i < r.t k, r.d i < radius r k

def jump (r : Journey) (L k : ℕ) : Prop :=
  ∃ i < r.t (k+1), r.d i < 2 * radius r k ∧
    radius r k ≤ ((L : ℝ) + 1) * r.bound i

/-- A trace of length J+1 with a large excursion relative to the mesh
and squared increments controlled by the local score. -/
def rough (J : ℕ) (M c : ℝ) : Prop :=
  ∃ v : ℕ → ℝ, 1 ≤ 16 * M * |v (J+1) - v 0| ∧
    ∑ j ∈ range (J+1), (v (j+1) - v j)^2 ≤ 2 * c

/-- Offsets for the quadrants of a doubled square. -/
def corner [AddCommGroup X] (v w : X) (a : Fin 4) : X :=
  if a.val = 0 then 0 else if a.val = 1 then v else if a.val = 2 then w else v+w

end DelayLayout

open DelayLayout

namespace DelayLayoutChallenge

theorem telescope {X : Type} [Fintype X] (p : Profile X) (P : ℕ) :
    ∑ k ∈ range P, ∑ x, contrast p k x = 4 * (energy p 0 - energy p P) := by sorry

theorem budget {X I : Type} [Fintype X] [Fintype I] (b : Tests X I)
    (F : Finset X) (P : ℕ) :
    ∑ x ∈ F, ∑ k ∈ range P, score b x k ≤
      4 * (Fintype.card X : ℝ) * ∑ i, b.weight i := by sorry

theorem chord (a b c : ℝ) :
    ∑ i : Fin 4, (halves (b-a) (c-b) i - (c-a)/2)^2 = 4 * (b - (a+c)/2)^2 := by sorry

theorem fit {a b c d m e : ℝ} (h₁ : |m - (a+d)/2| ≤ e)
    (h₂ : |m - (b+c)/2| ≤ e) :
    ∃ v w : ℝ, |a - (m-v-w)| ≤ e ∧ |b - (m+v-w)| ≤ e ∧
      |c - (m-v+w)| ≤ e ∧ |d - (m+v+w)| ≤ e := by sorry

theorem midpoint {a b c A C e t : ℝ} (ha : |a-A| ≤ e) (hc : |c-C| ≤ e)
    (hb : |b-(a+c)/2| ≤ t) : |b-(A+C)/2| ≤ e+t := by sorry

theorem crossing {Y : Type} (lo hi owner : Finset Y)
    (hcount : (lo ∪ hi).card + 1 < lo.card + hi.card) (hone : owner.card ≤ 1)
    (x y : Y → ℝ → ℝ) {a r : ℝ} (hr : 5*a < r)
    (hc : ∀ i ∈ lo ∩ hi, ContinuousOn (y i) (Set.Icc 0 1))
    (hends : ∀ i ∈ lo ∩ hi, y i 0 < 0 ∧ 0 < y i 1)
    (hstart : ∀ i ∈ lo ∩ hi, |x i 0| ≤ 2*a)
    (htravel : ∀ i ∈ lo ∩ hi, ∀ t ∈ Set.Icc (0 : ℝ) 1, |x i t - x i 0| ≤ 3*a) :
    ∃ i ∈ lo ∩ hi, i ∉ owner ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1, |x i t| < r ∧ y i t = 0 := by sorry

theorem passage {r : Journey} {L k : ℕ} (ha : first r k)
    (hb : first r (k+1)) (ht : r.t (k+1) ≤ r.t k + L) : jump r L k := by sorry

theorem excursion {J : ℕ} {M c : ℝ} (hm : 0 < M) (h : rough J M c) :
    1 ≤ 512 * M^2 * ((J : ℝ)+1) * c := by sorry

theorem obstruction {X I : Type} [Fintype X] [Fintype I] (b : Tests X I)
    (F : Finset X) (r : X → Journey) {P L J : ℕ} {M : ℝ} (hm : 0 < M)
    (ht : ∀ x ∈ F, ∀ k ≤ P, first (r x) k)
    (hs : ∀ x ∈ F, 2 * (r x).t P ≤ (L+1)*P)
    (hd : ∀ x ∈ F, ∀ k < P, jump (r x) L k → rough J M (score b x k)) :
    (P : ℝ) * F.card ≤ 4096 * (Fintype.card X : ℝ) * (∑ i, b.weight i) *
      M^2 * ((J : ℝ)+1) := by sorry

theorem squareBound {X I : Type} [Fintype X] [Fintype I] (b : Tests X I)
    (F : Finset X) (r : X → Journey) {P L J p H : ℕ} {M : ℝ} (hm : 0 < M)
    (hj : 1 ≤ J) (hp : p ≤ 2 * P) (hl : 4 * H ≤ L * p)
    (hf : 0 < F.card) (hx : Fintype.card X ≤ 32 * F.card)
    (hw : ∑ i, b.weight i ≤ 13 * (J : ℝ))
    (ht : ∀ x ∈ F, ∀ k ≤ P, first (r x) k)
    (hs : ∀ x ∈ F, (r x).t P ≤ H)
    (hd : ∀ x ∈ F, ∀ k < P, jump (r x) L k → rough J M (score b x k)) :
    (p : ℝ) ≤ 2^23 * M^2 * (J : ℝ)^2 := by sorry

theorem slopes {X : Type} [AddCommGroup X] (f : X → ℝ) (v : X)
    (hb : ∀ x, |f (x+v) - f x| ≤ 1) :
    ∃ p : Profile X, (∀ k x, p.u k x = (f (x + (2^k : ℕ) • v) - f x) / 2^k) ∧
      ∀ k x, (2^k : ℝ)^2 * contrast p k x =
        4 * (f (x + (2^k : ℕ) • v) - (f x + f (x + (2^(k+1) : ℕ) • v))/2)^2 := by sorry

theorem squares {X : Type} [AddCommGroup X] (f : X → ℝ) (v w : X)
    (hb : ∀ x, |f x| ≤ 1) :
    ∃ p : Profile X, (∀ k x, p.u k x =
      (∑ i ∈ range (2^k), ∑ j ∈ range (2^k), f (x + i • v + j • w)) / 4^k) ∧
      ∀ k a, p.move k a = Equiv.addRight ((2^k : ℕ) • corner v w a) := by sorry

end DelayLayoutChallenge
