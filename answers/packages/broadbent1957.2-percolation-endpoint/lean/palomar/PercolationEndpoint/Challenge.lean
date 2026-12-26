module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi

@[expose] public section

open Finset

namespace PercolationEndpoint

/-- The integer line with one forward bond at each vertex. -/
abbrev LineWalk (x : ℤ) (n : ℕ) :=
  {f : Fin (n+1) → ℤ // f 0 = x ∧ Function.Injective f ∧
    ∀ i : Fin n, f i.succ = f i.castSucc + 1}

def WetLine (x : ℤ) (U : ℤ → Prop) : Set ℤ :=
  {y | ∃ n, ∃ f : LineWalk x n, f.val (Fin.last n) = y ∧
    ∀ i : Fin n, U (f.val i.castSucc)}

/-- An increasing transform of the probability of success. -/
noncomputable def phi (x : ℝ) : ℝ := x / (2-x)

def miss {I : Type*} (s : Finset I) (u : I → ℝ) : ℝ :=
  ∏ i ∈ s, (1-u i)

def budget (b p : ℝ) (k : ℕ) := b * (1 + (1-p)*k)

/-- First exits are indexed by I. An unused index may have weight zero.
Only finite partial sums are needed. -/
structure ExitBound {V I : Type*} (p b : ℝ) (h : V → ℝ)
    (w : V → I → ℝ) (dest : V → I → V) (u : V → ℕ → ℝ) : Prop where
  positive : 0 < b
  parameter : p ∈ Set.Ico (0 : ℝ) 1
  floor : ∀ x, b ≤ h x
  weight : ∀ x i, w x i ∈ Set.Icc (0 : ℝ) p
  mass : ∀ x (s : Finset I), ∑ i ∈ s, w x i * h (dest x i) ≤ h x
  prob : ∀ x k, u x k ∈ Set.Icc (0 : ℝ) 1
  union : ∀ x k (z : ℝ),
    (∀ s : Finset I, 1 - miss s (fun i ↦ w x i * u (dest x i) k) ≤ z) →
    u x (k+1) ≤ z

/-- Any nonempty collection of types that contains the origins of all its
positive-weight incoming exits contains every type. -/
def Communicates {C V I : Type*} (color : V → C)
    (w : V → I → ℝ) (dest : V → I → V) : Prop :=
  ∀ P : C → Prop, (∃ c, P c) →
    (∀ x i, 0 < w x i → P (color (dest x i)) → P (color x)) →
      ∀ c, P c

/-- A finite set of walk-count types supplies a bound uniform in the source. -/
def Majorizes {C V I : Type*} (color : V → C)
    (w : V → I → ℝ) (dest : V → I → V) (f : C → ℝ) : Prop :=
  ∀ x (s : Finset I), ∑ i ∈ s, w x i * f (color (dest x i)) ≤ f (color x)

/-- Mean of a function of n independent Bernoulli bits, with true of probability p. -/
noncomputable def coinMean (p : ℝ) : (n : ℕ) → ((Fin n → Bool) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | n+1, f =>
    (1-p) * coinMean p n (fun ω ↦ f (Fin.cons false ω)) +
        p * coinMean p n (fun ω ↦ f (Fin.cons true ω))

/-- Finite cylinders approximate the union from below. The failure indicators are
decreasing and each individual success probability has the indicated upper bound. -/
def Cylinders {V I : Type*} (p : ℝ) (w : V → I → ℝ)
    (dest : V → I → V) (u : V → ℕ → ℝ) : Prop :=
  ∀ x k (z : ℝ), z < u x (k+1) →
    ∃ (n : ℕ) (s : Finset I) (F : I → (Fin n → Bool) → ℝ),
      (∀ i ∈ s, Antitone (F i) ∧ (∀ ω, 0 ≤ F i ω) ∧
        1 - w x i * u (dest x i) k ≤ coinMean p n (F i)) ∧
      z < 1 - coinMean p n (fun ω ↦ ∏ i ∈ s, F i ω)

/-- A bond label can occur in either direction. -/
def steps {V E : Type*} (arc : E → V → V → Prop) (U : E → Prop) (x y : V) :=
  ∃ e, U e ∧ arc e x y

def kept {E : Type*} (U H : E → Prop) (Z : E → Finset E) (eligible : E → Prop)
    (e : E) : Prop :=
  U e ∧ ¬(eligible e ∧ H e ∧ ∀ f ∈ Z e, U f ∧ ¬ H f)

end PercolationEndpoint

open PercolationEndpoint Relation Filter Topology
namespace PercolationEndpointChallenge

theorem unique_line (x : ℤ) (n : ℕ) : ∃! _f : LineWalk x n, True := by sorry

theorem wet_line (x : ℤ) :
    WetLine x (fun _ ↦ True) = Set.range (fun n : ℕ ↦ x + n) := by sorry

theorem infinite_line (x : ℤ) : (WetLine x (fun _ ↦ True)).Infinite := by sorry

theorem reachability {V E : Type*}
    (arc : E → V → V → Prop) (U H : E → Prop)
    (Z : E → Finset E) (eligible : E → Prop)
    (alt : ∀ e, eligible e → ∀ x y, arc e x y →
      ReflTransGen (steps arc (fun f ↦ f ∈ Z e)) x y) (x y : V) :
    ReflTransGen (steps arc (kept U H Z eligible)) x y ↔
      ReflTransGen (steps arc U) x y := by sorry

theorem disjoint_witnesses {I E : Type*} [DecidableEq E]
    (s : Finset I) (Z : I → Finset E) (B : ℕ)
    (hn : ∀ i ∈ s, (Z i).Nonempty)
    (hb : ∀ i ∈ s, (s.filter fun j ↦ ¬ Disjoint (Z i) (Z j)).card ≤ B) :
    ∃ t ⊆ s, s.card ≤ B*t.card ∧
      ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (Z i) (Z j) := by sorry

theorem retention {B b j : ℕ} {γ : ℝ} (hB : 0 < B) (hc : b ≤ B*j)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    (1-γ)^j ≤ (1-γ/B)^b := by sorry

theorem interpolation {a t s u : ℝ} {k : ℕ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hk : 0 < k) (h : t^k ≤ s*u^(k-1))
    (n b : ℕ) :
    t^n * a^b ≤ s^n * (a^k)^b + u^n := by sorry

theorem strict_block {f : ℕ → ℝ} (hn : ∀ n, 0 ≤ f n)
    (hm : ∀ i j, f (i+j) ≤ f i * f j) {N : ℕ} (hN : 0 < N) (hb : f N < 1) :
    Summable f := by sorry

theorem growth_gap {C : ℝ → ℕ → ℝ} {r a : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (ha : a ∈ Set.Ico (0 : ℝ) 1)
    (rep : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ n, ∃ l : ℕ, ∃ b : Fin l → ℕ,
      C z n = ∑ i, z^(b i) ∧
        ∀ y ∈ Set.Icc (0 : ℝ) 1, ∑ i, y^(b i) ≤ C y n)
    (sub : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ i j, C z (i+j) ≤ C z i * C z j)
    (base : ∀ u ∈ Set.Ioo (0 : ℝ) r, Summable fun n ↦ u^n * C 1 n)
    {N : ℕ} (hN : 0 < N) (zero : r^N * C 0 N < 1)
    (cont : ContinuousAt (fun z ↦ C z N) 0) :
    ∃ t ∈ Set.Ioo r 1, Summable fun n ↦ t^n * C a n := by sorry

theorem bridge_series {r f g u v : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (h : f = u + r*v) (h' : g = v + r*u) :
    u = (f-r*g)/(1-r^2) := by sorry

theorem endpoint_weights {C V I : Type*} [Fintype C] [Nonempty C]
    {color : V → C} {w : V → I → ℝ} {dest : V → I → V}
    {a : ℕ → V → I → ℝ} {f : ℕ → C → ℝ}
    (hc : Communicates color w dest)
    (hf : ∀ n c, 0 < f n c)
    (ha : ∀ n, Majorizes color (a n) dest (f n))
    (hw : ∀ x i, Tendsto (fun n ↦ a n x i) atTop (𝓝 (w x i))) :
    ∃ h : C → ℝ, ∃ b : ℝ, 0 < b ∧ (∀ c, b ≤ h c ∧ h c ≤ 1) ∧
       Majorizes color w dest h := by sorry

theorem harris {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {f g : (Fin n → Bool) → ℝ} (hf : Antitone f) (hg : Antitone g) :
    coinMean p n f * coinMean p n g ≤ coinMean p n (fun ω ↦ f ω * g ω) := by sorry

theorem harris_family {n : ℕ} {p : ℝ} {I : Type*} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (s : Finset I) (F : I → (Fin n → Bool) → ℝ)
    (hf : ∀ i ∈ s, Antitone (F i)) (h0 : ∀ i ∈ s, ∀ ω, 0 ≤ F i ω) :
    ∏ i ∈ s, coinMean p n (F i) ≤ coinMean p n (fun ω ↦ ∏ i ∈ s, F i ω) := by sorry

theorem first_exit {I : Type*} {b p : ℝ} {k : ℕ} {h w u : I → ℝ}
    (s : Finset I) (hb : 0 < b) (hp : p < 1)
    (hh : ∀ i, b ≤ h i) (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) p)
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
    (hprev : ∀ i, budget b p k * phi (u i) ≤ h i) :
    budget b p (k+1) * phi (1 - miss s (fun i ↦ w i * u i)) ≤
      ∑ i ∈ s, w i * h i := by sorry

theorem exit_rate {V I : Type*} {p b : ℝ} {h : V → ℝ}
    {w : V → I → ℝ} {dest : V → I → V} {u : V → ℕ → ℝ}
    (H : ExitBound p b h w dest u) (x : V) (k : ℕ) :
    u x k ≤ 2*h x / (h x + b*(1+(1-p)*k)) := by sorry

theorem no_infinite_exits {V I : Type*} {p b : ℝ} {h : V → ℝ}
    {w : V → I → ℝ} {dest : V → I → V} {u : V → ℕ → ℝ}
    (H : ExitBound p b h w dest u) (x : V) (v : ℝ)
    (hv : 0 ≤ v) (bound : ∀ k, v ≤ u x k) : v = 0 := by sorry

theorem cylinder_extinction {p : ℝ} {V I : Type*} {w : V → I → ℝ}
    {dest : V → I → V} {u : V → ℕ → ℝ}
    {C : Type*} [Fintype C] [Nonempty C]
    {color : V → C} {a : ℕ → V → I → ℝ} {f : ℕ → C → ℝ}
    (hc : Communicates color w dest)
    (hf : ∀ n c, 0 < f n c) (ha : ∀ n, Majorizes color (a n) dest (f n))
    (hw : ∀ x i, Tendsto (fun n ↦ a n x i) atTop (𝓝 (w x i)))
    (hp : p ∈ Set.Ico (0 : ℝ) 1) (hw' : ∀ x i, w x i ∈ Set.Icc (0 : ℝ) p)
    (hu : ∀ x k, u x k ∈ Set.Icc (0 : ℝ) 1) (H : Cylinders p w dest u)
    (x : V) (v : ℝ) (hv : 0 ≤ v) (bound : ∀ k, v ≤ u x k) :
    v = 0 := by sorry

theorem recurrent_tail {C : Type*} [Finite C] (c : ℕ → C) :
    ∃ (S : Set C) (N : ℕ), S.Nonempty ∧ (∀ n ≥ N, c n ∈ S) ∧
      ∀ P : C → Prop, (∃ x ∈ S, P x) →
        (∀ n ≥ N, P (c (n+1)) → P (c n)) → ∀ x ∈ S, P x := by sorry

end PercolationEndpointChallenge
