module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Clique subdivisions just above the random graph transition

A graph on n vertices is a subset of the unordered pairs. A model maps
distinct target vertices to distinct roots and joins each adjacent pair
by a simple path. Its length bound applies to every edge separately.

The graph process uses a uniform ordering. A vertex contributes to supply
at degree d exactly when it belongs to the full core and has at least d
neighbors there. Histogram coordinate i counts core degree i+4.

The parameter z solves z = (1+ε)(1-exp(-z)). Static path bounds use
2 log(n z³)/z. At a first step m they use z = 2(2m/n-1).
The limiting counts come from independent sequences of exponential gaps.
The process estimate matches paths by an increasing change of time on
each compact interval with left endpoint at most zero.
-/

@[expose] public section

namespace CliqueSubdivisions

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n k L : ℕ}

/-- Neighbours in a specified vertex set. -/
def nbr (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  S.filter (G.Adj v)

/-- The induced subgraph on S has minimum degree at least two. -/
def Thick (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, 2 ≤ (nbr G S x).card

/-- Union of all induced subgraphs of minimum degree at least two. -/
def core (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  univ.filter fun x => ∃ S : Finset (Fin n), x ∈ S ∧ Thick G S

/-- The number of core vertices of core degree at least d. -/
def supply (G : SimpleGraph (Fin n)) (d : ℕ) : ℕ :=
  ((core G).filter fun i => d ≤ (nbr G (core G) i).card).card

/-- Target degree and its upper tail, using all vertices of the target. -/
def deg (H : SimpleGraph (Fin k)) (i : Fin k) : ℕ :=
  (nbr H univ i).card

def demand (H : SimpleGraph (Fin k)) (d : ℕ) : ℕ :=
  (univ.filter fun i => d ≤ deg H i).card

/-- A simple path parameterized by integer time up to its length. -/
structure Route (G : SimpleGraph (Fin n)) (x y : Fin n) (L : ℕ) where
  len : ℕ
  pos : 0 < len
  bound : len ≤ L
  atStep : ℕ → Fin n
  start : atStep 0 = x
  finish : atStep len = y
  adj : ∀ t, t < len → G.Adj (atStep t) (atStep (t+1))
  inj : ∀ t u, t ≤ len → u ≤ len → atStep t = atStep u → t = u

def Interior {G : SimpleGraph (Fin n)} {x y : Fin n} (p : Route G x y L) (v : Fin n) : Prop :=
  ∃ t, 0 < t ∧ t < p.len ∧ p.atStep t = v

/-- A system of paths for the ordered edges. One can use either orientation
of an undirected edge. Paths belonging to different edges have disjoint interiors. -/
structure Model (H : SimpleGraph (Fin k)) (G : SimpleGraph (Fin n)) (L : ℕ) where
  root : Fin k ↪ Fin n
  path : ∀ i j, H.Adj i j → Route G (root i) (root j) L
  clear : ∀ i j (h : H.Adj i j) v, Interior (path i j h) v → ∀ u, v ≠ root u
  separate : ∀ i j u w (h : H.Adj i j) (h' : H.Adj u w) v,
    Interior (path i j h) v → Interior (path u w h') v →
      (i = u ∧ j = w) ∨ (i = w ∧ j = u)

/-- Existence of a subdivision with each path of length at most L. -/
def Contains (H : SimpleGraph (Fin k)) (G : SimpleGraph (Fin n)) (L : ℕ) : Prop :=
  Nonempty (Model H G L)

/-- First index with the indicated property. -/
def First (P : ℕ → Prop) (m : ℕ) : Prop := P m ∧ ∀ i < m, ¬ P i

/-- Probability mass in a finite experiment. -/
def prob {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (E : Ω → Prop) : ℝ :=
  ∑ x, if E x then w x else 0

/-- Probability of at least k arrivals with the given Poisson mean. -/
def tail (rate : ℝ) (k : ℕ) : ℝ :=
  1 - ∑ j ∈ range k, Real.exp (-rate) * rate ^ j / j.factorial

end

end CliqueSubdivisions

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {n k : ℕ}

/-- An edge index records an unordered pair of distinct vertices. -/
def edgeLabels (n : ℕ) :
    Fin (n.choose 2) ≃ ↥((univ : Finset (Fin n)).powersetCard 2) :=
  Fintype.equivOfCardEq (by simp)

abbrev EdgeSet (n : ℕ) := Finset (Fin (n.choose 2))
abbrev Ordering (n : ℕ) := Equiv.Perm (Fin (n.choose 2))

def host (S : EdgeSet n) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ∃ e ∈ S, (edgeLabels n e).val = {x,y}
  symm := ⟨by
    rintro x y ⟨h,e,he,heq⟩
    exact ⟨h.symm,e,he,heq.trans (pair_comm x y)⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

/-- The edge set after exactly m steps, constant beyond exhaustion. -/
def reveal (π : Equiv.Perm (Fin n)) (m : ℕ) : Finset (Fin n) :=
  (univ.filter fun i : Fin n => i.val < m).image π

def uniformOrder (_π : Equiv.Perm (Fin n)) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹

/-- Mass of an individual edge set in the independent experiment. -/
def independent (p : ℝ) (S : Finset (Fin n)) : ℝ :=
  p ^ S.card * (1-p) ^ (n-S.card)

def width (n D : ℕ) : ℝ := (n : ℝ) ^ (1 - 1 / (D : ℝ))

def rescaled (n D : ℕ) (m : ℝ) : ℝ := (2*m-n) / width n D

def intensity (D : ℕ) (t : ℝ) : ℝ := (2 * max t 0)^D / D.factorial

def hubs (D b : ℕ) (S : EdgeSet n) : Prop := b ≤ supply (host S) D

def occurs (H : SimpleGraph (Fin k)) (S : EdgeSet n) : Prop :=
  ∃ l, Contains H (host S) l

def arrives (P : EdgeSet n → Prop) (π : Ordering n) (m : ℕ) : Prop :=
  First (fun i => P (reveal π i)) m

def byTime (D : ℕ) (P : EdgeSet n → Prop) (π : Ordering n) (t : ℝ) : Prop :=
  ∃ m, arrives P π m ∧ rescaled n D m ≤ t

/-- The Poisson mass at a nonnegative integer. -/
def poissonAtom (a : ℝ) (k : ℕ) := Real.exp (-a) * a^k / k.factorial

/-- A vector of independent counts, with no bound on their sum. -/
def poissonVector {R : ℕ} (a : Fin R → ℝ) (y : Fin R → ℕ) :=
  ∏ i, poissonAtom (a i) (y i)

def variation {Ω : Type} (p q : Ω → ℝ) := (∑' y, |p y - q y|) / 2

/-- The Poisson product assigns mass only to finitely supported histograms. -/
def poissonSequence (a : ℕ → ℝ) (y : ℕ → ℕ) : ℝ :=
  if h : ∃ R, ∀ i ≥ R, y i = 0 then
    Real.exp (-(∑' i, a i)) * ∏ i ∈ range (Nat.find h), a i ^ y i / (y i).factorial
  else 0

def degreeRates (n : ℕ) (ζ : ℝ) (i : ℕ) := (n:ℝ) * poissonAtom ζ (i+4)

/-- Core degree exactly i+4. -/
def coreCounts (S : EdgeSet n) (i : ℕ) :=
  ((core (host S)).filter fun v => (nbr (host S) (core (host S)) v).card = i+4).card

def graphMass (w : EdgeSet n → ℝ) (y : ℕ → ℕ) := prob w (fun S => coreCounts S = y)

/-- The normalized excess at step m for a demand of b vertices of degree at least D. -/
def growthScale (n D b : ℕ) (m : ℝ) : ℝ :=
  D * Real.sqrt b * ((2*m/n - 1) / (((D.factorial:ℝ)*b/n)^(1/(D:ℝ))/2) - 1)

namespace Bare

/-- Uniform graph law after m edge arrivals. -/
def prefixMass (n m : ℕ) (S : EdgeSet n) :=
  prob uniformOrder (fun π : Ordering n => reveal π m = S)

/-- Independent edges at mean parameter z/(1−exp(−z)), or the fixed step with
twice its edge count equal to n times this parameter. -/
def AtParameter (n : ℕ) (z : ℝ) (w : EdgeSet n → ℝ) : Prop :=
  w = independent (z / ((n:ℝ)*(1 - Real.exp (-z)))) ∨
    ∃ m : ℕ, 2*(m:ℝ) = n*(z/(1 - Real.exp (-z))) ∧ w = prefixMass n m

def surplusScale (n : ℕ) (z : ℝ) := (n:ℝ)*z^3
def reach (n : ℕ) (z : ℝ) := 2*Real.log (surplusScale n z)/z
def roots (n : ℕ) (z δ : ℝ) := ⌊(surplusScale n z)^(δ/16)⌋₊

def close {n : ℕ} (B J : ℕ) (S : EdgeSet n) : Prop :=
  let G := host S
  ∃ d : ℕ, 3 ≤ d ∧ supply G d ≤ B ∧ ∃ x y, x ∈ core G ∧ y ∈ core G ∧ x ≠ y ∧
    d ≤ (nbr G (core G) x).card ∧ d ≤ (nbr G (core G) y).card ∧ Nonempty (Route G x y J)

/-- Maximum order of a complete graph admitting a subdivision. -/
def tcl {n : ℕ} (S : EdgeSet n) :=
  Nat.findGreatest (fun k => occurs (⊤ : SimpleGraph (Fin k)) S) n

def Λ (n : ℕ) (z : ℝ) (d : ℕ) : ℝ := n * tail z d

end Bare

namespace GrowingPivot.Bracket

def stepZ (n m : ℕ) : ℝ := 2 * (2 * (m:ℝ) / n - 1)

end GrowingPivot.Bracket

namespace Arrival

variable {m : ℕ}

/-- Observations in degree order, in increasing time within each degree. -/
structure Schedule (D : Fin (m+1) → ℕ) (t : Fin (m+1) → ℝ) : Prop where
  valid : ∀ i, 4 ≤ D i
  order : Monotone D
  positive : ∀ i, 0 < t i
  sorted : ∀ i j, i ≤ j → D i = D j → t i ≤ t j

namespace Exponential

open MeasureTheory ProbabilityTheory

/-- Independent streams indexed by degree and waiting time. -/
abbrev Ω := ℕ × ℕ → ℝ

local instance unitProbability : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

def law : Measure Ω :=
  Measure.infinitePi (fun _ : ℕ × ℕ => expMeasure 1)

instance : IsProbabilityMeasure law := by unfold law; infer_instance

/-- The first gap in stream d has index zero. -/
def gap (d i : ℕ) (ω : Ω) := ω (d,i)

/-- Time of arrival b on the unit intensity scale, with arrival zero at the origin. -/
def Γ (d b : ℕ) (ω : Ω) := ∑ i ∈ range b, gap d i ω

/-- Number of arrivals up to and including t, with value zero if the clock fails to escape. -/
def count (d : ℕ) (t : ℝ) (ω : Ω) :=
  if h : ∃ k : ℕ, intensity d t < Γ d (k+1) ω then Nat.find h else 0

end Exponential

open Exponential

/-- Inverse integrated intensity applied to the arrival of rank b. -/
def lag (d b : ℕ) (ω : Ω) := ((d.factorial:ℝ)*Γ d b ω)^((d:ℝ)⁻¹)/2

end Arrival

end

end CliqueSubdivisions

namespace CliqueSubdivisionsChallenge

open CliqueSubdivisions Finset Filter Topology
open Bare Arrival GrowingPivot.Bracket MeasureTheory ProbabilityTheory
open CliqueSubdivisions.Arrival.Exponential
open scoped BigOperators Classical

variable {n k : ℕ}

theorem fixed_clique_limit (D : ℕ) (hD : 4 ≤ D)
    (m : ℕ → ℕ) :
    let scale := fun n => rescaled n D (m n)
    let q := fun n => prob uniformOrder (fun π : Ordering n =>
      occurs (⊤ : SimpleGraph (Fin (D+1))) (reveal π (m n)))
    (∀ t : ℝ, Tendsto scale atTop (𝓝 t) → Tendsto q atTop (𝓝 (tail (intensity D t) (D+1)))) ∧
    (Tendsto scale atTop atBot → Tendsto q atTop (𝓝 0)) ∧
    (Tendsto scale atTop atTop → Tendsto q atTop (𝓝 1)) := by sorry

theorem independent_clique_limit (D : ℕ) (hD : 4 ≤ D)
    (p : ℕ → ℝ) (hprob : ∀ n, p n ∈ Set.Icc (0:ℝ) 1) :
    let scale := fun n : ℕ => ((n:ℝ)*p n-1) * (n:ℝ)^(1/(D:ℝ))
    let q := fun n => prob (independent (p n)) (occurs (n := n) (⊤ : SimpleGraph (Fin (D+1))))
    (∀ t : ℝ, Tendsto scale atTop (𝓝 t) → Tendsto q atTop (𝓝 (tail (intensity D t) (D+1)))) ∧
    (Tendsto scale atTop atBot → Tendsto q atTop (𝓝 0)) ∧
    (Tendsto scale atTop atTop → Tendsto q atTop (𝓝 1)) := by sorry

theorem necessary (H : SimpleGraph (Fin k)) (G : SimpleGraph (Fin n)) (L : ℕ)
    (hH : ∀ i, 2 ≤ deg H i) (hp : Contains H G L) (d : ℕ) :
    demand H d ≤ supply G d := by sorry

theorem full_poisson (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : Summable a) :
    HasSum (poissonSequence a) 1 ∧
    ∀ (R : ℕ) (x : Fin R → ℕ),
      HasSum (fun y : ℕ → ℕ => if (fun i : Fin R => y i.val) = x then poissonSequence a y else 0)
        (poissonVector (fun i : Fin R => a i.val) x) := by sorry

theorem full_histogram (z : ℕ → ℝ) (w : ∀ n, EdgeSet n → ℝ)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hw : ∀ᶠ n in atTop, AtParameter n (z n) (w n)) :
    Tendsto (fun n => variation (graphMass (w n))
      (poissonSequence (degreeRates n (z n)))) atTop (𝓝 0) := by sorry

theorem degree_comparison (z : ℕ → ℝ) (w : ∀ n, EdgeSet n → ℝ)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/16)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop)
    (hw : ∀ᶠ n in atTop, AtParameter n (z n) (w n)) :
    Tendsto (fun n => prob (w n) (fun S =>
      (∀ k : ℕ, k ≤ roots n (z n) δ → ∀ H : SimpleGraph (Fin k), (∀ i, 2 ≤ deg H i) →
        (occurs H S ↔ ∀ d, demand H d ≤ supply (host S) d) ∧
        (occurs H S → ∃ L : ℕ, (L:ℝ) ≤ (1+12*δ)*reach n (z n) ∧ Contains H (host S) L)) ∧
      ¬ close (roots n (z n) δ) ⌊(1-8*δ)*reach n (z n)⌋₊ S)) atTop (𝓝 1) := by sorry

theorem tcl_iff {n k : ℕ} (S : EdgeSet n) :
    k ≤ tcl S ↔ occurs (⊤ : SimpleGraph (Fin k)) S := by sorry

theorem maximum_clique (z : ℕ → ℝ) (w : ∀ n, EdgeSet n → ℝ)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop)
    (hw : ∀ᶠ n in atTop, AtParameter n (z n) (w n)) :
    Tendsto (fun n => prob (w n) (fun S =>
      IsGreatest {k : ℕ | 4 ≤ k ∧ hubs (k-1) k S} (tcl S))) atTop (𝓝 1) := by sorry

theorem uniform_tcl (z : ℕ → ℝ) (w : ∀ n, EdgeSet n → ℝ)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop)
    (hw : ∀ᶠ n in atTop, AtParameter n (z n) (w n)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ d : ℕ, 3 ≤ d →
      |prob (w n) (fun S => d+1 ≤ tcl S) - tail (Λ n (z n) d) (d+1)| < ε := by sorry

theorem tcl_normal (z : ℕ → ℝ) (w : ∀ n, EdgeSet n → ℝ)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop)
    (hw : ∀ᶠ n in atTop, AtParameter n (z n) (w n))
    (d : ℕ → ℕ) (hd : Tendsto d atTop atTop) (x : ℝ)
    (hx : Tendsto (fun n => (Λ n (z n) (d n) - (d n + 1 : ℕ)) / Real.sqrt (d n + 1 : ℕ))
      atTop (𝓝 x)) :
    Tendsto (fun n => prob (w n) (fun S => d n + 1 ≤ tcl S)) atTop
      (𝓝 ((ProbabilityTheory.gaussianReal 0 1).real (Set.Iic x))) := by sorry

theorem adjacent (z : ℕ → ℝ) (w : ∀ n, EdgeSet n → ℝ)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop)
    (hw : ∀ᶠ n in atTop, AtParameter n (z n) (w n)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ a : ℕ,
      IsLeast {d : ℕ | 4 ≤ d ∧ Λ n (z n) d / (d+1:ℕ) ≤ (Real.sqrt (z n))⁻¹} a ∧
      ∀ E : ℕ → Prop, |prob (w n) (fun S => E (tcl S)) -
        (let p := tail (Λ n (z n) a) (a+1)
         (if E a then 1-p else 0) + (if E (a+1) then p else 0))| ≤ ε := by sorry

theorem gap_law (d i : ℕ) : MeasurePreserving (gap d i) law (expMeasure 1) := by sorry

theorem gap_independent : iIndepFun (fun p : ℕ × ℕ => gap p.1 p.2) law := by sorry

theorem joint_tv {m : ℕ} (D : Fin (m+1) → ℕ) (t : Fin (m+1) → ℝ) (h : Schedule D t)
    (M : ℕ → Fin (m+1) → ℕ)
    (hM : ∀ i, Tendsto (fun n => rescaled n (D i) (M n i)) atTop (𝓝 (t i)))
    (E : ℕ → (Fin (m+1) → ℕ) → Prop) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      E n (fun i => supply (host (reveal π (M n i))) (D i))) -
        law.real {ω | E n (fun i => Exponential.count (D i) (t i) ω)}) atTop (𝓝 0) := by sorry

theorem joint_paths {r : ℕ} (D : Fin r → ℕ) (T : ℝ)
    (hr : 0 < r) (hD : StrictMono D) (hd : ∀ a, 4 ≤ D a) (hT : 0 < T)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ E : Ordering n → Prop, ∃ S : Set Ω, MeasurableSet S ∧
      prob uniformOrder E ≤ law.real S + ε ∧
      ∀ ω ∈ S, ∃ π, E π ∧ ∃ φ : ℝ ≃o ℝ, (∀ t ≤ 0, φ t = t) ∧ φ T = T ∧
        ∀ t ≤ T, |φ t - t| ≤ ε ∧ ∀ i,
          supply (host (reveal π ⌊((n:ℝ)+t*width n (D i))/2⌋₊)) (D i) =
            Exponential.count (D i) (φ t) ω := by sorry

theorem first_family_steps {ι : Type} [Fintype ι] {v : ι → ℕ}
    (H : ∀ i, SimpleGraph (Fin (v i))) (D : ι → ℕ)
    (hH : ∀ i j, 2 ≤ deg (H i) j) (hd : ∀ i j, deg (H i) j ≤ D i)
    (hD : ∀ i, 4 ≤ D i) (hb : ∀ i, 0 < demand (H i) (D i)) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      ∀ i, ∃ m, arrives (hubs (D i) (demand (H i) (D i))) π m ∧
        arrives (occurs (H i)) π m)) atTop (𝓝 1) := by sorry

theorem first_clique_step (D : ℕ) (hD : 4 ≤ D) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      ∃ m, arrives (hubs D (D+1)) π m ∧
        arrives (occurs (⊤ : SimpleGraph (Fin (D+1)))) π m)) atTop (𝓝 1) := by sorry

theorem joint_gamma {m : ℕ} (d : Fin (m+1) → ℕ) (t : Fin (m+1) → ℝ)
    (h : Schedule d t) (u : ℕ → Fin (m+1) → ℝ)
    (hu : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (t i)))
    {v : Fin (m+1) → ℕ} (H : ∀ i, SimpleGraph (Fin (v i)))
    (hH : ∀ i j, 2 ≤ deg (H i) j) (hd : ∀ i j, deg (H i) j ≤ d i)
    (hb : ∀ i, 0 < demand (H i) (d i)) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      ∀ i, byTime (d i) (occurs (H i)) π (u n i))) atTop
        (𝓝 (law.real {ω | ∀ i, lag (d i) (demand (H i) (d i)) ω ≤ t i})) := by sorry

theorem first_lengths (D : ℕ) (hD : 4 ≤ D) (α δ : ℝ) (hp : 0 < α)
    (hd : 0 < δ) (hd' : δ ≤ 1/16) (h₁ : α * (2*((D:ℝ)+1)) ≤ 1)
    (h₂ : α*32*(D:ℝ) ≤ (D-3)*δ) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      ∀ R : ℕ, R ≤ ⌊(n:ℝ)^α⌋₊ → ∀ H : SimpleGraph (Fin R), (∀ i, 2 ≤ deg H i) →
      (∀ i, deg H i ≤ D) → 0 < demand H D →
      ∃ m, arrives (hubs D (demand H D)) π m ∧ arrives (occurs H) π m ∧
        let z := stepZ n m
        let G := host (reveal π m)
        0 < z ∧ (∃ L : ℕ, (L:ℝ) ≤ (1+12*δ)*reach n z ∧ Contains H G L) ∧
        ∀ L, ∀ P : Model H G L, ∀ i j, ∀ e : H.Adj i j, deg H i = D → deg H j = D →
          (1-8*δ)*reach n z < (P.path i j e).len)) atTop (𝓝 1) := by sorry

theorem growing_arrival_limit (D : ℕ) (hD : 4 ≤ D) (b : ℕ → ℕ) (hb : Tendsto b atTop atTop)
    (hs : Tendsto (fun n => (b n:ℝ)^(D+1)/n) atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n => ∃ m,
      arrives (hubs D (b n)) π m ∧ growthScale n D (b n) m ≤ x)) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Iic x))) := by sorry

theorem growing_normal (D : ℕ) (hD : 4 ≤ D) (α : ℝ) (hα : 0 < α)
    (hmax : α ≤ min (1/(2*((D:ℝ)+1))) (((D:ℝ)-3)/(512*D))) (k : ℕ → ℕ)
    (H : ∀ n, SimpleGraph (Fin (k n))) (b : ℕ → ℕ) (hb : Tendsto b atTop atTop)
    (hg : ∀ᶠ n in atTop, k n ≤ ⌊(n:ℝ)^α⌋₊ ∧ (∀ i, 2 ≤ deg (H n) i) ∧
      (∀ i, deg (H n) i ≤ D) ∧ demand (H n) D = b n) (x : ℝ) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n => ∃ m,
      arrives (occurs (H n)) π m ∧ growthScale n D (b n) m ≤ x)) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Iic x))) := by sorry

end CliqueSubdivisionsChallenge
