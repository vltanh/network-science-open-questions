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

/-!
# Threshold distributions and first steps for subdivisions

The full core supplies branch degrees. A router certifies paths with disjoint
interiors for disjoint pairs of incident arms. The finite claims include
necessity, sufficiency given a router, core multiplicities and weighted profiles.

The experiment reveals edges in a uniform order. Position i is step i+1.
The marginal threshold and joint hitting statements specify the required
core moments, joint positive-time laws and estimates on routing failures
and pivotal deletion counts. The variable family statements allow a
separate length function at each step. The variance estimate concerns
arbitrary monotone functions with increments bounded by one.

The histogram records counts of exact degree i+4 in coordinate i.
The conditional comparison uses degree weights at fixed size and surplus.
The mixture hypothesis supplies tightness of these totals and the error
from conditioning the pairing on simplicity.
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

/-- Label (i,a) describes arm a of root i. Interior vertices of any
connecting path must have one of the two labels at its ends. -/
structure Router (G : SimpleGraph (Fin n)) (k L : ℕ) where
  root : Fin k ↪ Fin n
  cap : Fin k → ℕ
  enough : ∀ i d, i.val < supply G d → d ≤ cap i
  label : Fin n → Option (Fin k × ℕ)
  free : ∀ i, label (root i) = none
  link : ∀ i j, i ≠ j → ∀ a b, a < cap i → b < cap j →
    ∃ p : Route G (root i) (root j) L, ∀ x, Interior p x →
      label x = some (i, a) ∨ label x = some (j, b)

/-- First index with the indicated property. -/
def First (P : ℕ → Prop) (m : ℕ) : Prop := P m ∧ ∀ i < m, ¬ P i

/-- Relative degree weights at surplus j above two. -/
def coeff (j : ℕ) : ℝ := 2 / ((j + 2).factorial : ℝ)

/-- Finite coefficient of the truncated degree generating function.
The upper bound on one surplus is R+1. -/
def weight (s R t : ℕ) : ℝ :=
  ∑ x : Fin s → Fin (R+2), if (∑ i, (x i).val) = t then ∏ i, coeff (x i).val else 0

/-- Coefficient restricted by a lower bound on specified coordinates. -/
def restrictedWeight (s R t d : ℕ) (S : Finset (Fin s)) : ℝ :=
  ∑ x : Fin s → Fin (R+2), if (∑ i, (x i).val) = t ∧ (∀ i ∈ S, d ≤ (x i).val)
    then ∏ i, coeff (x i).val else 0

/-- Probability mass in a finite experiment. -/
def prob {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (E : Ω → Prop) : ℝ :=
  ∑ x, if E x then w x else 0

/-- Binomial moments on a high-probability event in the experiment. -/
def moment {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (B : Ω → Prop) (X : Ω → ℕ)
    (j : ℕ) : ℝ :=
  ∑ x, if B x then w x * ((X x).choose j : ℝ) else 0

/-- Finite linear combination of binomial moments truncated before r. -/
def inversion (j r : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range r, (-1 : ℝ)^i * (j+i).choose j * f (j+i)

/-- Probability of at least k arrivals with the given Poisson mean. -/
def tail (rate : ℝ) (k : ℕ) : ℝ :=
  1 - ∑ j ∈ range k, Real.exp (-rate) * rate ^ j / j.factorial

/-- Twice the number of edges in the indicated vertex set, by ordered pairs. -/
def twice (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ :=
  ((S ×ˢ S).filter fun p => G.Adj p.1 p.2).card

/-- Fixed-edge graphs having core vertex set S with the indicated internal edges. -/
def coreGraphs (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) (m : ℕ) :
    Finset (SimpleGraph (Fin n)) :=
  univ.filter fun G => twice G univ = 2*m ∧ core G = S ∧
    ∀ x ∈ S, ∀ y ∈ S, G.Adj x y ↔ H.Adj x y

/-- A permutation orders all possible edges, indexed by Fin n.
The prefix through position m contains m.val + 1 edges. -/
def through (π : Equiv.Perm (Fin n)) (m : Fin n) : Finset (Fin n) :=
  (Iic m).image π

/-- Edges that cause loss of the property when deleted. -/
def pivots (P : Finset (Fin n) → Prop) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.filter (fun e => P S ∧ ¬ P (S.erase e))

/-- The first success at zero-based position m, assuming failure initially. -/
def atStep (P : Finset (Fin n) → Prop) (π : Equiv.Perm (Fin n)) (m : Fin n) : Prop :=
  P (through π m) ∧ ¬ P ((Iio m).image π) ∧ ∀ i < m, ¬ P (through π i)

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

/-- The positive-window edge probability clipped to the unit interval. -/
def edgeProb (n D : ℕ) (t : ℝ) : ℝ :=
  max 0 (min 1 (((n : ℝ) + t * width n D) / (n : ℝ)^2))

def intensity (D : ℕ) (t : ℝ) : ℝ := (2 * max t 0)^D / D.factorial

def hubs (D b : ℕ) (S : EdgeSet n) : Prop := b ≤ supply (host S) D

def occurs (H : SimpleGraph (Fin k)) (S : EdgeSet n) : Prop :=
  ∃ l, Contains H (host S) l

def arrives (P : EdgeSet n → Prop) (π : Ordering n) (m : ℕ) : Prop :=
  First (fun i => P (reveal π i)) m

def byTime (D : ℕ) (P : EdgeSet n → Prop) (π : Ordering n) (t : ℝ) : Prop :=
  ∃ m, arrives P π m ∧ rescaled n D m ≤ t

/-- Restricted binomial moments at each fixed positive time. -/
def CoreMoments (D : ℕ) (B : ∀ n, ℝ → EdgeSet n → Prop) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ j : ℕ, Tendsto (fun n =>
    moment (independent (edgeProb n D t)) (B n t) (fun S => supply (host S) D) j)
    atTop (𝓝 (intensity D t ^ j / j.factorial))

/-- Edge sets under common labels at finitely many positive times. The law
is invariant under simultaneous relabelling and has binomial size marginals. -/
def LabelLaw {ι : Type} [Fintype ι] (D : ι → ℕ) (u : ι → ℝ)
    (w : (ι → EdgeSet n) → ℝ) : Prop :=
  (∀ x, 0 ≤ w x) ∧ (∑ x, w x = 1) ∧
  (∀ x, w x ≠ 0 → ∃ π : Ordering n, ∀ i, reveal π (x i).card = x i) ∧
  (∀ (π : Ordering n) x, w (fun i => (x i).image π) = w x) ∧
  ∀ (i : ι) (f : ℕ → ℝ), (∑ x, w x * f (x i).card) =
    ∑ S : EdgeSet n, independent (edgeProb n (D i) (u i)) S * f S.card

/-- Positive-time upper orthants of the supply counts. -/
def PositiveLaw {ι : Type} [Fintype ι] (D b : ι → ℕ) (F : (ι → ℝ) → ℝ) : Prop :=
  ∀ u : ι → ℝ, (∀ i, 0 < u i) → ∃ w : ∀ n, (ι → EdgeSet n) → ℝ,
    (∀ n, LabelLaw D u (w n)) ∧
    Tendsto (fun n => prob (w n) (fun x => ∀ i, hubs (D i) (b i) (x i))) atTop (𝓝 (F u))

/-- Summand in the reverse-process bound at the step m.val + 1. -/
def stepCost (P good bad : Finset (Fin n) → Prop) (m : Fin n) : ℝ :=
  Real.sqrt ((∑ π : Equiv.Perm (Fin n), if good (through π m) then
    ((pivots P (through π m)).card : ℝ)^2 else 0) *
    ∑ π : Equiv.Perm (Fin n), if good (through π m) ∧ bad (through π m)
    then (1:ℝ) else 0) / (((m.val : ℝ)+1) * Fintype.card (Equiv.Perm (Fin n)))

def steps (n D : ℕ) (a b : ℝ) : Finset (Fin (n.choose 2)) :=
  univ.filter fun m => rescaled n D (m.val + 1 : ℕ) ∈ Set.Ioc a b

def unready (H : SimpleGraph (Fin k)) (D L : ℕ) (S : EdgeSet n) : Prop :=
  hubs D (demand H D) S ∧
    ¬ (Nonempty (Router (host S) k L) ∧ ∀ d < D, demand H d ≤ supply (host S) d)

/-- On each compact positive window, good profiles cover all steps with
arbitrarily high probability. The sum of their pivotal bounds vanishes. -/
def ProfileControl (H : SimpleGraph (Fin k)) (D : ℕ) (L : ℕ → ℕ → ℕ) : Prop :=
  ∀ a b ε : ℝ, 0 < a → a < b → 0 < ε →
    ∃ good : ∀ n, Fin (n.choose 2) → EdgeSet n → Prop,
      (∀ᶠ n in atTop, 1 - ε ≤ prob uniformOrder (fun π : Ordering n =>
        ∀ m ∈ steps n D a b, good n m (through π m))) ∧
      Tendsto (fun n => ∑ m ∈ steps n D a b,
        stepCost (hubs D (demand H D)) (good n m)
          (unready H D (L n (m.val+1))) m) atTop (𝓝 0)

/-- Every path between distinct high-degree sites has length at least l. -/
def Separated (D l : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ x ∈ core G, ∀ y ∈ core G, x ≠ y →
    D ≤ (nbr G (core G) x).card → D ≤ (nbr G (core G) y).card →
    ∀ (M : ℕ) (p : Route G x y M), l ≤ p.len

def available (D R l L : ℕ) (S : EdgeSet n) : Prop :=
  Nonempty (Router (host S) R L) ∧ R ≤ supply (host S) (D-1) ∧ Separated D l (host S)

/-- The first step for each demand works for all targets with that demand. -/
def familyHit (D R : ℕ) (I : Finset ℕ) (l L : ℕ → ℕ) (π : Ordering n) : Prop :=
  ∀ b ∈ I, ∃ m, arrives (hubs D b) π m ∧ Separated D (l m) (host (reveal π m)) ∧
    ∀ k ≤ R, ∀ H : SimpleGraph (Fin k), (∀ i, 2 ≤ deg H i) → Antitone (deg H) →
      (∀ i, deg H i ≤ D) → demand H D = b → arrives (occurs H) π m ∧
        Contains H (host (reveal π m)) (L m)

def covered (D : ℕ) (I : Finset ℕ) (W : Finset (Fin (n.choose 2)))
    (good : Fin (n.choose 2) → EdgeSet n → Prop) (π : Ordering n) : Prop :=
  (∀ b ∈ I, ∃ m ∈ W, arrives (hubs D b) π (m.val+1)) ∧
    ∀ m ∈ W, good m (through π m)

/-- Uniform bounds on pivot counts and the chance of failure at a fixed step. -/
def stepEstimates (D R : ℕ) (I : Finset ℕ) (l L : ℕ → ℕ) (W : Finset (Fin (n.choose 2)))
    (good : Fin (n.choose 2) → EdgeSet n → Prop) (U δ : ℝ) : Prop :=
  0 ≤ U ∧ ∀ m ∈ W, n ≤ 2 * (m.val+1) ∧
    prob uniformOrder (fun π : Ordering n => good m (through π m) ∧
      ¬ available D R (l (m.val+1)) (L (m.val+1)) (through π m)) ≤ δ ∧
    ∀ b ∈ I, (∑ π : Ordering n, if good m (through π m) then uniformOrder π *
      ((pivots (hubs D b) (through π m)).card : ℝ)^2 else 0) ≤ U^2

def UniformProfiles (D : ℕ) (R : ℕ → ℕ) (I : ℕ → Finset ℕ) (l L : ℕ → ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (W : ∀ n : ℕ, Finset (Fin (n.choose 2))) (good : ∀ n, Fin (n.choose 2) → EdgeSet n → Prop)
      (U δ : ℕ → ℝ),
      (∀ᶠ n in atTop, 1 - ε ≤ prob uniformOrder (covered D (I n) (W n) (good n)) ∧
        stepEstimates D (R n) (I n) (l n) (L n) (W n) (good n) (U n) (δ n)) ∧
      Tendsto (fun n => (I n).card * ((W n).card : ℝ) *
        (U n * Real.sqrt (δ n) / ((n:ℝ)/2))) atTop (𝓝 0)

end

end CliqueSubdivisions

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- The Poisson mass at a nonnegative integer. -/
def poissonAtom (a : ℝ) (k : ℕ) := Real.exp (-a) * a^k / k.factorial

/-- A vector of independent counts, with no bound on their sum. -/
def poissonVector {R : ℕ} (a : Fin R → ℝ) (y : Fin R → ℕ) :=
  ∏ i, poissonAtom (a i) (y i)

def variation {Ω : Type} (p q : Ω → ℝ) := (∑' y, |p y - q y|) / 2

/-- In coordinate i record exactly the surplus i+2, hence degree i+4. -/
def highCounts {s R : ℕ} (x : Fin s → Fin (R+2)) (i : Fin R) :=
  (univ.filter fun j => x j = i.succ.succ).card

/-- Histogram of the coefficient law at total surplus u. -/
def conditionedMass (s R u : ℕ) (y : Fin R → ℕ) :=
  (∑ x : Fin s → Fin (R+2), if (∑ j, (x j).val) = u ∧ highCounts x = y
    then ∏ j, coeff (x j).val else 0) / weight s R u

/-- Histogram of independent categories, discarding category zero. -/
def rareMass (s : ℕ) {R : ℕ} (p : Fin (R+1) → ℝ) (y : Fin R → ℕ) :=
  ∑ x : Fin s → Fin (R+1), if (∀ i : Fin R, (univ.filter fun j => x j = i.succ).card = y i)
    then ∏ j, p (x j) else 0

def tiltRates (R : ℕ) (α z : ℝ) (i : Fin R) :=
  α * coeff (i.val+2) * z^(i.val+2)

def exactRates (R n : ℕ) (ζ : ℝ) (i : Fin R) :=
  (n : ℝ) * poissonAtom ζ (i.val+4)

/-- Second moment about the required count, plus one unit for rounding. -/
def shiftCost {R : ℕ} (a t : Fin R → ℝ) (d l : ℝ) :=
  ((d + (∑ i, t i * a i) - l)^2 + (∑ i, t i^2 * a i) + 1) / l

def tiltCost (s R u : ℕ) (α z : ℝ) :=
  shiftCost (tiltRates R α z) (fun i => (i.val:ℝ)+1) ((s:ℝ)-u) α +
  shiftCost (tiltRates R α z) (fun i => -((i.val:ℝ)+2)) u (α*z/3)

/-- Low count means obtained by centering the high counts at the reference rates. -/
def histogramProfile (s R u n : ℕ) (ζ δ : ℝ) : Prop :=
  |(s:ℝ) - u + (∑ i, ((i.val:ℝ)+1) * exactRates R n ζ i) - n * poissonAtom ζ 2| ≤
    δ * (n * poissonAtom ζ 2) ∧
  |(u:ℝ) - (∑ i, ((i.val:ℝ)+2) * exactRates R n ζ i) - n * poissonAtom ζ 3| ≤
    δ * (n * poissonAtom ζ 3)

end

end CliqueSubdivisions

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- The Poisson product assigns mass only to finitely supported histograms. -/
def poissonSequence (a : ℕ → ℝ) (y : ℕ → ℕ) : ℝ :=
  if h : ∃ R, ∀ i ≥ R, y i = 0 then
    Real.exp (-(∑' i, a i)) * ∏ i ∈ range (Nat.find h), a i ^ y i / (y i).factorial
  else 0

def degreeRates (n : ℕ) (ζ : ℝ) (i : ℕ) := (n:ℝ) * poissonAtom ζ (i+4)

/-- Coefficient histogram with zero counts above the cutoff R+3 in degree. -/
def completeMass (s R u : ℕ) (y : ℕ → ℕ) :=
  (∑ x : Fin s → Fin (R+2), if (∑ j, (x j).val) = u ∧
    (fun i : ℕ => (univ.filter fun j => (x j).val = i+2).card) = y
    then ∏ j, coeff (x j).val else 0) / weight s R u

def meanSize (n : ℕ) (ζ : ℝ) := n * (1 - (1+ζ) * Real.exp (-ζ))

def meanSurplus (n : ℕ) (ζ : ℝ) := n * (ζ-2 + (2+ζ) * Real.exp (-ζ))

def nearProfile (s u n : ℕ) (ζ η : ℝ) : Prop :=
  u ≤ s ∧ s ≤ n ∧ 0 ≤ η ∧
  |(s:ℝ) - meanSize n ζ| ≤ η * n * ζ^2 ∧ |(u:ℝ) - meanSurplus n ζ| ≤ η * n * ζ^3

end

end CliqueSubdivisions

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ}

def coreSize (S : EdgeSet n) := (core (host S)).card

def coreSurplus (S : EdgeSet n) :=
  ∑ v ∈ core (host S), ((nbr (host S) (core (host S)) v).card - 2)

/-- Core degree exactly i+4. -/
def coreCounts (S : EdgeSet n) (i : ℕ) :=
  ((core (host S)).filter fun v => (nbr (host S) (core (host S)) v).card = i+4).card

def graphMass (w : EdgeSet n → ℝ) (y : ℕ → ℕ) := prob w (fun S => coreCounts S = y)

/-- Draw the graph's size and surplus, then the coefficient histogram before pairing. -/
def coefficientMixture (w : EdgeSet n → ℝ) (y : ℕ → ℕ) :=
  ∑ S, w S * completeMass (coreSize S) (coreSurplus S) (coreSurplus S) y

def TightProfiles (w : ∀ n, EdgeSet n → ℝ) (ζ : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
    prob (w n) (fun S => ¬ nearProfile (coreSize S) (coreSurplus S) n (ζ n)
      (C / Real.sqrt (n * ζ n ^ 3))) ≤ ε

def SimplicityComparison (w : ∀ n, EdgeSet n → ℝ) : Prop :=
  Tendsto (fun n => variation (graphMass (w n)) (coefficientMixture (w n))) atTop (𝓝 0)

/-- Size and surplus estimates in the independent graph at each fixed positive time. -/
def PositiveProfiles (D : ℕ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ ζ : ℕ → ℝ, (∀ᶠ n in atTop, 0 < ζ n) ∧
    Tendsto ζ atTop (𝓝 0) ∧ Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ 3) atTop atTop ∧
    Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ D) atTop (𝓝 ((2*t)^D)) ∧
    TightProfiles (fun n => independent (edgeProb n D t)) ζ

def PositiveSimplicity (D : ℕ) : Prop :=
  ∀ t : ℝ, 0 < t → SimplicityComparison (fun n => independent (edgeProb n D t))

/-- Routing failure matters only when the supply suffices. -/
def PositiveRouting (D : ℕ) : Prop :=
  ∀ t : ℝ, 0 < t → Tendsto (fun n => prob (independent (edgeProb n D t))
    (fun S : EdgeSet n => hubs D (D+1) S ∧ ¬ ∃ L, Nonempty (Router (host S) (D+1) L)))
      atTop (𝓝 0)

end

end CliqueSubdivisions

namespace CliqueSubdivisions

noncomputable def simplicityCost (s u : ℕ) : ℝ :=
  if 32 ≤ s ∧ 2*u ≤ s then min 1 (4096*(u:ℝ)/s) else 1

end CliqueSubdivisions

namespace CliqueSubdivisions

def routeEligible {n : ℕ} (D k : ℕ) (S : EdgeSet n) : Prop :=
  k^7 ≤ coreSurplus S ∧ 32 ≤ coreSize S ∧ 160*(D+1)*coreSurplus S ≤ coreSize S ∧
    hubs D (D+1) S ∧ ¬ hubs (D+1) 1 S

end CliqueSubdivisions

namespace CliqueSubdivisionsChallenge

open CliqueSubdivisions Finset Filter Topology
open scoped BigOperators Classical

variable {n k : ℕ}

theorem core_replacement (G F : SimpleGraph (Fin n)) (hf : Thick F (core G))
    (he : ∀ x ∉ core G, ∀ y, F.Adj x y → G.Adj x y) : core F = core G := by sorry

theorem uniform_core (H F : SimpleGraph (Fin n)) (S : Finset (Fin n)) (m : ℕ)
    (hh : Thick H S) (hf : Thick F S) (he : twice H S = twice F S) :
    (coreGraphs H S m).card = (coreGraphs F S m).card := by sorry

theorem necessary (H : SimpleGraph (Fin k)) (G : SimpleGraph (Fin n)) (L : ℕ)
    (hH : ∀ i, 2 ≤ deg H i) (hp : Contains H G L) (d : ℕ) :
    demand H d ≤ supply G d := by sorry

theorem degree_test (H : SimpleGraph (Fin k)) (G : SimpleGraph (Fin n)) (L : ℕ)
    (hH : ∀ i, 2 ≤ deg H i) (ha : Antitone (deg H)) (R : Router G k L) :
    Contains H G L ↔ ∀ d, demand H d ≤ supply G d := by sorry

theorem clique_test (G : SimpleGraph (Fin n)) (k L : ℕ) (hk : 3 ≤ k) (R : Router G k L) :
    Contains (⊤ : SimpleGraph (Fin k)) G L ↔ k ≤ supply G (k-1) := by sorry

theorem first_target (G : ℕ → SimpleGraph (Fin n)) (H : SimpleGraph (Fin k)) (L m D : ℕ)
    (hH : ∀ i, 2 ≤ deg H i) (ha : Antitone (deg H))
    (R : Router (G m) k L) (hd : ∀ i, deg H i ≤ D)
    (hl : ∀ d < D, demand H d ≤ supply (G m) d)
    (hf : First (fun i => demand H D ≤ supply (G i) D) m) :
    First (fun i => ∃ l, Contains H (G i) l) m := by sorry

theorem first_clique (G : ℕ → SimpleGraph (Fin n)) (k L m : ℕ) (hk : 3 ≤ k)
    (R : Router (G m) k L) (hf : First (fun i => k ≤ supply (G i) (k-1)) m) :
    First (fun i => ∃ l, Contains (⊤ : SimpleGraph (Fin k)) (G i) l) m := by sorry

theorem weight_ratio (s R v : ℕ) :
    ((s : ℝ) - v) * weight s R v ≤ 3 * ((v : ℝ)+1) * weight s R (v+1) := by sorry

theorem weight_iteration (s R u j : ℕ) (hu : u < s) (hj : j ≤ u) :
    weight s R (u-j) ≤ (3 * (u : ℝ) / (s-u : ℝ)) ^ j * weight s R u := by sorry

theorem restriction_bound (s R u d : ℕ) (hu : u < s) (S : Finset (Fin s)) :
    restrictedWeight s R u d S ≤
      (∑ j : Fin (R+2), if d ≤ j.val then
        coeff j.val * (3 * (u : ℝ) / (s-u : ℝ))^j.val else 0)^S.card *
        weight s R u := by sorry

theorem weighted_moment (s R u d a : ℕ) (hu : u < s) :
    moment (fun x : Fin s → Fin (R+2) => ∏ i, coeff (x i).val)
      (fun x => (∑ i, (x i).val) = u)
      (fun x => (univ.filter fun i => d ≤ (x i).val).card) a ≤
    (s.choose a : ℝ) * ((∑ j : Fin (R+2), if d ≤ j.val then
      coeff j.val * (3 * (u : ℝ) / (s-u : ℝ))^j.val else 0)^a *
      weight s R u) := by sorry

theorem moment_error {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (B : Ω → Prop) (X : Ω → ℕ)
    (hw : ∀ x, 0 ≤ w x) (j r : ℕ) :
    |inversion j r (moment w B X) - prob w (fun x => B x ∧ X x = j)| ≤
      ((j+r).choose j : ℝ) * moment w B X (j+r) := by sorry

theorem restricted_tail {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]
    (w : ∀ n, Ω n → ℝ) (B : ∀ n, Ω n → Prop)
    (X : ∀ n, Ω n → ℕ) (rate : ℝ) (hw : ∀ n x, 0 ≤ w n x)
    (hm : ∀ i, Tendsto (fun n => moment (w n) (B n) (X n) i)
      atTop (𝓝 (rate^i / i.factorial))) (k : ℕ) :
    Tendsto (fun n => prob (w n) (fun x => B n x ∧ k ≤ X n x))
      atTop (𝓝 (tail rate k)) := by sorry

theorem clique_limit {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]
    (w : ∀ n, Ω n → ℝ) (B : ∀ n, Ω n → Prop)
    (G : ∀ n, Ω n → SimpleGraph (Fin n)) (L : ℕ → ℕ) (k : ℕ) (rate : ℝ)
    (hk : 3 ≤ k) (hw : ∀ n x, 0 ≤ w n x) (h1 : ∀ n, ∑ x, w n x = 1)
    (hm : ∀ i, Tendsto (fun n => moment (w n) (B n)
      (fun x => supply (G n x) (k-1)) i) atTop (𝓝 (rate^i / i.factorial)))
    (hr : Tendsto (fun n => prob (w n)
      (fun x => Nonempty (Router (G n x) k (L n)))) atTop (𝓝 1)) :
    Tendsto (fun n => prob (w n)
      (fun x => ∃ l, Contains (⊤ : SimpleGraph (Fin k)) (G n x) l))
      atTop (𝓝 (tail rate k)) := by sorry

theorem reverse_sum (P : Finset (Fin n) → Prop) (hP : Monotone P)
    (m : Fin n) (w : Finset (Fin n) → ℝ) :
    ((m.val : ℝ)+1) * (∑ π : Equiv.Perm (Fin n), if atStep P π m then w (through π m)
      else 0) = ∑ π : Equiv.Perm (Fin n),
        (pivots P (through π m)).card * w (through π m) := by sorry

theorem reverse_bound (P : Finset (Fin n) → Prop) (hP : Monotone P)
    (m : Fin n) (good bad : Finset (Fin n) → Prop) :
    (((m.val : ℝ)+1) * (∑ π : Equiv.Perm (Fin n),
       if atStep P π m ∧ good (through π m) ∧ bad (through π m)
       then (1:ℝ) else 0))^2 ≤
    (∑ π : Equiv.Perm (Fin n), if good (through π m) then
       ((pivots P (through π m)).card : ℝ)^2 else 0) *
    (∑ π : Equiv.Perm (Fin n), if good (through π m) ∧ bad (through π m)
       then (1:ℝ) else 0) := by sorry

theorem random_prefix (p : ℝ) (E : Finset (Fin n) → Prop) :
    prob (independent p) E =
      ∑ S : Finset (Fin n), independent p S *
        prob uniformOrder (fun π => E (reveal π S.card)) := by
  sorry

theorem clock_concentration (D : ℕ) (hD : 4 ≤ D) (u : ℝ) (hu : 0 < u) :
    Tendsto (fun n => ∑ S : EdgeSet n, independent (edgeProb n D u) S *
      (rescaled n D S.card - u)^2) atTop (𝓝 0) := by
  sorry

theorem joint_count_limit {ι : Type} [Fintype ι] (D b : ι → ℕ) (hD : ∀ i, 4 ≤ D i)
    (F : (ι → ℝ) → ℝ) (hc : Continuous F)
    (hz : ∀ x, (∃ i, x i ≤ 0) → F x = 0) (hpos : PositiveLaw D b F)
    (t : ℕ → ι → ℝ) (x : ι → ℝ) (ht : ∀ i, Tendsto (fun n => t n i) atTop (𝓝 (x i))) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      ∀ i, byTime (D i) (hubs (D i) (b i)) π (t n i))) atTop (𝓝 (F x)) := by
  sorry

theorem count_limit (D b : ℕ) (hD : 4 ≤ D) (hb : 0 < b)
    (B : ∀ n, ℝ → EdgeSet n → Prop) (hm : CoreMoments D B)
    (t : ℕ → ℝ) (x : ℝ) (ht : Tendsto t atTop (𝓝 x)) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      byTime D (hubs D b) π (t n))) atTop (𝓝 (tail (intensity D x) b)) := by
  sorry

theorem first_success (H : SimpleGraph (Fin k)) (D : ℕ)
    (hH : ∀ i, 2 ≤ deg H i) (ha : Antitone (deg H)) (hd : ∀ i, deg H i ≤ D)
    (hD : 4 ≤ D) (hb : 0 < demand H D)
    (B : ∀ n, ℝ → EdgeSet n → Prop) (hm : CoreMoments D B)
    (L : ℕ → ℕ → ℕ) (hp : ProfileControl H D L) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n => ∃ m,
      arrives (hubs D (demand H D)) π m ∧ arrives (occurs H) π m ∧
      Nonempty (Router (host (reveal π m)) k (L n m)) ∧
      Contains H (host (reveal π m)) (L n m))) atTop (𝓝 1) := by
  sorry

theorem joint_hit_limit {ι : Type} [Fintype ι] {v : ι → ℕ}
    (H : ∀ i, SimpleGraph (Fin (v i))) (D : ι → ℕ)
    (hH : ∀ i j, 2 ≤ deg (H i) j) (ha : ∀ i, Antitone (deg (H i)))
    (hd : ∀ i j, deg (H i) j ≤ D i) (hD : ∀ i, 4 ≤ D i)
    (hb : ∀ i, 0 < demand (H i) (D i))
    (B : ∀ (_ : ι) n, ℝ → EdgeSet n → Prop) (hm : ∀ i, CoreMoments (D i) (B i))
    (L : ι → ℕ → ℕ → ℕ) (hp : ∀ i, ProfileControl (H i) (D i) (L i))
    (F : (ι → ℝ) → ℝ) (hc : Continuous F)
    (hz : ∀ x, (∃ i, x i ≤ 0) → F x = 0)
    (hpos : PositiveLaw D (fun i => demand (H i) (D i)) F)
    (t : ℕ → ι → ℝ) (x : ι → ℝ) (ht : ∀ i, Tendsto (fun n => t n i) atTop (𝓝 (x i))) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      ∀ i, byTime (D i) (occurs (H i)) π (t n i))) atTop (𝓝 (F x)) := by
  sorry

theorem clique_hit_limit (D : ℕ) (hD : 4 ≤ D)
    (B : ∀ n, ℝ → EdgeSet n → Prop) (hm : CoreMoments D B)
    (L : ℕ → ℕ → ℕ) (hp : ProfileControl (⊤ : SimpleGraph (Fin (D+1))) D L)
    (t : ℕ → ℝ) (x : ℝ) (ht : Tendsto t atTop (𝓝 x)) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      byTime D (occurs (⊤ : SimpleGraph (Fin (D+1)))) π (t n)))
      atTop (𝓝 (tail (intensity D x) (D+1))) := by
  sorry

theorem fixed_edge_limit (D : ℕ) (hD : 4 ≤ D)
    (B : ∀ n, ℝ → EdgeSet n → Prop) (hm : CoreMoments D B)
    (L : ℕ → ℕ → ℕ) (hp : ProfileControl (⊤ : SimpleGraph (Fin (D+1))) D L)
    (m : ℕ → ℕ) (x : ℝ) (ht : Tendsto (fun n => rescaled n D (m n)) atTop (𝓝 x)) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      occurs (⊤ : SimpleGraph (Fin (D+1))) (reveal π (m n))))
      atTop (𝓝 (tail (intensity D x) (D+1))) := by
  sorry

theorem profile_control (H : SimpleGraph (Fin k)) (D : ℕ) (hD : 4 ≤ D) (L : ℕ → ℕ → ℕ)
    (hg : ∀ a b ε : ℝ, 0 < a → a < b → 0 < ε →
      ∃ (good : ∀ n, Fin (n.choose 2) → EdgeSet n → Prop) (C : ℝ) (δ : ℕ → ℝ),
        0 < C ∧ (∀ n, 0 ≤ δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
        (∀ᶠ n in atTop, 1 - ε ≤ prob uniformOrder (fun π : Ordering n =>
          ∀ m ∈ steps n D a b, good n m (through π m))) ∧
        ∀ᶠ n in atTop, ∀ m ∈ steps n D a b,
          (∑ π : Ordering n, if good n m (through π m) then uniformOrder π *
            ((pivots (hubs D (demand H D)) (through π m)).card : ℝ)^2 else 0) ≤
            (C * (n:ℝ)^(1/(D:ℝ)))^2 ∧
          prob uniformOrder (fun π : Ordering n => good n m (through π m) ∧
            unready H D (L n (m.val+1)) (through π m)) ≤ δ n) :
    ProfileControl H D L := by
  sorry

theorem fixed_edge_endpoints (D : ℕ) (hD : 4 ≤ D)
    (B : ∀ n, ℝ → EdgeSet n → Prop) (hm : CoreMoments D B)
    (L : ℕ → ℕ → ℕ) (hp : ProfileControl (⊤ : SimpleGraph (Fin (D+1))) D L)
    (m : ℕ → ℕ) :
    (Tendsto (fun n => rescaled n D (m n)) atTop atBot →
      Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
        occurs (⊤ : SimpleGraph (Fin (D+1))) (reveal π (m n)))) atTop (𝓝 0)) ∧
    (Tendsto (fun n => rescaled n D (m n)) atTop atTop →
      Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
        occurs (⊤ : SimpleGraph (Fin (D+1))) (reveal π (m n)))) atTop (𝓝 1)) := by
  sorry

theorem independent_edge_limit (D : ℕ) (hD : 4 ≤ D)
    (B : ∀ n, ℝ → EdgeSet n → Prop) (hm : CoreMoments D B)
    (L : ℕ → ℕ → ℕ) (hp : ProfileControl (⊤ : SimpleGraph (Fin (D+1))) D L)
    (p : ℕ → ℝ) (hprob : ∀ n, p n ∈ Set.Icc (0:ℝ) 1) (x : ℝ)
    (ht : Tendsto (fun n : ℕ => ((n:ℝ)*p n-1) * (n:ℝ)^(1/(D:ℝ))) atTop (𝓝 x)) :
    Tendsto (fun n => prob (independent (p n))
        (occurs (n := n) (⊤ : SimpleGraph (Fin (D+1)))))
      atTop (𝓝 (tail (intensity D x) (D+1))) := by
  sorry

theorem independent_edge_endpoints (D : ℕ) (hD : 4 ≤ D)
    (B : ∀ n, ℝ → EdgeSet n → Prop) (hm : CoreMoments D B)
    (L : ℕ → ℕ → ℕ) (hp : ProfileControl (⊤ : SimpleGraph (Fin (D+1))) D L)
    (p : ℕ → ℝ) (hprob : ∀ n, p n ∈ Set.Icc (0:ℝ) 1) :
    (Tendsto (fun n : ℕ => ((n:ℝ)*p n-1) * (n:ℝ)^(1/(D:ℝ))) atTop atBot →
      Tendsto (fun n => prob (independent (p n))
        (occurs (n := n) (⊤ : SimpleGraph (Fin (D+1))))) atTop (𝓝 0)) ∧
    (Tendsto (fun n : ℕ => ((n:ℝ)*p n-1) * (n:ℝ)^(1/(D:ℝ))) atTop atTop →
      Tendsto (fun n => prob (independent (p n))
        (occurs (n := n) (⊤ : SimpleGraph (Fin (D+1))))) atTop (𝓝 1)) := by
  sorry

theorem family_window (D R : ℕ) (I : Finset ℕ) (l L : ℕ → ℕ)
    (W : Finset (Fin (n.choose 2))) (good : Fin (n.choose 2) → EdgeSet n → Prop)
    (U δ : ℝ) (hn : 0 < n) (h : stepEstimates D R I l L W good U δ) :
    prob uniformOrder (covered D I W good) ≤
      prob uniformOrder (familyHit (n := n) D R I l L) +
      I.card * (W.card : ℝ) * (U * Real.sqrt δ / ((n:ℝ)/2)) := by
  sorry

theorem family_limit (D : ℕ) (R : ℕ → ℕ) (I : ℕ → Finset ℕ) (l L : ℕ → ℕ → ℕ)
    (hp : UniformProfiles D R I l L) :
    Tendsto (fun n => prob uniformOrder (familyHit (n := n) D (R n) (I n) (l n) (L n)))
      atTop (𝓝 1) := by
  sorry

theorem growing_limit (D : ℕ) (R : ℕ → ℕ) (I : ℕ → Finset ℕ) (l L : ℕ → ℕ → ℕ)
    (hp : UniformProfiles D R I l L) (v : ℕ → ℕ) (H : ∀ n, SimpleGraph (Fin (v n)))
    (hH : ∀ᶠ n in atTop, v n ≤ R n ∧ (∀ i, 2 ≤ deg (H n) i) ∧ Antitone (deg (H n)) ∧
      (∀ i, deg (H n) i ≤ D) ∧ demand (H n) D ∈ I n)
    (m : ℕ → ℕ) (z : ℝ)
    (hc : Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      hubs D (demand (H n) D) (reveal π (m n)))) atTop (𝓝 z)) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      occurs (H n) (reveal π (m n)))) atTop (𝓝 z) := by
  sorry

theorem slice_variance (F : Finset (Fin n) → ℝ) (m : ℕ) (hm : 1 ≤ m) (hn : m ≤ n)
    (hF : Monotone F) (h1 : ∀ S e, F (insert e S) ≤ F S + 1) :
    (∑ π : Equiv.Perm (Fin n), uniformOrder π * F (reveal π m) ^ 2) -
      (∑ π : Equiv.Perm (Fin n), uniformOrder π * F (reveal π m)) ^ 2 ≤
    (m : ℝ) * ∑ π : Equiv.Perm (Fin n), uniformOrder π *
      (F (reveal π m) - F (reveal π (m-1))) := by
  sorry

theorem conditioned_histogram (s R u : ℕ) (α z : ℝ) (hu : u ≤ s) (hα : 0 < α) (hz : 0 < z) :
    HasSum (conditionedMass s R u) 1 ∧
      variation (conditionedMass s R u) (poissonVector (tiltRates R α z)) ≤
        tiltCost s R u α z := by sorry

theorem rare_histogram (s R : ℕ) (p : Fin (R+1) → ℝ) (hs : 0 < s)
    (hp : ∀ i, 0 ≤ p i) (hp₀ : 0 < p 0) (hsum : ∑ i, p i = 1) :
    HasSum (rareMass s p) 1 ∧
      variation (rareMass s p) (poissonVector (fun i : Fin R => s * p i.succ)) ≤
        (1 + s * (1 - p 0)) / (s * p 0) := by sorry

theorem poisson_affinity (R : ℕ) (a b : Fin R → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    let d := ∑ i, (Real.sqrt (a i) - Real.sqrt (b i))^2
    HasSum (fun y => Real.sqrt (poissonVector a y * poissonVector b y)) (Real.exp (-d/2)) ∧
      variation (poissonVector a) (poissonVector b) ≤ Real.sqrt d := by sorry

theorem rate_comparison (n R : ℕ) (α z ζ δ : ℝ) (hα : 0 < α) (hz : 0 < z)
    (hζ : 0 < ζ) (hζ' : ζ ≤ 1/32) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hbase : |α - n * poissonAtom ζ 2| ≤ δ * (n * poissonAtom ζ 2))
    (htilt : |z - ζ| ≤ δ * ζ) :
    (∑ i, (Real.sqrt (tiltRates R α z i) - Real.sqrt (exactRates R n ζ i))^2) ≤
      512 * n * ζ^4 * δ^2 := by sorry

theorem histogram_profile (n s R u : ℕ) (ζ δ : ℝ) (hn : 0 < n) (hu : u ≤ s)
    (hζ : 0 < ζ) (hζ' : ζ ≤ 1/32) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/4)
    (hfit : histogramProfile s R u n ζ δ) :
    variation (conditionedMass s R u) (poissonVector (exactRates R n ζ)) ≤
      32 / (n * ζ^3) + 64 * ζ + 32 * 256^2 * (n * ζ^4 * δ^2) +
        Real.sqrt (8192 * (n * ζ^4 * δ^2)) := by sorry

theorem histogram_limit (s R u : ℕ → ℕ) (ζ δ : ℕ → ℝ)
    (hprof : ∀ᶠ n in atTop, u n ≤ s n ∧ 0 < ζ n ∧ 0 ≤ δ n ∧ δ n ≤ 1/4 ∧
      histogramProfile (s n) (R n) (u n) n (ζ n) (δ n))
    (hzeta : Tendsto ζ atTop (𝓝 0))
    (hlarge : Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ 3) atTop atTop)
    (hsmall : Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ 4 * δ n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => variation (conditionedMass (s n) (R n) (u n))
      (poissonVector (exactRates (R n) n (ζ n)))) atTop (𝓝 0) := by sorry

theorem full_poisson (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : Summable a) :
    HasSum (poissonSequence a) 1 ∧
    ∀ (R : ℕ) (x : Fin R → ℕ),
      HasSum (fun y : ℕ → ℕ => if (fun i : Fin R => y i.val) = x then poissonSequence a y else 0)
        (poissonVector (fun i : Fin R => a i.val) x) := by sorry

theorem histogram_cutoff (s R u : ℕ) (hu : u ≤ s) (hR : u ≤ R) :
    HasSum (completeMass s R u) 1 ∧ completeMass s R u = completeMass s u u := by sorry

theorem full_histogram (s u : ℕ → ℕ) (ζ η : ℕ → ℝ)
    (hprof : ∀ᶠ n in atTop, 0 < ζ n ∧ nearProfile (s n) (u n) n (ζ n) (η n))
    (hzeta : Tendsto ζ atTop (𝓝 0)) (heta : Tendsto η atTop (𝓝 0))
    (hlarge : Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ 3) atTop atTop)
    (hsmall : Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ 4 * η n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => variation (completeMass (s n) (u n) (u n))
      (poissonSequence (degreeRates n (ζ n)))) atTop (𝓝 0) := by sorry

theorem histogram_mixture {Ω : ℕ → Type} [∀ n, Fintype (Ω n)] (ζ : ℕ → ℝ)
    (w : ∀ n, Ω n → ℝ) (s u : ∀ n, Ω n → ℕ) (p : ∀ n, Ω n → (ℕ → ℕ) → ℝ)
    (hw : ∀ n i, 0 ≤ w n i) (hw₁ : ∀ n, ∑ i, w n i = 1)
    (hp : ∀ n i y, 0 ≤ p n i y) (hp₁ : ∀ n i, HasSum (p n i) 1)
    (hζ : ∀ᶠ n in atTop, 0 < ζ n) (hzeta : Tendsto ζ atTop (𝓝 0))
    (hlarge : Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ 3) atTop atTop)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      prob (w n) (fun i => ¬ nearProfile (s n i) (u n i) n (ζ n)
        (C / Real.sqrt (n * ζ n ^ 3))) ≤ ε)
    (hsimple : Tendsto (fun n => ∑ i, w n i * variation (p n i)
      (completeMass (s n i) (u n i) (u n i))) atTop (𝓝 0)) :
    Tendsto (fun n => variation (fun y => ∑ i, w n i * p n i y)
      (poissonSequence (degreeRates n (ζ n)))) atTop (𝓝 0) := by sorry

theorem core_histogram_limit (w : ∀ n, EdgeSet n → ℝ) (ζ : ℕ → ℝ)
    (hw : ∀ n S, 0 ≤ w n S) (hw₁ : ∀ n, ∑ S, w n S = 1)
    (hζ : ∀ᶠ n in atTop, 0 < ζ n) (hzeta : Tendsto ζ atTop (𝓝 0))
    (hlarge : Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ 3) atTop atTop)
    (htight : TightProfiles w ζ) (hsimple : SimplicityComparison w) :
    Tendsto (fun n => variation (graphMass (w n)) (poissonSequence (degreeRates n (ζ n))))
      atTop (𝓝 0) := by sorry

theorem supply_from_histogram (D b : ℕ) (hD : 4 ≤ D) (t : ℝ) (ht : 0 < t)
    (w : ∀ n, EdgeSet n → ℝ) (ζ : ℕ → ℝ) (hw : ∀ n S, 0 ≤ w n S)
    (hζ : ∀ᶠ n in atTop, 0 < ζ n) (hzeta : Tendsto ζ atTop (𝓝 0))
    (hDmean : Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ D) atTop (𝓝 ((2*t)^D)))
    (hhist : Tendsto (fun n => variation (graphMass (w n))
      (poissonSequence (degreeRates n (ζ n)))) atTop (𝓝 0)) :
    Tendsto (fun n => prob (w n) (hubs D b)) atTop (𝓝 (tail (intensity D t) b)) := by sorry

theorem positive_count_limit (D b : ℕ) (hD : 4 ≤ D) (t : ℝ) (ht : 0 < t)
    (hp : PositiveProfiles D) (hs : PositiveSimplicity D) :
    Tendsto (fun n => prob (independent (edgeProb n D t)) (hubs (n := n) D b))
      atTop (𝓝 (tail (intensity D t) b)) := by sorry

theorem positive_clique_limit (D : ℕ) (hD : 4 ≤ D) (t : ℝ) (ht : 0 < t)
    (hp : PositiveProfiles D) (hs : PositiveSimplicity D) (hr : PositiveRouting D) :
    Tendsto (fun n => prob (independent (edgeProb n D t))
      (occurs (n := n) (⊤ : SimpleGraph (Fin (D+1)))))
      atTop (𝓝 (tail (intensity D t) (D+1))) := by sorry

theorem fixed_marginal (D : ℕ) (hD : 4 ≤ D) (hp : PositiveProfiles D)
    (hs : PositiveSimplicity D) (hr : PositiveRouting D) (m : ℕ → ℕ) :
    let scale := fun n => rescaled n D (m n)
    let q := fun n => prob uniformOrder (fun π : Ordering n =>
      occurs (⊤ : SimpleGraph (Fin (D+1))) (reveal π (m n)))
    (∀ t : ℝ, Tendsto scale atTop (𝓝 t) → Tendsto q atTop (𝓝 (tail (intensity D t) (D+1)))) ∧
    (Tendsto scale atTop atBot → Tendsto q atTop (𝓝 0)) ∧
    (Tendsto scale atTop atTop → Tendsto q atTop (𝓝 1)) := by sorry

theorem independent_marginal (D : ℕ) (hD : 4 ≤ D) (hp : PositiveProfiles D)
    (hs : PositiveSimplicity D) (hr : PositiveRouting D)
    (p : ℕ → ℝ) (hprob : ∀ n, p n ∈ Set.Icc (0:ℝ) 1) :
    let scale := fun n : ℕ => ((n:ℝ)*p n-1) * (n:ℝ)^(1/(D:ℝ))
    let q := fun n => prob (independent (p n)) (occurs (n := n) (⊤ : SimpleGraph (Fin (D+1))))
    (∀ t : ℝ, Tendsto scale atTop (𝓝 t) → Tendsto q atTop (𝓝 (tail (intensity D t) (D+1)))) ∧
    (Tendsto scale atTop atBot → Tendsto q atTop (𝓝 0)) ∧
    (Tendsto scale atTop atTop → Tendsto q atTop (𝓝 1)) := by sorry

theorem simplicity_bound (n : ℕ) (w : EdgeSet n → ℝ) (hw : ∀ S, 0 ≤ w S)
    (hc : ∀ S T, S.card = T.card → w S = w T) :
    variation (graphMass w) (coefficientMixture w) ≤
      ∑ S, w S * simplicityCost (coreSize S) (coreSurplus S) := by sorry

theorem simplicity_of_tightness (w : ∀ n, EdgeSet n → ℝ) (ζ : ℕ → ℝ)
    (hw : ∀ n S, 0 ≤ w n S) (hw₁ : ∀ n, ∑ S, w n S = 1)
    (hc : ∀ n S T, S.card = T.card → w n S = w n T)
    (hζ : ∀ᶠ n in atTop, 0 < ζ n) (hzeta : Tendsto ζ atTop (𝓝 0))
    (hlarge : Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ 3) atTop atTop)
    (htight : TightProfiles w ζ) : SimplicityComparison w := by sorry

theorem positive_simplicity (D : ℕ) (hp : PositiveProfiles D) : PositiveSimplicity D := by sorry

theorem fixed_threshold (D : ℕ) (hD : 4 ≤ D) (hp : PositiveProfiles D)
    (hr : PositiveRouting D) (m : ℕ → ℕ) :
    let scale := fun n => rescaled n D (m n)
    let q := fun n => prob uniformOrder (fun π : Ordering n =>
      occurs (⊤ : SimpleGraph (Fin (D+1))) (reveal π (m n)))
    (∀ t : ℝ, Tendsto scale atTop (𝓝 t) → Tendsto q atTop (𝓝 (tail (intensity D t) (D+1)))) ∧
    (Tendsto scale atTop atBot → Tendsto q atTop (𝓝 0)) ∧
    (Tendsto scale atTop atTop → Tendsto q atTop (𝓝 1)) := by sorry

theorem independent_threshold (D : ℕ) (hD : 4 ≤ D) (hp : PositiveProfiles D)
    (hr : PositiveRouting D)
    (p : ℕ → ℝ) (hprob : ∀ n, p n ∈ Set.Icc (0:ℝ) 1) :
    let scale := fun n : ℕ => ((n:ℝ)*p n-1) * (n:ℝ)^(1/(D:ℝ))
    let q := fun n => prob (independent (p n)) (occurs (n := n) (⊤ : SimpleGraph (Fin (D+1))))
    (∀ t : ℝ, Tendsto scale atTop (𝓝 t) → Tendsto q atTop (𝓝 (tail (intensity D t) (D+1)))) ∧
    (Tendsto scale atTop atBot → Tendsto q atTop (𝓝 0)) ∧
    (Tendsto scale atTop atTop → Tendsto q atTop (𝓝 1)) := by sorry

theorem arm_bound (D k n : ℕ) (hD : 4 ≤ D) (hk : 65536*(D+1)^4 ≤ k)
    (w : EdgeSet n → ℝ) (hw : ∀ S, 0 ≤ w S) (hw₁ : ∑ S, w S = 1)
    (hc : ∀ S T, S.card = T.card → w S = w T) :
    prob w (fun S => routeEligible D k S ∧ ¬ ∃ L, Nonempty (Router (host S) (D+1) L)) ≤
      16777216 * ((D:ℝ)+1)^6 / k := by sorry

theorem positive_routing (D : ℕ) (hD : 4 ≤ D) (hp : PositiveProfiles D) : PositiveRouting D := by sorry

theorem fixed_clique_threshold (D : ℕ) (hD : 4 ≤ D) (hp : PositiveProfiles D)
    (m : ℕ → ℕ) :
    let scale := fun n => rescaled n D (m n)
    let q := fun n => prob uniformOrder (fun π : Ordering n =>
      occurs (⊤ : SimpleGraph (Fin (D+1))) (reveal π (m n)))
    (∀ t : ℝ, Tendsto scale atTop (𝓝 t) → Tendsto q atTop (𝓝 (tail (intensity D t) (D+1)))) ∧
    (Tendsto scale atTop atBot → Tendsto q atTop (𝓝 0)) ∧
    (Tendsto scale atTop atTop → Tendsto q atTop (𝓝 1)) := by sorry

theorem independent_clique_threshold (D : ℕ) (hD : 4 ≤ D) (hp : PositiveProfiles D)
    (p : ℕ → ℝ) (hprob : ∀ n, p n ∈ Set.Icc (0:ℝ) 1) :
    let scale := fun n : ℕ => ((n:ℝ)*p n-1) * (n:ℝ)^(1/(D:ℝ))
    let q := fun n => prob (independent (p n)) (occurs (n := n) (⊤ : SimpleGraph (Fin (D+1))))
    (∀ t : ℝ, Tendsto scale atTop (𝓝 t) → Tendsto q atTop (𝓝 (tail (intensity D t) (D+1)))) ∧
    (Tendsto scale atTop atBot → Tendsto q atTop (𝓝 0)) ∧
    (Tendsto scale atTop atTop → Tendsto q atTop (𝓝 1)) := by sorry

theorem core_concentration (ζ : ℕ → ℝ) (hζ : ∀ᶠ n in atTop, 0 < ζ n)
    (hz : Tendsto ζ atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*ζ n^3 / Real.log n) atTop atTop) :
    TightProfiles (fun n => independent (ζ n / ((n:ℝ)*(1-Real.exp (-ζ n))+ζ n))) ζ := by sorry

theorem unconditional_profiles (D : ℕ) (hD : 4 ≤ D) : PositiveProfiles D := by sorry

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

end CliqueSubdivisionsChallenge
