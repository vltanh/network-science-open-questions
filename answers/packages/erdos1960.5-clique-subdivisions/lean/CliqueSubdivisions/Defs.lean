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

/-! Finite graphs, the full minimum-degree-two core and a supply of
disjoint arms for routing subdivisions. -/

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

def width (n D : ℕ) : ℝ := (n : ℝ) ^ (1 - 1 / (D : ℝ))

def rescaled (n D : ℕ) (m : ℝ) : ℝ := (2*m-n) / width n D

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

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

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

end Bare

namespace GrowingPivot.Bracket

/-- Twice the normalized excess at the step with m edges. -/
def stepZ (n m : ℕ) : ℝ := 2 * (2 * (m:ℝ) / n - 1)

end GrowingPivot.Bracket

namespace Arrival

namespace Exponential

/-- Independent streams indexed by degree and waiting time. -/
abbrev Ω := ℕ × ℕ → ℝ

/-- The first gap in stream d has index zero. -/
def gap (d i : ℕ) (ω : Ω) := ω (d,i)

/-- Time of arrival b on the unit intensity scale, with arrival zero at the origin. -/
def Γ (d b : ℕ) (ω : Ω) := ∑ i ∈ range b, gap d i ω

end Exponential

open Exponential

/-- Inverse integrated intensity applied to the arrival of rank b. -/
def lag (d b : ℕ) (ω : Ω) := ((d.factorial:ℝ)*Γ d b ω)^((d:ℝ)⁻¹)/2

end Arrival

end

end CliqueSubdivisions
