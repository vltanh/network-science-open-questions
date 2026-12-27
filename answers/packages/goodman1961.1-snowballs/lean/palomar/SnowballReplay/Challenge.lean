module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Unseeded relationships in snowball sampling

In Goodman's design each person names k others. Interview the seeds, each
chosen independently with probability p, and follow s stages of nominations.
A target has s+k members. From each member the interviewed set after s
steps consists of exactly that group. The general results allow arbitrary
outgoing lists, group size m and interview horizon h at least s.

Replay the interviews after removing seeds in fully observed groups.
Groups still seen in full receive weight one. The remaining observations
receive inverse hit probability. The test uses only the recorded lists.
The saving in variance is the expected number of observed groups without
a seed divided by the hit probability.

The count inversion lemmas use conditional mean equations at fixed outside
seed count. Population constructions yielding those equations are separate.
Averaging over histories with a common final file gives a further variance
gain. At a horizon n at least the population size, closure gives a variance
lower bound for every estimate unbiased on each closed subpopulation.
-/

@[expose] public section

open Finset
noncomputable section

namespace SnowballReplay

/-- Arbitrary finite populations can be labelled by natural numbers. -/
abbrev People := Finset ℕ
abbrev Rows := ℕ → People
abbrev Groups := Finset People

/-- No nomination from the given population leaves it. -/
def Closed (g : Rows) (V : People) : Prop := ∀ x ∈ V, g x ⊆ V

/-- An interview supplies a set of distinct names, excluding its respondent. -/
def Lists (g : Rows) (V : People) (k : ℕ) : Prop :=
  Closed g V ∧ ∀ x ∈ V, (g x).card = k ∧ x ∉ g x

/-- Rows interviewed up through the indicated stage, starting at stage zero. -/
def reach (g : Rows) : ℕ → People → People
  | 0, S => S
  | n+1, S => reach g n S ∪ (reach g n S).biUnion g

/-- Targets of size m determined by s steps of nominations. -/
def targets (g : Rows) (s m : ℕ) (V : People) : Groups :=
  V.powerset.filter fun C => C.card = m ∧ ∀ x ∈ C, reach g s {x} = C

def members (T : Groups) : People := T.biUnion id

def outside (T : Groups) (S : People) : People := S \ members T

def hits (T : Groups) (S : People) : Groups :=
  T.filter fun C => ¬ Disjoint C S

def inside (T : Groups) (A : People) : Groups :=
  T.filter fun C => C ⊆ A

/-- Fully seen targets identified from the outgoing lists through stage h. -/
def found (g : Rows) (s m h : ℕ) (S : People) : Groups :=
  targets g s m (reach g h S)

/-- Remove every identified target seed before replaying the recorded nominations. -/
def covered (g : Rows) (s m h : ℕ) (S : People) : Groups :=
  let D := found g s m h S
  inside D (reach g h (outside D S))

/-- Every group has the prescribed size and distinct groups are disjoint. -/
def UniformBlocks (T : Groups) (m : ℕ) : Prop :=
  (∀ C ∈ T, C.card = m) ∧ ∀ C ∈ T, ∀ E ∈ T, C ≠ E → Disjoint C E

/-- The mass of the seed set S in V, used only for S contained in V. -/
def mass (p : ℝ) (V S : People) : ℝ :=
  p ^ S.card * (1-p) ^ (V.card - S.card)

/-- Expectation over all seed sets, with no ordering of the selected people. -/
def avg (p : ℝ) (V : People) (f : People → ℝ) : ℝ :=
  ∑ S ∈ V.powerset, mass p V S * f S

def variance (p : ℝ) (V : People) (f : People → ℝ) : ℝ :=
  avg p V fun S => (f S - avg p V f) ^ 2

/-- Expectation of an arbitrary test function on a binomial count. -/
def binomial (a : ℝ) (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (n+1), (n.choose i : ℝ) * (a^i * (1-a)^(n-i) * f i)

def hitChance (p : ℝ) (m : ℕ) : ℝ := 1 - (1-p)^m

/-- Number of groups still seen after erasing all identified target seeds. -/
def z (g : Rows) (s m h : ℕ) (S : People) : ℕ := (covered g s m h S).card

/-- Full observations that require an internal seed. -/
def need (g : Rows) (s m h : ℕ) (S : People) : ℕ :=
  (found g s m h S \ covered g s m h S).card

/-- Groups that have both internal seeds and external coverage. -/
def both (g : Rows) (s m h : ℕ) (S : People) : ℕ :=
  (hits (covered g s m h S) S).card

/-- Count of groups that are fully seen without any internal seed. -/
def missed (g : Rows) (s m h : ℕ) (S : People) : ℝ :=
  ((found g s m h S \ hits (found g s m h S) S).card : ℝ)

/-- Inverse probability weighting of every target with an initial member. -/
def simplified (g : Rows) (s m h : ℕ) (p : ℝ) (S : People) : ℝ :=
  (hits (found g s m h S) S).card / hitChance p m

/-- Give externally covered groups weight one and weight the remaining
observations by the reciprocal hit probability. -/
def estimate (g : Rows) (s m h : ℕ) (p : ℝ) (S : People) : ℝ :=
  (z g s m h S : ℝ) + (need g s m h S : ℝ) / hitChance p m

/-- A file is indexed by its interviewed set in a fixed population.
Histories are replayed from this set alone. -/
def fibre (g : Rows) (h : ℕ) (A : People) : Groups :=
  A.powerset.filter (fun S => reach g h S = A)

/-- Average over all histories compatible with the file.
Values on impossible files play no role. -/
def project (g : Rows) (h : ℕ) (p : ℝ) (f : People → ℝ) (A : People) : ℝ :=
  (∑ S ∈ fibre g h A, mass p A S * f S) / ∑ S ∈ fibre g h A, mass p A S

/-- Conditional mean of a difference of unmarked estimators at
fixed outside seed count. There are n uncovered and r covered groups. -/
def countMean (a : ℝ) (n r : ℕ) (J : ℕ → ℕ → ℝ) : ℝ :=
  binomial a n fun h => binomial a r fun y => J (h+y) (r-y)

end SnowballReplay

open SnowballReplay

namespace SnowballReplayChallenge

variable {g g' : Rows} {V S C B A J : People} {s m h k n : ℕ} {p a : ℝ}

theorem observable (hrows : ∀ x ∈ reach g h S, g x = g' x) (s m : ℕ) :
    found g s m h S = found g' s m h S ∧
    covered g s m h S = covered g' s m h S := by sorry

theorem erasure (hs : 0 < s) (ht : s ≤ h) (hV : Closed g V) (hS : S ⊆ V) :
    C ∈ covered g s m h S ↔
      C ∈ targets g s m V ∧ C ⊆ reach g h (S \ C) := by sorry

theorem joint (hs : 0 < s) (ht : s ≤ h) (hV : Closed g V)
    (hB : B ⊆ outside (targets g s m V) V) (p : ℝ) (f : ℕ → ℕ → ℕ → ℝ) :
    avg p (members (targets g s m V)) (fun I =>
      f (z g s m h (B ∪ I)) (need g s m h (B ∪ I)) (both g s m h (B ∪ I))) =
    binomial (hitChance p m) ((targets g s m V).card - z g s m h B)
      (fun i => binomial (hitChance p m) (z g s m h B) (f (z g s m h B) i)) := by sorry

theorem baseline (ht : s ≤ h) (hV : Closed g V) (hp : 0 < p) (hp' : p < 1) (hm : 0 < m) :
    avg p V (simplified g s m h p) = (targets g s m V).card ∧
    variance p V (simplified g s m h p) =
      (1-hitChance p m)/hitChance p m * (targets g s m V).card := by sorry

theorem exact_variance (hs : 0 < s) (ht : s ≤ h) (hV : Closed g V)
    (hp : 0 < p) (hp' : p < 1) (hm : 0 < m) :
    avg p V (estimate g s m h p) = (targets g s m V).card ∧
    variance p V (estimate g s m h p) =
      (1-hitChance p m)/hitChance p m *
        ((targets g s m V).card - avg p V (fun S => (z g s m h S : ℝ))) := by sorry

theorem expected_missed (hs : 0 < s) (ht : s ≤ h) (hV : Closed g V) (p : ℝ) (m : ℕ) :
    avg p V (missed g s m h) =
      (1-hitChance p m) * avg p V (fun S => (z g s m h S : ℝ)) := by sorry

theorem strict (hs : 0 < s) (ht : s ≤ h) (hV : Closed g V)
    (hp : 0 < p) (hp' : p < 1) (hm : 0 < m) :
    variance p V (estimate g s m h p) < variance p V (simplified g s m h p) ↔
      ∃ C ∈ targets g s m V, C ⊆ reach g h (V \ C) := by sorry

theorem diagnostics (hs : 0 < s) (ht : s ≤ h) (hV : Closed g V)
    (hp : 0 < p) (hp' : p < 1) (hm : 0 < m) :
    avg p V (fun S => (1-hitChance p m)/(hitChance p m)^2 * need g s m h S) =
      variance p V (estimate g s m h p) ∧
    avg p V (fun S => (1-hitChance p m)/hitChance p m * z g s m h S) =
      variance p V (simplified g s m h p) - variance p V (estimate g s m h p) := by sorry

theorem goodman (hs : 0 < s) (hk : 0 < k) (hV : Lists g V k)
    (hp : 0 < p) (hp' : p < 1) :
    avg p V (estimate g s (s+k) s p) = (targets g s (s+k) V).card ∧
    variance p V (simplified g s (s+k) s p) - variance p V (estimate g s (s+k) s p) =
      avg p V (missed g s (s+k) s) / (1-(1-p)^(s+k)) := by sorry

theorem no_coverage (ha : 0 < a) (f : ℕ → ℝ)
    (he : ∀ n, 0 < n → binomial a n f = n) (x : ℕ) :
    f x = x / a + (-(1-a)/a)^x * f 0 := by sorry

theorem count_inversion (ha : 0 < a) (ha' : a < 1) (J : ℕ → ℕ → ℝ)
    (h₀ : ∀ x, J x 0 = 0) (z : ℕ)
    (he : ∀ r ≤ z, 0 < r → ∀ n, countMean a n r J = 0) (x : ℕ) : J x z = 0 := by sorry

theorem marked_inversion (ha : 0 < a) (f : ℕ → ℝ) (z : ℕ)
    (he : ∀ n, binomial a n f = (z : ℝ) + n) (x : ℕ) :
    f x = z + x / a := by sorry

theorem same_file (hrows : ∀ x ∈ A, g x = g' x) (s m h : ℕ) (p : ℝ) :
    project g h p (estimate g s m h p) A =
      project g' h p (estimate g' s m h p) A := by sorry

theorem same_average (hs : 0 < s) (ht : s ≤ h) (hV : Closed g V) (hA : A ⊆ V)
    (hp : 0 < p) (hp' : p < 1) (hm : 0 < m) :
    project g h p (simplified g s m h p) A = project g h p (estimate g s m h p) A := by sorry

theorem project_formula (g : Rows) (s m h : ℕ) (hp : 0 < p) (hp' : p < 1) (hm : 0 < m)
    (A : People) (hF : (fibre g h A).Nonempty) :
    project g h p (estimate g s m h p) A =
      ((targets g s m A).card - (1-hitChance p m) *
        project g h p (fun S => (z g s m h S : ℝ)) A) / hitChance p m := by sorry

theorem average_gain (hs : 0 < s) (ht : s ≤ h) (hV : Closed g V)
    (hp : 0 < p) (hp' : p < 1) (hm : 0 < m) :
    variance p V (simplified g s m h p) -
      variance p V (fun S => project g h p (estimate g s m h p) (reach g h S)) =
    avg p V (missed g s m h) / hitChance p m +
      ((1-hitChance p m)/hitChance p m)^2 * avg p V
        (fun S => (z g s m h S -
          project g h p (fun I => (z g s m h I : ℝ)) (reach g h S))^2) := by sorry

theorem closure_mean (hV : Closed g V) (hs : 0 < s) (ht : s ≤ n) (hn : V.card ≤ n)
    (hp : 0 < p) (hp' : p < 1) (hm : 0 < m) (f : People → ℝ)
    (hu : ∀ I ⊆ V, Closed g I → avg p I f = (targets g s m I).card)
    (hS : S ⊆ V) :
    project g n p f (reach g n S) = estimate g s m n p S := by sorry

theorem closure_variance (hV : Closed g V) (hs : 0 < s) (ht : s ≤ n) (hn : V.card ≤ n)
    (hp : 0 < p) (hp' : p < 1) (hm : 0 < m) (f : People → ℝ)
    (hu : ∀ I ⊆ V, Closed g I → avg p I f = (targets g s m I).card) :
    variance p V f = (1-hitChance p m)/hitChance p m *
      ((targets g s m V).card - avg p V (fun S => (z g s m n S : ℝ))) +
        avg p V (fun S => (f S - estimate g s m n p S)^2) := by sorry

end SnowballReplayChallenge
