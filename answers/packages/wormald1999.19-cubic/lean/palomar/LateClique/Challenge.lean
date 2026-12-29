module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace LateClique

/-- Probability of fewer than three arrivals. -/
def miss (z : ℝ) : ℝ := (1 + z + z^2/2) / Real.exp z

/-- Cutoff for the clock run at speed equal to the active count minus three. -/
def budget (m : ℝ) : ℝ := Real.log m + 2 * Real.log (Real.log m) + 8

/-- Contribution from a reservation, with a bound on the ordinary duration. -/
def reserve (m T : ℝ) : ℝ :=
  m^4/24 * Real.exp (-(4 * budget m + 18 * T)) * (1/2 - m * miss (budget m))

end LateClique
-- END SHARED DEFINITIONS

-- BEGIN PROCESS DEFINITIONS
namespace LateClique

variable {V : Type}

abbrev Graph (V : Type) := V → V → Prop

def emptyGraph : Graph V := fun _ _ => False

/-- Addition of an undirected edge, presented by either ordered pair. -/
def link (G : Graph V) (x y : V) : Graph V := fun v w =>
  G v w ∨ (v = x ∧ w = y) ∨ (v = y ∧ w = x)

def Simple (G : Graph V) : Prop :=
  (∀ v, ¬ G v v) ∧ (∀ v w, G v w → G w v)

def separated (G : Graph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∉ S, ¬ G x y

/-- A nontrivial cut without an edge. -/
def disconnected (G : Graph V) : Prop :=
  ∃ S : Finset V, S.Nonempty ∧ (∃ v, v ∉ S) ∧ separated G S

variable [Fintype V]

def neighbors (G : Graph V) (v : V) := univ.filter (G v)

def deg (G : Graph V) (v : V) := #(neighbors G v)

def regular (d : ℕ) (G : Graph V) : Prop := ∀ v, deg G v = d

/-- The vertices of U that still have positive deficit. -/
def active (d : ℕ) (U : Finset V) (G : Graph V) := U.filter fun v => deg G v < d

/-- Every permissible undirected edge occurs in both orientations. -/
def options (d : ℕ) (U : Finset V) (G : Graph V) :=
  ((active d U G) ×ˢ (active d U G)).filter fun p => p.1 ≠ p.2 ∧ ¬ G p.1 p.2

/-- Expectation of a payoff after t steps of the random d-process.
A stopped graph stays fixed for all remaining steps. -/
def run (d : ℕ) (f : Graph V → ℝ) : ℕ → Graph V → ℝ
  | 0, G => f G
  | t+1, G =>
    if (options d univ G).Nonempty then
      (∑ p ∈ options d univ G, run d f t (link G p.1 p.2)) / #(options d univ G)
    else run d f t G

def indicator (E : Graph V → Prop) (G : Graph V) : ℝ := if E G then 1 else 0

/-- Terminal event probability. The horizon is the maximum possible number of edges. -/
def process (d : ℕ) (E : Graph V → Prop) : ℝ :=
  run d (indicator E) (d * Fintype.card V / 2) emptyGraph

def finish (n d : ℕ) : ℝ := process (V := Fin n) d (regular d)

def joint (n d : ℕ) : ℝ :=
  process (V := Fin n) d (fun G => regular d G ∧ disconnected G)

/-- Probability of a disconnected outcome given a regular finish, when finish is positive. -/
def conditional (n d : ℕ) : ℝ := joint n d / finish n d

/-- A simple partial graph confined to U with the required degree bound. -/
structure Valid (d : ℕ) (U : Finset V) (G : Graph V) : Prop where
  simple : Simple G
  inside : ∀ x y, G x y → x ∈ U
  bound : ∀ v, deg G v ≤ d

def deficit (d : ℕ) (U : Finset V) (G : Graph V) : ℕ :=
  ∑ v ∈ U, (d - deg G v)

/-- All vertices of U are saturated while all other vertices are untouched. -/
def prepared (d : ℕ) (U : Finset V) (G : Graph V) : Prop :=
  Valid d U G ∧ deficit d U G = 0

end LateClique
-- END PROCESS DEFINITIONS

-- BEGIN TERMINAL DEFINITIONS
namespace LateClique

variable {k : ℕ}

/-- Each edge is represented once, with its smaller endpoint first. -/
abbrev EdgeSet (k : ℕ) := Finset (Fin k × Fin k)

def star (E : EdgeSet k) (v : Fin k) := E.filter fun p => v = p.1 ∨ v = p.2

def Target (d : ℕ) (E : EdgeSet k) : Prop :=
  (∀ p ∈ E, p.1 < p.2) ∧ ∀ v, #(star E v) = d

def fullSet (k : ℕ) : EdgeSet k := univ.filter fun p => p.1 < p.2

def support (U : EdgeSet k) : Finset (Fin k) := univ.filter fun v => (star U v).Nonempty

/-- Missing target edges and forbidden internal edges between active vertices. -/
def insidePairs (E U : EdgeSet k) : EdgeSet k :=
  (support U ×ˢ support U).filter fun p => p.1 < p.2 ∧ p ∉ E \ U

def outsidePairs (j : ℕ) : ℝ := (j:ℝ) * ((2:ℕ)*(j:ℝ)-1)

def pairCount (E U : EdgeSet k) (j : ℕ) : ℝ :=
  outsidePairs j + (2:ℕ)*(#(support U):ℝ)*j + #(insidePairs E U)

/-- Exact terminal recurrence with 2j independent outside vertices of residual degree one.
U consists of the target edges still missing on the prescribed side. -/
def tailProb (E U : EdgeSet k) (j : ℕ) : ℝ :=
  if _h : U.Nonempty then
    ((if _ : j = 0 then 0 else outsidePairs j * tailProb E U (j-1)) +
      ∑ p ∈ U.attach, tailProb E (U.erase p.1) j) / pairCount E U j
  else 1
termination_by #U + j
decreasing_by
  · omega
  · rw [card_erase_of_mem p.2]
    have := card_pos.mpr _h
    omega

def layer (d e : ℕ) := (2*e+d-1)/d

def rising (D j r : ℕ) : ℝ := ∏ i ∈ range r, ((2:ℕ)*(j:ℝ)+D+i+1)

def scaled (E : EdgeSet k) (j : ℕ) := rising 0 j k * tailProb E E j

def charge (d : ℕ) (E U : EdgeSet k) (j : ℕ) :=
  rising k j (layer d #U) * tailProb E U j

def factor (d k J e : ℕ) : ℝ :=
  if layer d e = layer d (e-1) then 1/((2:ℕ)*(J:ℝ)+1)
  else ((2:ℕ)*(J:ℝ)+(2:ℕ)+k+layer d e)/((2:ℕ)*(J:ℝ)+1)

/-- An upper bound on the accumulated weighted contribution from a state. -/
def allowance (d J : ℕ) (E U : EdgeSet k) (j : ℕ) : ℝ :=
  if _h : U.Nonempty then
    charge d E U j / j + factor d k J #U *
      ∑ p ∈ U.attach, allowance d J E (U.erase p.1) j
  else charge d E U j / j
termination_by #U
decreasing_by
  rw [card_erase_of_mem p.2]
  have := card_pos.mpr _h
  omega

def tailError (d J : ℕ) (E : EdgeSet k) (j : ℕ) : ℝ :=
  (∑ p ∈ E, allowance d J E (E.erase p) j)/(2:ℕ)

end LateClique
-- END TERMINAL DEFINITIONS

-- BEGIN STATE DEFINITIONS
namespace LateClique

variable {k m : ℕ}

/-- A partial target on the first side and an independent active set on the other. -/
structure LastState (d : ℕ) (E U : EdgeSet k) (R : Finset (Fin m))
    (G : Graph (Fin k ⊕ Fin m)) : Prop where
  valid : Valid d univ G
  inside : ∀ x y : Fin k, x < y → (G (Sum.inl x) (Sum.inl y) ↔ (x,y) ∈ E \ U)
  separated : ∀ x y, ¬ G (Sum.inl x) (Sum.inr y)
  deficit : ∀ y, deg G (Sum.inr y) + (if y ∈ R then 1 else 0) = d
  independent : ∀ x ∈ R, ∀ y ∈ R, ¬ G (Sum.inr x) (Sum.inr y)

/-- Terminal regularity with the exact prescribed graph isolated on the first side. -/
def realizes (d : ℕ) (E : EdgeSet k) (G : Graph (Fin k ⊕ Fin m)) : Prop :=
  regular d G ∧ (∀ x y, ¬ G (Sum.inl x) (Sum.inr y)) ∧
    (∀ x y : Fin k, x < y → (G (Sum.inl x) (Sum.inl y) ↔ (x,y) ∈ E))

end LateClique
-- END STATE DEFINITIONS

-- BEGIN EXPOSURE DEFINITIONS
namespace LateClique

variable {V : Type} [Fintype V]

/-- Probability that a Poisson variable of mean x is less than r, for x nonnegative. -/
def poisson (r : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-x) * ∑ i ∈ range r, x^i / i.factorial

def ratio (d : ℕ) (G : Graph V) : ℝ :=
  (2:ℕ)*(#(active d univ G):ℝ) / #(options d univ G)

def stepSize (d : ℕ) (G : Graph V) : ℝ :=
  ratio d G + (4:ℕ)*(ratio d G)^2

/-- Remaining Poisson mass for the vertices with residual degree greater than b. -/
def mass (d b : ℕ) (G : Graph V) (x : ℝ) : ℝ :=
  ∑ v, poisson (d - deg G v - b) x

/-- Stopped expectation at a step horizon or before exceeding the remaining exposure. -/
def observe (d : ℕ) (f : Graph V → ℝ → ℝ) : ℕ → Graph V → ℝ → ℝ
  | 0, G, x => f G x
  | t+1, G, x =>
    if (options d univ G).Nonempty ∧ stepSize d G ≤ x then
      (∑ p ∈ options d univ G,
        observe d f t (link G p.1 p.2) (x-stepSize d G)) / #(options d univ G)
    else f G x

end LateClique
-- END EXPOSURE DEFINITIONS

-- BEGIN SMALL COMPONENT DEFINITIONS
namespace LateClique

variable {V : Type} [Fintype V]

/-- The exterior active vertices are independent and each needs one edge. -/
structure SmallState (d : ℕ) (S : Finset V) (G : Graph V) : Prop where
  valid : Valid d univ G
  separated : separated G S
  residual : ∀ x ∈ active d Sᶜ G, deg G x + 1 = d
  independent : ∀ x ∈ active d Sᶜ G, ∀ y ∈ active d Sᶜ G, ¬ G x y

/-- A complete isolated set with a saturated exterior. -/
def smallFinish (d : ℕ) (S : Finset V) (G : Graph V) : Prop :=
  separated G S ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → G x y) ∧ ∀ x ∉ S, deg G x = d

def smallProb (k j : ℕ) : ℝ :=
  ∏ i ∈ range j, ((2*i+1:ℕ):ℝ) / ((2*i+1+2*k:ℕ):ℝ)

end LateClique
-- END SMALL COMPONENT DEFINITIONS

-- BEGIN CLOCK DEFINITIONS
namespace LateClique

variable {V : Type} [Fintype V]

/-- Payoff after t steps, subtracting each exposure increment from x, even after the budget expires. -/
def track (d : ℕ) (f : Graph V → ℝ → ℝ) : ℕ → Graph V → ℝ → ℝ
  | 0, G, x => f G x
  | t+1, G, x =>
    if (options d univ G).Nonempty then
      (∑ p ∈ options d univ G,
        track d f t (link G p.1 p.2) (x-stepSize d G)) / #(options d univ G)
    else track d f t G x

def singles (d : ℕ) (G : Graph V) : Prop := ∀ v, d - deg G v ≤ 1

def ready (d : ℕ) (G : Graph V) : Prop :=
  singles d G ∧ ∀ x ∈ active d univ G, ∀ y ∈ active d univ G, ¬ G x y

def center (d m i : ℕ) : ℝ :=
  Real.log ((m:ℝ) * (Real.log m)^(d-1) / (((2:ℕ)*(d-1).factorial*i:ℕ):ℝ))

def clockSuccess (d m i : ℕ) (ε : ℝ) : ℝ :=
  track d (fun G x => if ready d G ∧ |x| ≤ ε then 1 else 0) (d*m/2-i)
    (emptyGraph : Graph (Fin m)) (center d m i)

end LateClique
-- END CLOCK DEFINITIONS

-- BEGIN COMPONENT LAW DEFINITIONS
namespace LateClique

/-- The even exterior volumes for the fixed degree. -/
def evenOrders (d : ℕ) : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {m | Even (d*m)}

def leftSide (k m : ℕ) : Finset (Fin k ⊕ Fin m) :=
  univ.image Sum.inl

def costScale (d n : ℕ) : ℝ := n * (Real.log n)^(d-1)

end LateClique
-- END COMPONENT LAW DEFINITIONS

-- BEGIN DISCONNECTION DEFINITIONS
namespace LateClique

def onePiece {V : Type} [Fintype V] (G : Graph V) (U : Finset V) : Prop :=
  U.Nonempty ∧ ∀ S : Finset V, S.Nonempty → S ⊂ U →
    ∃ x ∈ S, ∃ y ∈ U, y ∉ S ∧ G x y

def leadingShape {V : Type} [Fintype V] (d k : ℕ) (G : Graph V) : Prop :=
  disconnected G ∧ ∃ S : Finset V, #S = k ∧ smallFinish d S G ∧ onePiece G Sᶜ

def raw (n d : ℕ) : ℝ := process (V := Fin n) d disconnected

def rareRegularShape (n d : ℕ) : ℝ :=
  process (V := Fin n) d (fun G => regular d G ∧ leadingShape d (d+1) G) / joint n d

def minimumSize (n d : ℕ) : ℕ := if Even (d*(n-1)) then 1 else 2

def rareShape (n d : ℕ) : ℝ :=
  process (V := Fin n) d (leadingShape d (minimumSize n d)) / raw n d

def regularConstant (d : ℕ) (L : ℝ) : ℝ :=
  (((2:ℕ)*(d-1).factorial:ℕ):ℝ)^(d+1) * L / (d+1).factorial

def smallConstant (d k : ℕ) : ℝ :=
  ((d-1).factorial:ℝ)^k * (∏ i ∈ range k, ((2*i+1:ℕ):ℝ)) / k.factorial

def emptyCut {V : Type} [Fintype V] (η : ℝ) (G : Graph V) : Prop :=
  ∃ S : Finset V, η * Fintype.card V ≤ #S ∧
    η * Fintype.card V ≤ #Sᶜ ∧ separated G S

end LateClique
-- END DISCONNECTION DEFINITIONS

-- BEGIN COMPONENT MOMENT DEFINITIONS
namespace LateClique

variable {s k n K : ℕ}

def adjacency (E : EdgeSet k) : Graph (Fin k) :=
  fun x y => (x,y) ∈ E ∨ (y,x) ∈ E

def isomorphic {k' : ℕ} (E : EdgeSet k) (F : EdgeSet k') : Prop :=
  ∃ e : Fin k ≃ Fin k', ∀ x y, adjacency E x y ↔ adjacency F (e x) (e y)

abbrev AutoGroup (E : EdgeSet k) :=
  {e : Equiv.Perm (Fin k) // ∀ x y, adjacency E (e x) (e y) ↔ adjacency E x y}

abbrev Labeling (E : EdgeSet k) (G : Graph (Fin n)) (S : Finset (Fin n)) :=
  {e : Fin k ≃ ↥S // ∀ x y, G (e x).val (e y).val ↔ adjacency E x y}

abbrev Copies (E : EdgeSet k) (G : Graph (Fin n)) :=
  {S : Finset (Fin n) // separated G S ∧ Nonempty (Labeling E G S)}

abbrev Parts (r : Fin s → ℕ) := Σ i, Fin (r i)
abbrev Pieces (m r : Fin s → ℕ) := Σ u : Parts r, Fin (m u.1)

variable {m r : Fin s → ℕ}

def assembles (e : Pieces m r ≃ Fin K) (E : ∀ i, EdgeSet (m i)) (F : EdgeSet K) : Prop :=
  (∀ u : Parts r, ∀ x y,
    adjacency F (e ⟨u,x⟩) (e ⟨u,y⟩) ↔ adjacency (E u.1) x y) ∧
  ∀ u v : Parts r, u ≠ v → ∀ x y, ¬adjacency F (e ⟨u,x⟩) (e ⟨v,y⟩)

def orderedCopies (r : Fin s → ℕ) (E : ∀ i, EdgeSet (m i)) (G : Graph (Fin n)) :=
  ∏ i, (Fintype.card (Copies (E i) G)).descFactorial (r i)

def automorphismFactor (r : Fin s → ℕ) (E : ∀ i, EdgeSet (m i)) :=
  ∏ i, (Fintype.card (AutoGroup (E i)))^(r i)

def mixedMoment (n d : ℕ) (r : Fin s → ℕ) (E : ∀ i, EdgeSet (m i)) : ℝ :=
  run d (fun G : Graph (Fin n) => indicator (regular d) G * orderedCopies r E G)
    (d*n / 2) emptyGraph / finish n d

end LateClique
-- END COMPONENT MOMENT DEFINITIONS

-- BEGIN OUTSIDE MASS DEFINITIONS
namespace LateClique

variable {k K n : ℕ}

def occurrence (F : EdgeSet K) (f : Fin K ↪ Fin n) (G : Graph (Fin n)) : Prop :=
  (∀ x y, G (f x) (f y) ↔ adjacency F x y) ∧
  ∀ x v, G (f x) v → ∃ y, f y = v

abbrev Occurrences (F : EdgeSet K) (G : Graph (Fin n)) :=
  {f : Fin K ↪ Fin n // occurrence F f G}

def outsideSize (G : Graph (Fin n)) :=
  n - (univ.filter (onePiece G)).sup card

def shapes (d k : ℕ) := univ.filter (Target (k:=k) d)

def outsideMass (n d k : ℕ) :=
  process (V:=Fin n) d (fun G => regular d G ∧ outsideSize G = k) / finish n d

def outsideTail (n d k : ℕ) :=
  process (V:=Fin n) d (fun G => regular d G ∧ k ≤ outsideSize G) / finish n d

def outsideLabel (d : ℕ) (F : EdgeSet k) (G : Graph (Fin n)) : ℝ :=
  if regular d G ∧ outsideSize G = k then
    (Fintype.card (Occurrences F G):ℝ) / k.factorial else 0

def outsideShape (n d : ℕ) (F : EdgeSet k) :=
  run d (outsideLabel (n:=n) d F) (d*n / 2) emptyGraph / finish n d

end LateClique
-- END OUTSIDE MASS DEFINITIONS

-- BEGIN HISTORY DEFINITIONS
namespace LateClique

open Sum

variable {V : Type} {k m : ℕ}

/-- The accepted edges, as unordered pairs in chronological order. -/
abbrev EdgeHistory (V : Type) := List (Finset V)

/-- Each internal edge carries the number of exterior edges still to come. -/
abbrev Schedule (k : ℕ) := List (ℕ × Finset (Fin k))

/-- Expectation of a test of the final graph and its accepted edge history.
A step after stopping leaves no entry in the history. -/
def history [Fintype V] (d : ℕ) :
    ℕ → Graph V → (Graph V → EdgeHistory V → ℝ) → ℝ
  | 0, G, f => f G []
  | t+1, G, f =>
    if (options d univ G).Nonempty then
      (∑ p ∈ options d univ G, history d t (link G p.1 p.2)
        (fun H w => f H ({p.1, p.2} :: w))) / #(options d univ G)
    else history d t G f

def historyMean [Fintype V] (d : ℕ) (f : Graph V → EdgeHistory V → ℝ) :=
  history d (d * Fintype.card V / 2) emptyGraph f

/-- Split a history along a prescribed cut. Only used on histories with no crossing. -/
def readHistory : EdgeHistory (Fin k ⊕ Fin m) → Schedule k × EdgeHistory (Fin m)
  | [] => ([], [])
  | a :: w =>
    let z := readHistory w
    let b := univ.filter fun v => inr v ∈ a
    if b = ∅ then ((z.2.length, univ.filter fun x => inl x ∈ a) :: z.1, z.2)
    else (z.1, b :: z.2)

/-- Insert the internal edges according to their ranks, preserving ties in list order.
An oversized rank places the edge before the first exterior edge. -/
def insertSchedule : Schedule k → EdgeHistory (Fin m) → EdgeHistory (Fin k ⊕ Fin m)
  | [], w => w.map (fun a => a.image inr)
  | (j,a) :: σ, w =>
    ((w.take (w.length-j)).map fun b => b.image inr) ++
      a.image inl :: insertSchedule σ (w.drop (w.length-j))

def firstRank : Schedule k → ℕ
  | [] => 0
  | (j,_) :: _ => j

/-- Every edge of U occurs once, in nonincreasing rank order, with largest rank at most j. -/
def admissible (U : EdgeSet k) (j : ℕ) : Schedule k → Prop
  | [] => U = ∅
  | (r,a) :: σ => r ≤ j ∧ ∃ p ∈ U, a = {p.1, p.2} ∧ admissible (U.erase p) r σ

/-- The terminal recurrence with a test on the successful schedule. -/
def scheduleMean (E U : EdgeSet k) (j : ℕ) (f : Schedule k → ℝ) : ℝ :=
  if _h : U.Nonempty then
    ((if _ : j = 0 then 0 else outsidePairs j * scheduleMean E U (j-1) f) +
      ∑ p ∈ U.attach, scheduleMean E (U.erase p.1) j
        (fun σ => f ((j,{p.1.1, p.1.2}) :: σ))) / pairCount E U j
  else f []
termination_by #U+j
decreasing_by
  · omega
  · rw [card_erase_of_mem p.2]
    have := card_pos.mpr _h
    omega

def normalizer (E : EdgeSet k) : ℝ := ⨆ j, scaled E j

/-- Probability of a specified schedule under the limiting law. -/
def scheduleProb (E : EdgeSet k) (σ : Schedule k) : ℝ :=
  rising 0 (firstRank σ) k *
    scheduleMean E E (firstRank σ) (fun τ => if τ = σ then 1 else 0) / normalizer E

def markedMean (d : ℕ) (E : EdgeSet k) (g : Schedule k → EdgeHistory (Fin m) → ℝ) : ℝ :=
  historyMean d fun G w =>
    indicator (realizes d E) G * g (readHistory w).1 (readHistory w).2

def independentMean (d : ℕ) (E : EdgeSet k)
    (g : Schedule k → EdgeHistory (Fin m) → ℝ) : ℝ :=
  historyMean d fun _ w => ∑' σ, scheduleProb E σ * g σ w

/-- Label the internal vertices by S and the exterior vertices by its complement. -/
def cliqueLabels (k m : ℕ) (S : Finset (Fin (m+k))) (hs : #S = k) :
    Fin k ⊕ Fin m ≃ Fin (m+k) :=
  let e : Fin k ≃ ↥S := Fintype.equivOfCardEq (by simp [hs])
  let f : Fin m ≃ {v : Fin (m+k) // v ∉ S} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin,Fintype.card_subtype_compl,Fintype.card_coe,hs,Fintype.card_fin,
        Nat.add_sub_cancel])
  (e.sumCongr f).trans (Equiv.sumCompl (fun v => v ∈ S))

def uniformSites (k m : ℕ) (f : EdgeHistory (Fin (m+k)) → ℝ)
    (σ : Schedule k) (w : EdgeHistory (Fin m)) : ℝ :=
  (∑ S ∈ (univ : Finset (Fin (m+k))).powersetCard k,
    if h : #S = k then f ((insertSchedule σ w).map fun a => a.image (cliqueLabels k m S h))
    else 0) / (m+k).choose k

def disconnectedHistory (n d : ℕ) (f : EdgeHistory (Fin n) → ℝ) : ℝ :=
  (historyMean d fun G w => indicator (fun H => regular d H ∧ disconnected H) G * f w)
    / joint n d

end LateClique
-- END HISTORY DEFINITIONS

namespace LateClique

variable {k : ℕ}

/-- The first internal rank for a specified set of labels. -/
def siteRank (k m : ℕ) (S : Finset (Fin (m+k))) (h : #S = k)
    (w : EdgeHistory (Fin (m+k))) : ℕ :=
  firstRank (readHistory (w.map fun a => a.image (cliqueLabels k m S h).symm)).1

/-- There is a clique component whose first edge has at most j exterior edges after it. -/
def lateClique (d m j : ℕ) (G : Graph (Fin (m+(d+1)))) (w : EdgeHistory (Fin (m+(d+1)))) : Prop :=
  ∃ S, ∃ h : #S = d+1, smallFinish d S G ∧ siteRank (d+1) m S h w ≤ j

/-- Conditional probability of observing such a clique, given disconnection and regularity. -/
def timing (d m j : ℕ) : ℝ :=
  (historyMean d fun G w =>
    indicator (fun H => regular d H ∧ disconnected H) G *
      (if lateClique d m j G w then 1 else 0)) / joint (m+(d+1)) d

def rankCDF (E : EdgeSet k) (j : ℕ) := scaled E j / normalizer E

/-- Length of the shortest suffix containing a whole clique component.
If there is no such component, the length is recorded as zero. -/
def finalSpan (d m : ℕ) (G : Graph (Fin (m+(d+1)))) (w : EdgeHistory (Fin (m+(d+1)))) : ℕ :=
  if h : ∃ j, lateClique d m j G w then (d+1).choose 2 + Nat.find h else 0

/-- Conditional mean of the final segment length, given disconnection and regularity. -/
def spanMean (d m : ℕ) : ℝ :=
  (historyMean d fun G w =>
    indicator (fun H => regular d H ∧ disconnected H) G * finalSpan d m G w) /
      joint (m+(d+1)) d

/-- Conditional probability that a clique exists but the last r edges contain none. -/
def spanTail (d m r : ℕ) : ℝ :=
  (historyMean d fun G w =>
    indicator (fun H => regular d H ∧ disconnected H) G *
      (if r < finalSpan d m G w then 1 else 0)) / joint (m+(d+1)) d

end LateClique

open LateClique
open scoped Classical

namespace LateCliqueChallenge

theorem eligible (i a f : ℝ) (hi : 0 < i) (ha : 4 ≤ a) (hd : 2*i ≤ 3*a)
    (hf : a*(a-3)/2 ≤ f) : 1/f ≤ 18/i^2 := by sorry

theorem hazard (a b c a' b' c' : ℝ → ℝ)
    (hi : a 0 ≤ 1 ∧ b 0 ≤ 1 ∧ c 0 ≤ 1)
    (ha : ∀ t, 0 ≤ t → HasDerivAt a (a' t) t ∧ a' t ≤ -a t)
    (hb : ∀ t, 0 ≤ t → HasDerivAt b (b' t) t ∧ b' t ≤ a t - b t)
    (hc : ∀ t, 0 ≤ t → HasDerivAt c (c' t) t ∧ c' t ≤ b t - c t)
    (z : ℝ) (hz : 0 ≤ z) : c z ≤ miss z := by sorry

theorem cutoff (m : ℝ) (hm : 0 < m) (hl : 8 ≤ Real.log m) :
    m * miss (budget m) ≤ 1/8 := by sorry

theorem lower (m T : ℝ) (hm : 0 < m) (hl : 8 ≤ Real.log m) :
    1/(64 * Real.exp (32 + 18*T)) ≤ reserve m T * (Real.log m)^8 := by sorry

theorem separation (m p : ℕ → ℝ) (T : ℝ)
    (hm : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hp : ∀ᶠ n in Filter.atTop, reserve (m n) T ≤ p n) :
    Filter.Tendsto (fun n => (m n + 4)^2 * p n) Filter.atTop Filter.atTop := by sorry

theorem generator {I V : Type} (E : Finset I) (U : Finset V)
    (x y : I → V) (w : I → ℝ) (q r : V → ℝ)
    (hw : ∀ e ∈ E, 0 ≤ w e)
    (hq : ∀ h : V → ℝ, ∑ e ∈ E, w e * (h (x e) + h (y e)) = ∑ v ∈ U, q v * h v)
    (hr : ∀ v ∈ U, (q v - 1) * (r v ^ 2 - 1) ≤ 0) :
    ∑ e ∈ E, w e * (r (x e) * r (y e) - 1) ≤ (∑ v ∈ U, (r v ^ 2 - 1)) / 2 := by sorry

theorem switchBound {I J : Type} (A : Finset I) (B : Finset J)
    (p : I → ℝ) (q : J → ℝ) (s : I → J → ℝ) (L R : ℝ)
    (hl : 0 < L) (hr : 2*R ≤ L) (hq : ∀ j ∈ B, 0 ≤ q j)
    (hf : ∀ i ∈ A, L * p i ≤ ∑ j ∈ B, s i j)
    (hb : ∀ j ∈ B, ∑ i ∈ A, s i j ≤ R * q j) :
    2 * ∑ i ∈ A, p i ≤ ∑ j ∈ B, q j := by sorry

theorem tailLimit (p b d g h : ℕ → ℝ) (c : ℝ)
    (hb : ∀ j, 0 < b j) (hp : p 0 = 1) (h0 : g 0 = 1)
    (hd : ∀ j, d j * p (j+1) = b j * p j + h j)
    (hg : ∀ j, g (j+1) * b j = g j * d j)
    (hc : Filter.Tendsto (fun j : ℕ => (j:ℝ)^4 / g j) Filter.atTop (nhds c))
    (hs : Summable (fun j => g j * h j / b j))
    (hn : ∀ j, 0 < g j) :
    Filter.Tendsto (fun j : ℕ => (j:ℝ)^4 * p j) Filter.atTop
      (nhds (c * (1 + ∑' j, g j * h j / b j))) := by sorry

theorem terminal (V : Type) [Fintype V] (d : ℕ) (f : Graph V → ℝ) (t : ℕ) :
    run d f (d * Fintype.card V / 2 + t) emptyGraph =
      run d f (d * Fintype.card V / 2) emptyGraph := by sorry

theorem completion (V : Type) [Fintype V] (d : ℕ) (U : Finset V) (G : Graph V)
    (hd : 1 ≤ d) (hg : Valid d U G) (he : Even (deficit d U G))
    (ht : 4 * (d+1)^3 ≤ deficit d U G) :
    ∃ J : Graph V, prepared d U J ∧ ∀ x y, G x y → J x y := by sorry

theorem reservation (d k : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ U : Finset (Fin n), #Uᶜ = k →
      Even (d * #U) →
      c ≤ run d (indicator (prepared d U)) (d * #U / 2) emptyGraph *
        ((n:ℝ) * (Real.log n)^(d-1))^k := by sorry

theorem fixedFinish (d k : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, Even (d*n) → ∀ S : Finset (Fin n), #S = k →
      Even (d*k) → ∀ F : Graph (Fin n), prepared d S F →
      c ≤ process d (fun G => regular d G ∧ ∀ x y, F x y → G x y) *
        ((n:ℝ) * (Real.log n)^(d-1))^k := by sorry

theorem cliqueLower (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, Even (d*n) →
      c ≤ process (V := Fin n) d (fun G => regular d G ∧ disconnected G ∧
        ∃ S : Finset (Fin n), #S = d+1 ∧ separated G S ∧
          ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G x y) * (Real.log n)^(d^2-1) := by sorry

theorem logarithmicLower (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, Even (d*n) →
      0 < finish n d ∧ c ≤ joint n d * (Real.log n)^(d^2-1) ∧
        c ≤ conditional n d * (Real.log n)^(d^2-1) := by sorry

theorem wormald :
    Filter.Tendsto (fun m : ℕ => ((2*m : ℕ) : ℝ)^2 * conditional (2*m) 3)
      Filter.atTop Filter.atTop := by sorry

theorem tailLaw {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d) (E : EdgeSet k) (he : Target d E) :
    ∃ L : ℝ, 0 < L ∧
      Filter.Tendsto (fun j : ℕ => (j:ℝ)^k * tailProb E E j) Filter.atTop (nhds L) ∧
      (∀ J : ℕ, 1 ≤ J → scaled E J < 2^k * L ∧
        2^k * L ≤ scaled E J + tailError d J E J) ∧
      Filter.Tendsto (fun J => tailError d J E J) Filter.atTop (nhds 0) := by sorry

theorem cliqueLimit (d : ℕ) (hd : 3 ≤ d) :
    ∃ L : ℝ, ((d+1).factorial:ℝ) < 2^(d+1) * L ∧
      Filter.Tendsto (fun j : ℕ =>
        (j:ℝ)^(d+1) * tailProb (fullSet (d+1)) (fullSet (d+1)) j)
        Filter.atTop (nhds L) := by sorry

theorem tailLower {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d) (E : EdgeSet k) (he : Target d E)
    {L : ℝ} (hL : Filter.Tendsto (fun j : ℕ => (j:ℝ)^k * tailProb E E j)
      Filter.atTop (nhds L)) (J : ℕ) :
    scaled E J + rising 0 J k * (∑ p ∈ E, tailProb E (E.erase p) J) /
      (2*(J:ℝ)+k+1) < 2^k * L := by sorry

theorem tailProcess {m k d j : ℕ}
    (E U : EdgeSet k) (he : Target d E) (hu : U ⊆ E)
    (R : Finset (Fin m)) (hr : #R = 2*j) (G : Graph (Fin k ⊕ Fin m))
    (hg : LastState d E U R G) :
    run d (indicator (realizes d E)) (#U+j) G = tailProb E U j := by sorry

theorem exposureMean {V : Type} [Fintype V] (d b M t : ℕ) (hd : 1 ≤ d)
    (hm : 100*d^2 ≤ M) (ht : t+M = d * Fintype.card V / 2) (T : ℝ) (hT : 0 ≤ T) :
    observe d (mass d b) t (emptyGraph : Graph V) T ≤
      Real.exp (600*(d:ℝ)^4/M) * (Fintype.card V * poisson (d-b) T) := by sorry

theorem exposureTail {V : Type} [Fintype V] (d M t : ℕ) (hd : 1 ≤ d)
    (hm : 100*d^2 ≤ M) (ht : t+M = d * Fintype.card V / 2)
    (T z c : ℝ) (hT : 0 ≤ T) (hc : 0 < c) (hc' : c ≤ 1/2) :
    observe d (fun G x => if mass d 0 G x ≤ z then 1 else 0) t
        (emptyGraph : Graph V) T ≤
      Real.exp (c*z/(2*(1-c)) - c * (Fintype.card V * poisson d T)/2) := by sorry

theorem smallProcess {V : Type} [Fintype V] {d k j t : ℕ}
    (S : Finset V) (hs : #S = k) (hk : 1 ≤ k) (hd : k ≤ d)
    (G : Graph V) (hg : SmallState d S G) (ha : #(active d Sᶜ G) = 2*j)
    (ht : deficit d univ G / 2 ≤ t) :
    run d (indicator (smallFinish d S)) t G = smallProb k j ∧
      smallProb k j = ∏ i ∈ range k, ((2*i+1:ℕ):ℝ) / ((2*j+2*i+1:ℕ):ℝ) := by sorry

theorem smallLimit (k : ℕ) :
    Filter.Tendsto (fun j : ℕ => ((2*j:ℕ):ℝ)^k * smallProb k j)
      Filter.atTop (nhds (∏ i ∈ range k, ((2*i+1:ℕ):ℝ))) := by sorry

theorem smallLower (d k : ℕ) (hk : 1 ≤ k) (hd : k ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, Even (d*(n-k)) →
      c ≤ process (V := Fin n) d (fun G => disconnected G ∧
        ∃ S : Finset (Fin n), #S = k ∧ smallFinish d S G) *
          (Real.log n)^(k*(d-1)) := by sorry

theorem rapidExposure {V : Type} [Fintype V] (d M t : ℕ) (hd : 1 ≤ d)
    (hm : 100*d^2 ≤ M) (ht : t+M = d * Fintype.card V / 2)
    (T c : ℝ) (hT : 0 ≤ T) (hc : 0 < c) (hc' : c ≤ 1/2) :
    track d (fun _ x => if 0 ≤ x then 1 else 0) t (emptyGraph : Graph V) T ≤
      Real.exp (c*(2*M+1)/(2*(1-c)) - c*(Fintype.card V * poisson d T)/2) := by sorry

theorem clockLaw (d : ℕ) (hd : 2 ≤ d) (M : ℕ → ℕ)
    (hm : Filter.Tendsto M Filter.atTop Filter.atTop)
    (hs : Filter.Tendsto (fun m : ℕ => (M m:ℝ)^3 / Real.log m)
      Filter.atTop (nhds 0)) (ε : ℝ) (he : 0 < ε) :
    Filter.Tendsto (fun m => clockSuccess d m (M m) ε)
      Filter.atTop (nhds 1) := by sorry

theorem finishLaw (d : ℕ) (hd : 2 ≤ d) :
    Filter.Tendsto (fun n => finish n d) (evenOrders d) (nhds 1) := by sorry

theorem cutBound (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ k m : ℕ, 1 ≤ k → C*k ≤ m →
      process d (fun G => separated G (leftSide k m)) ≤
        (C*k / (m * (Real.log ((m:ℝ)/k))^(d-1)))^k := by sorry

theorem prescribedLaw {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d) (E : EdgeSet k)
    (he : Target d E) :
    ∃ L : ℝ, 0 < L ∧
      Filter.Tendsto (fun j : ℕ => (j:ℝ)^k * tailProb E E j) Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun m : ℕ => costScale d (m+k)^k *
        process (V := Fin k ⊕ Fin m) d (realizes d E))
        (evenOrders d) (nhds ((2*((d-1).factorial:ℝ))^k * L)) := by sorry

theorem tinyLaw {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d) (hkd : k ≤ d) :
    Filter.Tendsto (fun m : ℕ => costScale d (m+k)^k *
      process d (smallFinish d (leftSide k m))) (evenOrders d)
      (nhds (((d-1).factorial:ℝ)^k * ∏ i ∈ range k, ((2*i+1:ℕ):ℝ))) := by sorry

theorem macroscopic (d : ℕ) (hd : 3 ≤ d) (η : ℝ) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      process (V := Fin n) d (emptyCut η) ≤ Real.exp (-c*n) := by sorry

theorem disconnectionLaw (d : ℕ) (hd : 3 ≤ d) :
    ∃ L : ℝ, Filter.Tendsto (fun j : ℕ =>
      (j:ℝ)^(d+1) * tailProb (fullSet (d+1)) (fullSet (d+1)) j)
        Filter.atTop (nhds L) ∧
      ((d-1).factorial:ℝ)^(d+1) < regularConstant d L ∧
      Filter.Tendsto (fun n => conditional n d * (Real.log n)^(d^2-1))
        (evenOrders d) (nhds (regularConstant d L)) ∧
      Filter.Tendsto (fun n => rareRegularShape n d) (evenOrders d) (nhds 1) ∧
      Filter.Tendsto (fun n => raw n d * (Real.log n)^(minimumSize n d * (d-1)) /
        smallConstant d (minimumSize n d)) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun n => rareShape n d) Filter.atTop (nhds 1) := by sorry

theorem componentMoments {s K d : ℕ} (hd : 3 ≤ d) (hk : 1 ≤ K)
    (m r : Fin s → ℕ) (E : ∀ i, EdgeSet (m i)) (F : EdgeSet K)
    (hf : Target d F) (hc : ∀ i, onePiece (adjacency (E i)) univ)
    (hi : ∀ i j, i ≠ j → ¬isomorphic (E i) (E j))
    (e : Pieces m r ≃ Fin K) (he : assembles e E F) :
    ∃ L : ℝ, 0 < L ∧
      Filter.Tendsto (fun j : ℕ => (j:ℝ)^K * tailProb F F j)
        Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun n => mixedMoment n d r E * (Real.log n)^(K*(d-1)))
        (evenOrders d)
        (nhds ((2*((d-1).factorial:ℝ))^K * L / automorphismFactor r E)) := by sorry

theorem outsideLaw (d k : ℕ) (hd : 3 ≤ d) (hk : 1 ≤ k) :
    (∀ n : ℕ, 4*k ≤ n → ∑ F ∈ shapes d k, outsideShape n d F = outsideMass n d k) ∧
    ∃ A : EdgeSet k → ℝ,
      (∀ F ∈ shapes d k, ∃ L : ℝ, 0 < L ∧
        Filter.Tendsto (fun j : ℕ => (j:ℝ)^k * tailProb F F j)
          Filter.atTop (nhds L) ∧
        A F = (2*((d-1).factorial:ℝ))^k * L / k.factorial ∧
        Filter.Tendsto (fun n => outsideShape n d F * (Real.log n)^(k*(d-1)))
          (evenOrders d) (nhds (A F))) ∧
      Filter.Tendsto (fun n => outsideMass n d k * (Real.log n)^(k*(d-1)))
        (evenOrders d) (nhds (∑ F ∈ shapes d k, A F)) ∧
      Filter.Tendsto (fun n => outsideTail n d k * (Real.log n)^(k*(d-1)))
        (evenOrders d) (nhds (∑ F ∈ shapes d k, A F)) := by sorry

theorem conditionedOutside (d k : ℕ) (hd : 3 ≤ d) (hk : 1 ≤ k)
    (hs : (shapes d k).Nonempty) :
    (evenOrders d).NeBot ∧
      (∀ᶠ n in evenOrders d, 0 < finish n d ∧ 0 < outsideTail n d k) ∧
      Filter.Tendsto (fun n => outsideMass n d k / outsideTail n d k)
        (evenOrders d) (nhds 1) ∧
      ∃ L : EdgeSet k → ℝ, ∀ F ∈ shapes d k, 0 < L F ∧
        Filter.Tendsto (fun j : ℕ => (j:ℝ)^k * tailProb F F j)
          Filter.atTop (nhds (L F)) ∧
        Filter.Tendsto (fun n => outsideShape n d F / outsideTail n d k)
          (evenOrders d) (nhds (L F / ∑ H ∈ shapes d k, L H)) := by sorry

open Filter Topology in
theorem cubicConstant :
    ∃ L : ℝ, Tendsto (fun j : ℕ => (j:ℝ)^4 * tailProb (fullSet 4) (fullSet 4) j)
      atTop (𝓝 L) ∧
      74310320052973 / 10^12 < regularConstant 3 L ∧ regularConstant 3 L < 74310320052978 / 10^12 ∧
      Tendsto (fun n => conditional n 3 * (Real.log n)^8) (evenOrders 3)
        (𝓝 (regularConstant 3 L)) := by sorry

theorem scheduleLaw {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d) (E : EdgeSet k) (he : Target d E) :
    0 < normalizer E ∧
    Filter.Tendsto (scaled E) Filter.atTop (nhds (normalizer E)) ∧
    HasSum (scheduleProb E) 1 ∧
    (∀ σ, 0 ≤ scheduleProb E σ) ∧
    (∀ σ, 0 < scheduleProb E σ ↔ admissible E (firstRank σ) σ) ∧
    ∀ j : ℕ, HasSum (fun σ => if firstRank σ ≤ j then scheduleProb E σ else 0)
      (scaled E j / normalizer E) := by sorry

theorem rankTail {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d) (E : EdgeSet k) (he : Target d E) :
    ∃ S : ℝ, 0 < S ∧
      Filter.Tendsto (fun j : ℕ => rising 0 j k * ∑ p ∈ E, tailProb E (E.erase p) j)
        Filter.atTop (nhds S) ∧
      Filter.Tendsto (fun j : ℕ => (j:ℝ) * (1 - scaled E j / normalizer E))
        Filter.atTop (nhds (S / (2 * normalizer E))) ∧
      Filter.Tendsto (fun r : ℕ => ∑ j ∈ range r, (1 - scaled E j / normalizer E))
        Filter.atTop Filter.atTop := by sorry

theorem historyLaw {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d) (E : EdgeSet k) (he : Target d E) :
    (∀ᶠ m in evenOrders d, 0 < process (V := Fin k ⊕ Fin m) d (realizes d E)) ∧
    ∀ g : ∀ m, Schedule k → EdgeHistory (Fin m) → ℝ,
      (∀ m σ w, 0 ≤ g m σ w ∧ g m σ w ≤ 1) →
      Filter.Tendsto (fun m : ℕ => markedMean d E (g m) /
        process (V := Fin k ⊕ Fin m) d (realizes d E) - independentMean d E (g m))
        (evenOrders d) (nhds 0) := by sorry

theorem meanRank {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d) (E : EdgeSet k) (he : Target d E) :
    Filter.Tendsto (fun m : ℕ =>
      markedMean (m:=m) d E (fun σ _ => firstRank σ) /
        process (V := Fin k ⊕ Fin m) d (realizes d E))
      (evenOrders d) Filter.atTop := by sorry

theorem disconnectedHistoryLaw (d : ℕ) (hd : 3 ≤ d) :
    (∀ᶠ m in evenOrders d, 0 < joint (m+(d+1)) d) ∧
    ∀ f : ∀ m, EdgeHistory (Fin (m+(d+1))) → ℝ,
      (∀ m w, 0 ≤ f m w ∧ f m w ≤ 1) →
      Filter.Tendsto (fun m : ℕ =>
        disconnectedHistory (m+(d+1)) d (f m) -
          independentMean d (fullSet (d+1)) (uniformSites (d+1) m (f m)))
        (evenOrders d) (nhds 0) := by sorry

theorem cliqueTiming (d : ℕ) (hd : 3 ≤ d) (j : ℕ) :
    Filter.Tendsto (fun m => timing d m j) (evenOrders d)
      (nhds (rankCDF (fullSet (d+1)) j)) := by sorry

theorem cubicMedian :
    ∃ C : ℝ, Filter.Tendsto (fun n => conditional n 3 * (Real.log n)^8)
        (evenOrders 3) (nhds C) ∧
      rankCDF (fullSet 4) 0 = 16 / C ∧
      21531 / 10^5 < rankCDF (fullSet 4) 0 ∧ rankCDF (fullSet 4) 0 < 21532 / 10^5 ∧
      46362 / 10^5 < rankCDF (fullSet 4) 2 ∧ rankCDF (fullSet 4) 2 < 46363 / 10^5 ∧
      53754 / 10^5 < rankCDF (fullSet 4) 3 ∧ rankCDF (fullSet 4) 3 < 53755 / 10^5 := by sorry

theorem finalSpanLaw :
    (∀ d : ℕ, 3 ≤ d → Filter.Tendsto (spanMean d) (evenOrders d) Filter.atTop) ∧
    (∀ᶠ m in evenOrders 3, 1/2 < spanTail 3 m 8 ∧ spanTail 3 m 9 < 1/2) := by sorry

end LateCliqueChallenge
