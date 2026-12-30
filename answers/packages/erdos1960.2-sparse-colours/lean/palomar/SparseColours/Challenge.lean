module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Finite experiments for occupation under deletion of a uniform star. -/

@[expose] public section

namespace SparseColours

open scoped BigOperators Classical

noncomputable section

/-- Uniform finite expectation. -/
def avg {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (Fintype.card A : ℝ)⁻¹ * ∑ a, f a

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Incidence as a real indicator. -/
def hit (touch : V → E → Bool) (v : V) (e : E) : ℝ :=
  if touch v e then 1 else 0

/-- Independent uniform occurrences, appended to a multiset. -/
def draws (g : Multiset E → ℝ) : ℕ → Multiset E → ℝ
  | 0, x => g x
  | n+1, x => avg fun e => draws g n (e ::ₘ x)

/-- The update of the history from which the whole star at v is deleted. -/
def censored (touch : V → E → Bool) (v : V) (e : E) (y : Multiset E) : Multiset E :=
  if touch v e then y else e ::ₘ y

/-- Expected sum of activity differences at all prefixes up to n, multiplied by
the final feasibility weight on the full history. Both histories see the same draws. -/
def loss (touch : V → E → Bool) (F G : Multiset E → ℝ) (v : V) :
    ℕ → Multiset E → Multiset E → ℝ
  | 0, x, y => (F x - F y) * G x
  | n+1, x, y => (F x - F y) * draws G (n+1) x +
      avg fun e => loss touch F G v n (e ::ₘ x) (censored touch v e y)

/-- Activity change from one extra occurrence at every prefix. -/
def gain (F G : Multiset E → ℝ) (e : E) : ℕ → Multiset E → ℝ
  | 0, x => (F (e ::ₘ x) - F x) * G (e ::ₘ x)
  | n+1, x => (F (e ::ₘ x) - F x) * draws G (n+1) (e ::ₘ x) +
      avg fun a => gain F G e n (a ::ₘ x)

/-- Expected difference for the star of a uniform root. -/
def starLoss (touch : V → E → Bool) (F G : Multiset E → ℝ)
    (n : ℕ) (x : Multiset E) : ℝ :=
  avg fun v => loss touch F G v n x x

end

end SparseColours
end

/-! Ordinary colouring and observations on finite paths of uniform ordered pairs. -/

@[expose] public section

namespace SparseColours

open scoped BigOperators Classical

noncomputable section

variable {V : Type*} [Fintype V]

/-- A uniform ordered edge, excluding the diagonal. -/
abbrev Pair (V : Type*) [Fintype V] := ↥(Finset.univ : Finset V).offDiag

def incident (v : V) (e : Pair V) : Bool := decide (v = e.val.1 ∨ v = e.val.2)

variable (q : ℕ) [NeZero q]

/-- Monochromatic occurrences counted with multiplicity. -/
def cost (x : Multiset (Pair V)) (c : V → Fin q) : ℕ :=
  (x.map (fun e => if c e.val.1 = c e.val.2 then 1 else 0)).sum

def opt (x : Multiset (Pair V)) : ℕ :=
  (Finset.univ.image (cost q x)).min' (Finset.univ_nonempty.image _)

def fatal (x : Multiset (Pair V)) (e : Pair V) : Prop :=
  opt q x < opt q (e ::ₘ x)

def active (x : Multiset (Pair V)) : Finset V :=
  Finset.univ.filter (fun v => ∃ e : Pair V, incident v e = true ∧ fatal q x e)

def fraction (x : Multiset (Pair V)) : ℝ :=
  ((active q x).card : ℝ) / Fintype.card V

def stage (r : ℕ) (x : Multiset (Pair V)) : ℝ :=
  if opt q x < r then 0 else if opt q x = r then fraction q x else 1

def feasible (r : ℕ) (x : Multiset (Pair V)) : ℝ :=
  if opt q x ≤ r then 1 else 0

def charged (r : ℕ) (x : Multiset (Pair V)) (e : Pair V) : ℝ :=
  if opt q x = r ∧ fatal q x e then 1 else 0

def activity (r : ℕ) (x : Multiset (Pair V)) : ℝ :=
  stage q r x * feasible q r x

variable {A E : Type*} [Fintype A]

def variance (f : A → ℝ) : ℝ := avg (fun a => f a ^ 2) - avg f ^ 2

/-- Prefix states including the starting multiset. -/
def history : {n : ℕ} → Multiset E → (Fin n → E) → Fin (n+1) → Multiset E
  | 0, x, _ => fun _ => x
  | _n+1, x, ω => Fin.cons x (history (ω 0 ::ₘ x) (Fin.tail ω))

/-- Sum of a state observable over every prefix in the finite horizon. -/
def total {n : ℕ} (F : Multiset E → ℝ) (x : Multiset E) (ω : Fin n → E) : ℝ :=
  ∑ i, F (history x ω i)

/-- Subsets of [0,M) of size l+r+1 with the element of rank l+1 at m. -/
def rankSets (M m l r : ℕ) : Finset (Finset ℕ) :=
  ((Finset.range M).powersetCard (l+r+1)).filter (fun s => m ∈ s ∧
    (s ∩ Finset.range m).card = l)


end

end SparseColours
end

/-! Finite tests for deleting vertices of small degree. -/

@[expose] public section

namespace SparseColours

open scoped BigOperators Classical

noncomputable section

variable {V : Type*} [Fintype V]

def star (x : Multiset (Pair V)) (v : V) : Multiset (Pair V) :=
  x.filter (fun e => incident v e = true)

def dropAt (x : Multiset (Pair V)) (v : V) : Multiset (Pair V) :=
  x.filter (fun e => incident v e ≠ true)

def other (v : V) (e : Pair V) : V := if v = e.val.1 then e.val.2 else e.val.1

def prune : List V → Multiset (Pair V) → Multiset (Pair V)
  | [], x => x
  | v :: vs, x => prune vs (dropAt x v)

/-- A deletion order that can be reversed greedily with q colours. -/
def peelable (q : ℕ) : List V → Multiset (Pair V) → Prop
  | [], _ => True
  | v :: vs, x => (star x v).card < q ∧ peelable q vs (dropAt x v)

end

end SparseColours
end

/-! Unavoidable equalities and branching alternatives of a colour class. -/

@[expose] public section

namespace SparseColours

open scoped BigOperators Classical

noncomputable section

variable {V : Type*} [Fintype V]
variable (q : ℕ) [NeZero q]

def tied (x : Multiset (Pair V)) (u v : V) : Prop :=
  ∀ c : V → Fin q, cost q x c = opt q x → c u = c v

def branch (x : Multiset (Pair V)) (u a b : V) : Prop :=
  ∀ c : V → Fin q, cost q x c = opt q x → c u = c a ∨ c u = c b

/-- A feasible colouring of the graph off u, with all neighbours of u identified. -/
def quotientOK (r : ℕ) (x : Multiset (Pair V)) (u : V) : Prop :=
  ∃ (c : V → Fin q) (a : Fin q), cost q (dropAt x u) c ≤ r ∧
     ∀ e ∈ x, incident u e = true → c (other u e) = a

end

end SparseColours
end

/-! Real-valued smoothing kernels and finite mixtures. -/

@[expose] public section

namespace SparseColours

open Filter Topology

noncomputable section

/-- The required properties of a centred Gaussian distribution function. -/
structure WindowKernel (F : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 < F x
  strict : StrictMono F
  continuous : Continuous F
  symmetric : ∀ x, F (-x) = 1 - F x
  left : Tendsto F atBot (𝓝 0)
  bound : ∃ d : ℝ, 0 < d ∧ ∀ x y, |F x - F y| ≤ d * |x - y|

/-- Evaluate the mixture at x. Its centres have already been normalised. -/
def mix {A : Type*} [Fintype A] (F : ℝ → ℝ) (z : A → ℝ) (x : ℝ) : ℝ :=
  avg fun a => F (x - z a)

/-- Conditional Laplace transform of a sequence of exponential spacings. -/
def spacing (rate : ℕ → ℝ) (start len : ℕ) (t : ℝ) : ℝ :=
  ∏ i ∈ Finset.range len, rate (start + i) / (rate (start + i) + t)

end

end SparseColours
end

/-! Descending active counts with a rising-factorial weight at each recorded rank. -/

@[expose] public section

namespace SparseColours

open scoped BigOperators Classical

noncomputable section

/-- Number of factors from the marked ranks in a list of steps. -/
def degreeSum : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, k) :: steps => degreeSum steps + k

/-- The active population a decreases by at least one at every deletion. -/
def allowed : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | h, (a, _) :: steps => 0 < a ∧ a ≤ h ∧ allowed (a-1) steps

/-- At state h with a active, the latest active rank in a uniform ordering is
m + 1 with probability (m choose (a-1)) / (h choose a). There remain m items.
The second entry of the step sets the degree of the rising factorial here.
Its starting point is shifted by the sum of degrees on later steps. -/
def chainMoment : ℕ → List (ℕ × ℕ) → ℝ
  | _, [] => 1
  | h, (a, k) :: steps =>
    ∑ m ∈ Finset.range h, (m.choose (a-1) : ℝ) / (h.choose a : ℝ) *
        ((m+1+degreeSum steps).ascFactorial k : ℝ) * chainMoment m steps

/-- Product of the active fractions with denominator shifted by the unused degree. -/
def chainProduct : List (ℕ × ℕ) → ℝ
  | [] => 1
  | (a, k) :: steps =>
    ((a : ℝ) / ((a : ℝ) + (degreeSum steps + k : ℕ))) * chainProduct steps

end

end SparseColours
end

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours

/-- Uniform words of oriented pairs with no repeated unoriented edge. -/
abbrev Fresh (V : Type) [Fintype V] (L : ℕ) :=
  {ω : Fin L → Pair V // Function.Injective
    (fun i => ({(ω i).val.1, (ω i).val.2} : Finset V))}

end SparseColours

end
end

@[expose] public section
open scoped Classical
noncomputable section

namespace SparseColours

variable (V : Type) [Fintype V] (q : ℕ) [NeZero q] (r : ℕ)

/-- Probability of a first failure at or before step m in the uniform simple graph
process. If no failure occurs the crossing index is one past the last edge. -/
def failureProb (m : ℕ) : ℝ := avg fun ω : Fresh V ((Fintype.card V).choose 2) =>
  if total (feasible q r) 0 ω.val ≤ m then 1 else 0

/-- Left quantile of the first failure index for a probability strictly between 0 and 1. -/
def crossingQuantile (a : ℝ) := sInf {m : ℕ | a ≤ failureProb V q r m}

end SparseColours

end
end

@[expose] public section
open scoped Classical
noncomputable section

namespace SparseColours

/-- Sum of the pre-crossing law through M possible crossing positions times
the mean fresh duration truncated at L, including the new crossing draw. -/
def restartPart (V : Type) [Fintype V] (q : ℕ) [NeZero q] (r M L : ℕ) : ℝ :=
  ∑ m ∈ Finset.range M, draws (fun x =>
    avg (charged q r x) * ∑ k ∈ Finset.range L, draws (feasible q r) k x) m
      (0 : Multiset (Pair V))

end SparseColours

end
end

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours

open Filter Topology

variable (q : ℕ) [NeZero q]

/-- Mean crossing index in the full simple graph process. -/
def meanAt (n r : ℕ) : ℝ :=
  avg fun ω : Fresh (Fin n) (n.choose 2) => total (feasible q r) 0 ω.val

/-- Edge density at the colourability threshold with a linear budget of s per vertex. -/
def threshold (s : ℝ) : ℝ :=
  limsup (fun n : ℕ => meanAt q n ⌊s * n⌋₊ / n) atTop

end SparseColours

end
end

@[expose] public section
open scoped Classical
noncomputable section

namespace SparseColours

/-- A proper colouring on a labelled graph with the edges in the given word. -/
def admits {n m : ℕ} (ω : Fresh (Fin n) m) (q : ℕ) : Prop :=
  ∃ f : Fin n → Fin q, ∀ i : Fin m, f (ω.val i).val.1 ≠ f (ω.val i).val.2

/-- The fixed-edge probability of chromatic number exactly q, for q ≥ 1. -/
def chromaticProb (n m q : ℕ) : ℝ := avg fun ω : Fresh (Fin n) m =>
  if admits ω q ∧ ¬ admits ω (q-1) then 1 else 0

/-- Lower endpoint of the density interval for chromatic number q, for q ≥ 3. -/
def lowerBoundary (q : ℕ) : ℝ :=
  if h : 3 < q then
    have : NeZero (q-1) := ⟨(Nat.sub_pos_of_lt (lt_trans (Nat.lt_succ_of_le (Nat.le_succ 1)) h)).ne'⟩
    threshold (q-1) 0
  else 1/2

end SparseColours

end
end

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours

variable {V A : Type} [Fintype V]

def edgeBag {m : ℕ} (ω : Fresh V m) : Multiset (Pair V) := ↑(List.ofFn ω.val)

/-- Adding an edge with an isolated first endpoint preserves the statistic. -/
def ignoresLeaves (F : Multiset (Pair V) → A) : Prop :=
  ∀ x (e : Pair V), (∀ a ∈ x, incident e.val.1 a ≠ true) → F (e ::ₘ x) = F x

/-- Distribution of a statistic under uniform sampling without replacement. -/
def statLaw (m : ℕ) (F : Multiset (Pair V) → A) (a : A) : ℝ :=
  avg fun ω : Fresh V m => if F (edgeBag ω) = a then 1 else 0

end SparseColours

end
end

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours

variable {V : Type} [Fintype V] (q : ℕ) [NeZero q] (r : ℕ)

/-- Starting with a feasible state, stop just before the first draw exceeding
the budget, or return the final state when every draw is feasible. -/
def lastSuccess : {L : ℕ} → Multiset (Pair V) → (Fin L → Pair V) → Multiset (Pair V)
  | 0, x, _ => x
  | _+1, x, ω => if opt q (ω 0 ::ₘ x) ≤ r then
      lastSuccess (ω 0 ::ₘ x) (Fin.tail ω) else x

end SparseColours

end
end

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours

open Filter Topology

/-- Chromatic number at a limiting edge density in the uniform simple model. -/
structure ChromaticLaw : Prop where
  first_gap : 1/2 < threshold 3 0
  palette_separation :
    (∀ (q : ℕ) [NeZero q], 3 ≤ q → threshold q 0 < threshold (q+1) 0) ∧
    Tendsto (fun q : ℕ => threshold (q+1) 0) atTop atTop
  convergence (q : ℕ) [NeZero q] (hq : 3 ≤ q) :
    Tendsto (fun n : ℕ => meanAt q n 0 / n) atTop (𝓝 (threshold q 0))
  typical (q : ℕ) [NeZero q] (hq : 3 ≤ q) {m : ℕ → ℕ} {c : ℝ}
    (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 c))
    (hl : lowerBoundary q < c) (hu : c < threshold q 0) :
    Tendsto (fun n => chromaticProb n (m n) q) atTop (𝓝 1)
  critical_choices (q : ℕ) [NeZero q] (hq : 3 ≤ q) {m : ℕ → ℕ}
    (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 (threshold q 0))) :
    Tendsto (fun n => chromaticProb n (m n) q + chromaticProb n (m n) (q+1)) atTop (𝓝 1) ∧
    (Tendsto (fun n => chromaticProb n (m n) q) atTop (𝓝 1) ↔
      Tendsto (fun n => ((m n:ℝ) - meanAt q n 0) / Real.sqrt n) atTop atBot) ∧
    (Tendsto (fun n => chromaticProb n (m n) (q+1)) atTop (𝓝 1) ↔
      Tendsto (fun n => ((m n:ℝ) - meanAt q n 0) / Real.sqrt n) atTop atTop) ∧
    ∀ u : ℝ, 0 < u → u < 1 →
      (Tendsto (fun n => chromaticProb n (m n) (q+1)) atTop (𝓝 u) ↔
        Tendsto (fun n => ((m n:ℝ) - crossingQuantile (Fin n) q 0 u) /
          Real.sqrt n) atTop (𝓝 0))
  critical_mixture (q : ℕ) [NeZero q] (hq : 3 ≤ q) {u : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∃ m : ℕ → ℕ, (∀ n, m n ≤ n.choose 2) ∧
      Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 (threshold q 0)) ∧
      Tendsto (fun n => chromaticProb n (m n) q) atTop (𝓝 (1-u)) ∧
      Tendsto (fun n => chromaticProb n (m n) (q+1)) atTop (𝓝 u)
  floor_chromatic (q : ℕ) [NeZero q] (hq : 3 ≤ q) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ chromaticProb n ⌊threshold q 0 * n⌋₊ (q+1)

/-- Width and variance bounds in the coupled simple graph process. -/
structure WidthLaw : Prop where
  simple_variance (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ r : ℕ, r ≤ R * Fintype.card V →
      variance (fun ω : Fresh V ((Fintype.card V).choose 2) =>
        total (feasible q r) 0 ω.val) ≤ C * (Fintype.card V : ℝ)
  linear_lower (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ {V : Type} [Fintype V],
      N ≤ Fintype.card V → ∀ r : ℕ, r ≤ R * Fintype.card V →
      c * (Fintype.card V : ℝ) ≤
        variance (fun ω : Fresh V ((Fintype.card V).choose 2) =>
          total (feasible q r) 0 ω.val)
  sharp_window (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ (c C : ℝ) (N : ℕ), 0 < c ∧ 0 < C ∧ ∀ {V : Type} [Fintype V],
      N ≤ Fintype.card V → ∀ r : ℕ, r ≤ R * Fintype.card V →
      c * Real.sqrt (Fintype.card V) ≤
          (crossingQuantile V q r b : ℝ) - crossingQuantile V q r a ∧
      (crossingQuantile V q r b : ℝ) - crossingQuantile V q r a ≤
          C * Real.sqrt (Fintype.card V)

/-- The width question and the mean lifetime of the independent continuation. -/
structure MainAnswer : Prop extends WidthLaw where
  restart_mean (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V], 2*q ≤ Fintype.card V →
      ∀ r : ℕ, r ≤ R * Fintype.card V →
      Tendsto (fun m => draws (feasible q r) m (0 : Multiset (Pair V))) atTop (𝓝 0) ∧
      ∃ s : ℝ, s ≤ C ∧ IsLUB (Set.range (fun p : ℕ × ℕ =>
        restartPart V q r p.1 p.2)) s ∧
      Tendsto (fun m => restartPart V q r m m) atTop (𝓝 s)

/-- Adjacent jump bounds and tails in the centred window. -/
structure LocalLaw : Prop where
  local_mass (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ R*n →
      ∀ m : ℕ, |(m:ℝ) - meanAt q n r| ≤ δ*n →
      let p := failureProb (Fin n) q r (m+1) - failureProb (Fin n) q r m
      c * Real.exp (-C * ((m:ℝ) - meanAt q n r)^2 / n) / Real.sqrt n ≤ p ∧
        p ≤ C / Real.sqrt n
  two_tails (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ R*n →
      ∀ m : ℕ, |(m:ℝ) - meanAt q n r| ≤ δ*n →
      let p := failureProb (Fin n) q r m
      let u := ((m:ℝ) - meanAt q n r)^2 / n
      c * Real.exp (-C * u) ≤ min p (1-p) ∧
        (meanAt q n r ≤ m → 1-p ≤ C * Real.exp (-c * u))
  late_mass (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ R*n →
      ∀ m : ℕ, meanAt q n r ≤ m → (m:ℝ) - meanAt q n r ≤ δ*n →
      let p := failureProb (Fin n) q r (m+1) - failureProb (Fin n) q r m
      let z := ((m:ℝ) - meanAt q n r)^2/n
      c * Real.exp (-C*z) ≤ Real.sqrt n * p ∧ Real.sqrt n * p ≤ C * Real.exp (-c*z)

/-- Width, variance and local estimates at bounded defect density. -/
structure CrossingWindow : Prop extends WidthLaw, LocalLaw

/-- Limiting density, finite mean comparison and the onset of positive cost. -/
structure LocationLaw : Prop where
  threshold_location (q : ℕ) [NeZero q] (hq : 3 ≤ q) {s : ℝ} (hs : 0 ≤ s) :
    1/2 < threshold q s ∧
    (∀ r : ℕ → ℕ, Tendsto (fun n => (r n:ℝ) / n) atTop (𝓝 s) →
      Tendsto (fun n => meanAt q n (r n) / n) atTop (𝓝 (threshold q s))) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      meanAt q n ⌊s*n⌋₊ ≤ threshold q s * n + C * Real.sqrt n + 1
  budget_curve (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ R →
      y-x ≤ threshold q y - threshold q x ∧
      threshold q y - threshold q x ≤ C * (Real.sqrt y - Real.sqrt x)
  uniform_location (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s → s ≤ R → ∀ n : ℕ,
      meanAt q n ⌊s*n⌋₊ ≤ threshold q s * n + C * Real.sqrt n + 1
  failure_sides (q : ℕ) [NeZero q] (hq : 3 ≤ q) {s c : ℝ} (hs : 0 ≤ s)
    {m r : ℕ → ℕ} (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 c))
    (hr : Tendsto (fun n => (r n:ℝ) / n) atTop (𝓝 s)) :
    (c < threshold q s →
      Tendsto (fun n => failureProb (Fin n) q (r n) (m n)) atTop (𝓝 0)) ∧
    (threshold q s < c →
      Tendsto (fun n => failureProb (Fin n) q (r n) (m n)) atTop (𝓝 1))
  quadratic_onset (q : ℕ) [NeZero q] (hq : 3 ≤ q) :
    ∃ b C c : ℝ, 0 < b ∧ 0 < C ∧ 0 < c ∧
      ∀ n m r : ℕ, ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      (threshold q 0 + δ) * n ≤ m → (r:ℝ) ≤ b*δ^2*n →
      1 - failureProb (Fin n) q r m ≤ C * Real.exp (-c*δ^2*n)

/-- Limiting probabilities at critical density and tests on edge counts. -/
structure CriticalTests : Prop where
  critical_probabilities (q : ℕ) [NeZero q] (hq : 3 ≤ q) {s u : ℝ}
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hu' : u ≤ 1)
    {r : ℕ → ℕ} (hr : Tendsto (fun n => (r n:ℝ) / n) atTop (𝓝 s)) :
    ∃ m : ℕ → ℕ, (∀ n, m n ≤ n.choose 2) ∧
      Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 (threshold q s)) ∧
      Tendsto (fun n => failureProb (Fin n) q (r n) (m n)) atTop (𝓝 u)
  critical_extremes (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ)
    {m r : ℕ → ℕ} (hr : ∀ᶠ n in atTop, r n ≤ R*n) :
    (Tendsto (fun n => failureProb (Fin n) q (r n) (m n)) atTop (𝓝 0) ↔
      Tendsto (fun n => ((m n:ℝ) - meanAt q n (r n)) / Real.sqrt n) atTop atBot) ∧
    (Tendsto (fun n => failureProb (Fin n) q (r n) (m n)) atTop (𝓝 1) ↔
      Tendsto (fun n => ((m n:ℝ) - meanAt q n (r n)) / Real.sqrt n) atTop atTop)
  critical_interior (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ)
    {m r : ℕ → ℕ} (hr : ∀ᶠ n in atTop, r n ≤ R*n) {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    Tendsto (fun n => failureProb (Fin n) q (r n) (m n)) atTop (𝓝 u) ↔
      Tendsto (fun n => ((m n:ℝ) - crossingQuantile (Fin n) q (r n) u) /
        Real.sqrt n) atTop (𝓝 0)
  floor_probability (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0 ≤ s → s ≤ R →
      c ≤ failureProb (Fin n) q ⌊s*n⌋₊ ⌊threshold q s*n⌋₊

/-- Threshold curve and critical probability tests. -/
structure DefectCurve : Prop extends LocationLaw, CriticalTests

/-- Active fraction integrated over the level of the last successful prefix. -/
structure OccupationEstimates : Prop where
  stopped_weight (Γ : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r L : ℕ, L ≤ Γ * Fintype.card V →
      ∀ W : Multiset (Pair V) → ℝ, Monotone W → 0 ≤ W 0 →
      avg (fun ω : Fin L → Pair V => total (fun x => activity q r x * W x) 0 ω) ≤
        K * avg (fun ω : Fin L → Pair V => W (lastSuccess q r 0 ω))
  exponential_occupation (Γ : ℕ) :
    ∃ t : ℝ, 0 < t ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r L : ℕ, L ≤ Γ * Fintype.card V →
      avg (fun ω : Fin L → Pair V => Real.exp (t * total (activity q r) 0 ω)) ≤ 2
  capped_variance (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r L : ℕ, L ≤ Γ * Fintype.card V →
      variance (fun ω : Fin L → Pair V => total (feasible q r) 0 ω) ≤ C * L
  late_independent (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r L : ℕ, L ≤ Γ * Fintype.card V →
      let H : (Fin L → Pair V) → ℝ := total (feasible q r) 0
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        avg (fun ω => Real.exp (t * (H ω - avg H))) ≤ Real.exp (C * L * t^2)
  uniform_occupation (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ t B : ℝ, 0 < t ∧ 0 < B ∧ ∀ {V : Type} [Fintype V], 2*q ≤ Fintype.card V →
      ∀ r : ℕ, r ≤ R * Fintype.card V →
      (∀ L : ℕ, avg (fun ω : Fin L → Pair V =>
        Real.exp (t * total (activity q r) 0 ω)) ≤ B) ∧
      (∀ L : ℕ, L ≤ (Fintype.card V).choose 2 → avg (fun ω : Fresh V L =>
        Real.exp (t * total (activity q r) 0 ω.val)) ≤ B)

/-- Effect of one insertion on the laws of statistics invariant under leaf insertion. -/
structure LeafComparison : Prop where
  sensitivity (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m < Γ*n →
      ∀ F : Multiset (Pair (Fin n)) → ℝ, ignoresLeaves F →
      let X := fun ω : Fresh (Fin n) m => F (edgeBag ω)
      let Y := fun ω : Fresh (Fin n) (m+1) => F (edgeBag ω)
      n * (avg X - avg Y)^2 ≤ C * (variance X + variance Y)
  hellinger (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m < Γ*n →
      ∀ {A : Type} [Fintype A] (F : Multiset (Pair (Fin n)) → A), ignoresLeaves F →
      n * ∑ a : A, (Real.sqrt (statLaw m F a) - Real.sqrt (statLaw (m+1) F a))^2 ≤ C

end SparseColours

end
end

/-! A random translation of the whole observation interval by independent fair coins. -/

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours

/-- Number of heads in a string of coin flips. -/
def heads {b : ℕ} (σ : Fin b → Bool) : ℕ :=
  (univ.filter fun i => σ i = true).card

/-- Expectation against the law of the number of heads in b independent fair flips. -/
def fairMean (b : ℕ) (f : ℕ → ℝ) : ℝ :=
  avg fun σ : Fin b → Bool => f (heads σ)

/-- A bounded response to an independent binomial shift, up to uniform additive error. -/
def BinApprox (t L b : ℕ) (ε : ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ g : ℕ → ℝ, (∀ i, |g i| ≤ 1) ∧ ∀ i, t ≤ i → i ≤ L →
    |f i - fairMean b (fun j => g (i-t+j))| ≤ ε

/-- Prefix multiset of the word, constant after the end of the word. -/
def prefixBag {V : Type} [Fintype V] {M : ℕ} (ω : Fresh V M) (m : ℕ) :
    Multiset (Pair V) := ↑((List.ofFn ω.val).take m)

/-- Observations outside the interval are set to the value at the empty graph. -/
def onBand {V A : Type} [Fintype V] (t L : ℕ) (F : Multiset (Pair V) → A)
    (x : ℕ → Multiset (Pair V)) (m : ℕ) : A :=
  if t ≤ m ∧ m ≤ L then F (x m) else F 0

/-- A common translation for the laws of all statistics invariant under leaf insertion.
The bound is tested against every bounded function of the entire observed path. -/
def PathShift (n t L b : ℕ) (ε : ℝ) : Prop :=
  ∃ Y : Fresh (Fin n) (L+t) → (Fin t → Bool) → ℕ → Multiset (Pair (Fin n)),
    (∀ ω σ, Monotone (Y ω σ)) ∧
    ∀ {A : Type} (F : Multiset (Pair (Fin n)) → A), ignoresLeaves F →
    ∀ φ : (ℕ → A) → ℝ, (∀ p, |φ p| ≤ 1) →
    |avg (fun ω : Fresh (Fin n) (L+t) => φ (onBand t L F (prefixBag ω))) -
      avg (fun ω => avg (fun σ => fairMean b fun j =>
        φ (onBand t L F (fun m => Y ω σ (m-t+j)))))| ≤ ε

/-- Smoothing throughout a positive linear interval, uniformly in its starting point. -/
def BinomialShift : Prop :=
  ∀ D Γ : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ t : ℕ, n ≤ D*t → t ≤ Γ*n →
    ∃ b : ℕ, c*n ≤ b ∧ b ≤ t ∧ PathShift n t (Γ*n) b (Real.exp (-c*n))

end SparseColours

end
end

@[expose] public section
open Filter
open scoped Classical
noncomputable section

namespace SparseColours

/-- Uniform estimates at every order for unit differences of fixed-size laws
and matching lower bounds for the failure distribution in the central window. -/
structure SharpDifferences : Prop where
  statistic (D Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ U : Multiset (Pair (Fin n)) → ℝ, ignoresLeaves U → (∀ x, |U x| ≤ 1) →
      ∀ m k : ℕ, 1 ≤ m → 1 ≤ k → n ≤ D*m → m+k ≤ Γ*n →
        |(fwdDiff 1)^[k] (fun i => avg fun ω : Fresh (Fin n) i => U (edgeBag ω)) m| ≤
          (C * Real.sqrt ((k:ℝ)/n))^k
  failure (D Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r m k : ℕ,
      1 ≤ m → 1 ≤ k → n ≤ D*m → m+k ≤ Γ*n →
        |(fwdDiff 1)^[k] (failureProb (Fin n) q r) m| ≤
          (C * Real.sqrt ((k:ℝ)/n))^k
  central (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R k : ℕ) (hk : 1 ≤ k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ R*n →
      ∃ m : ℕ, 1 ≤ m ∧ m+k ≤ n.choose 2 ∧ |(m:ℝ) - meanAt q n r| ≤ C * Real.sqrt n ∧
        c ≤ |(fwdDiff 1)^[k] (failureProb (Fin n) q r) m| * (Real.sqrt n)^k

end SparseColours

end
end

@[expose] public section
open Finset
noncomputable section

namespace SparseColours

open Filter Topology

/-- Probability that a Poisson variable of mean twice the edge density
is at least q minus one. -/
def endpointTail (q : ℕ) (d : ℝ) : ℝ :=
  1 - Real.exp (-(((2:ℕ):ℝ)*d)) * ∑ j ∈ range (q-1), (((2:ℕ):ℝ)*d)^j / j.factorial

/-- Chord bounds for the critical edge density as the defect budget varies. -/
structure BudgetSlope : Prop where
  endpoint_bound (q : ℕ) [NeZero q] (hq : 3 ≤ q) {s t R : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ R) :
    (q:ℝ) * (t-s) ≤ (endpointTail q (threshold q R))^2 * (threshold q t - threshold q s)
  strict_increment (q : ℕ) [NeZero q] (hq : 3 ≤ q) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) :
    (q:ℝ) * (t-s) < threshold q t - threshold q s
  upper (q : ℕ) [NeZero q] (hq : 3 ≤ q) {t z : ℝ} (ht : 0 ≤ t) (hz : 0 < z) :
    (1 - Real.exp (-z)) * threshold q t ≤ (q:ℝ) * (Real.log q + z*t)
  optimal (q : ℕ) [NeZero q] (hq : 3 ≤ q) :
    Tendsto (fun t : ℝ => threshold q t / t) atTop (𝓝 (q:ℝ))

end SparseColours

end
end

@[expose] public section
open Filter
noncomputable section

namespace SparseColours

/-- Bounds on the slope of every chord ending at a given budget. -/
structure ChordLimit : Prop where
  thinning (q : ℕ) [NeZero q] (hq : 3 ≤ q) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    t * (threshold q t - threshold q s) ≤ (t-s) * threshold q t
  uniform (q : ℕ) [NeZero q] (hq : 3 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ s : ℝ, 0 ≤ s → s < t →
      (q:ℝ) < (threshold q t - threshold q s)/(t-s) ∧
      (threshold q t - threshold q s)/(t-s) < (q:ℝ)+ε

end SparseColours

end
end

/-! The common binomial component of the joint law of first failure times. -/

@[expose] public section

open scoped Classical
noncomputable section

namespace SparseColours

/-- The coordinate (i,r) uses p+i colours and permits r monochromatic edges. -/
abbrev HitIndex (p Q R n : ℕ) := Fin (Q+1-p) × Fin (R*n+1)

/-- First infeasible indices in the same uniform ordering of all simple edges.
An always feasible coordinate has value one past the final index. -/
def hitTimes (p Q R n : ℕ) [NeZero p] (ω : Fresh (Fin n) (n.choose 2)) :
    HitIndex p Q R n → ℕ :=
  fun i => ⌊total (feasible (p+i.1.val) i.2.val) 0 ω.val⌋₊

/-- All signed differences, retaining the labels of the crossing times. -/
def hitDiff {I : Type} (x : I → ℕ) (i j : I) : ℤ := (x i : ℤ) - x j

/-- Excess of edges over vertices in the smallest obstruction to p-colourability. -/
def paletteExcess (p : ℕ) : ℕ := (p+1)*(p-2)/2

end SparseColours

end
end

/-! Optimal error for nonnegative crossing times under a common binomial translation. -/

@[expose] public section

open Filter
open scoped Classical
noncomputable section

namespace SparseColours

/-- The common shift and parity estimates have an error exponent determined
by the smallest palette in the rectangle of crossing times. -/
def SharpJointShift : Prop :=
  ∀ (p Q R : ℕ) [NeZero p], 3 ≤ p → p ≤ Q →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∃ (b M : ℕ) (Z : Fin M → HitIndex p Q R n → ℕ), c*n ≤ b ∧ 0 < M ∧
    (∀ f : (HitIndex p Q R n → ℕ) → ℝ, (∀ x, |f x| ≤ 1) →
      |avg (fun ω => f (hitTimes p Q R n ω)) -
        avg (fun s => fairMean b (fun j => f (fun i => Z s i + j)))| ≤ C/(n:ℝ)^paletteExcess p) ∧
    ∀ (i : HitIndex p Q R n) (g : (HitIndex p Q R n → HitIndex p Q R n → ℤ) → ℝ),
      (∀ d, |g d| ≤ 1) →
      |avg (fun ω =>
        let h := hitTimes p Q R n ω
        (-1 : ℝ) ^ h i * g (hitDiff h))| ≤ C/(n:ℝ)^paletteExcess p

/-- The event that proper p-colourability has already failed at t. -/
def earlyProper {p Q R n : ℕ} (hQ : p ≤ Q) (t : ℕ) (x : HitIndex p Q R n → ℕ) : ℝ :=
  if x (⟨0, Nat.sub_pos_of_lt (Nat.lt_succ_of_le hQ)⟩, ⟨0, Nat.zero_lt_succ _⟩) ≤ t then 1 else 0

/-- One test separates the law from every translation by a binomial with at
least a*n trials. The pointwise estimate persists under all independent mixtures. -/
def ShiftObstruction : Prop :=
  ∀ (p Q R : ℕ) [NeZero p], 3 ≤ p → ∀ (hQ : p ≤ Q) (a : ℝ), 0 < a →
    ∃ (D : ℕ) (c : ℝ), 0 < D ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ b : ℕ, a*n ≤ b → ∀ z : HitIndex p Q R n → ℕ,
        c/(n:ℝ)^paletteExcess p ≤ avg (fun ω => earlyProper hQ (n/D) (hitTimes p Q R n ω)) -
          fairMean b (fun j => earlyProper hQ (n/D) (fun i => z i + j))

end SparseColours

end
end

/-! The transition from small dense obstructions to Gaussian upper bounds. -/

@[expose] public section
open Filter
noncomputable section

namespace SparseColours

/-- A Gaussian upper bound through a linear interval before the mean. -/
def GaussianEarly (q : ℕ) [NeZero q] (r : ℕ → ℕ) : Prop :=
  ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ m : ℕ, (m:ℝ) ≤ meanAt q n (r n) → meanAt q n (r n) - m ≤ δ*n →
      failureProb (Fin n) q (r n) m ≤ C * Real.exp (-c * (meanAt q n (r n)-m)^2 / n)

/-- A budget-dependent bound, a small-subgraph obstruction and the exact criterion
for a Gaussian bound on the early side. -/
structure EarlyLaw : Prop where
  upper (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ r : ℕ, r ≤ R*n → ∀ m : ℕ, (m:ℝ) ≤ meanAt q n r →
        let u := min (r:ℝ) ((meanAt q n r - m) * Real.sqrt r / Real.sqrt n)
        failureProb (Fin n) q r m ≤ C * Real.exp (-c * u^2 / n)
  obstruction (q : ℕ) [NeZero q] (hq : 3 ≤ q) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ r m : ℕ, C*(r+1) ≤ m → m ≤ n.choose 2 →
      C*(r+1) ≤ n → (((r:ℝ)+1)/n)^(C*(r+1)) ≤ failureProb (Fin n) q r m
  positive_budget (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, a*n ≤ r → r ≤ R*n →
      ∀ m : ℕ, (m:ℝ) ≤ meanAt q n r →
        let p := failureProb (Fin n) q r m
        let d := failureProb (Fin n) q r (m+1) - p
        max p (Real.sqrt n * d) ≤ C * Real.exp (-c * (meanAt q n r - m)^2 / n)
  criterion (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ)
      {r : ℕ → ℕ} (hr : ∀ᶠ n in atTop, r n ≤ R*n) :
    GaussianEarly q r ↔ ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, a*n ≤ r n

end SparseColours

end
end

/-! The centred distribution function on a square-root mesh and its local limits. -/

@[expose] public section
open Filter Topology
open scoped Classical
noncomputable section

namespace SparseColours

/-- Edge count at a given signed distance from the mean in units of √n. -/
def profileIndex (q : ℕ) [NeZero q] (n r : ℕ) (x : ℝ) : ℕ :=
  ⌊meanAt q n r + Real.sqrt n * x⌋₊

/-- Order zero is the distribution function. Order one is the scaled point mass. -/
def meshProfile (q : ℕ) [NeZero q] (n r k : ℕ) (x : ℝ) : ℝ :=
  (Real.sqrt n)^k * (fwdDiff 1)^[k] (failureProb (Fin n) q r) (profileIndex q n r x)

/-- Subsequential limits on the square-root scale, including convergence of all
rescaled differences and pointwise estimates for the limiting density. -/
structure ProfileLaw : Prop where
  subsequence (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) {ρ r : ℕ → ℕ}
      (hρ : Tendsto ρ atTop atTop) (hr : ∀ᶠ j in atTop, r j ≤ R * ρ j) :
    ∃ (τ : ℕ → ℕ) (F : ℝ → ℝ), StrictMono τ ∧
      ∀ x : ℝ, Tendsto (fun j => meshProfile q (ρ (τ j)) (r (τ j)) 0 x) atTop (𝓝 (F x))
  limits (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ b B C : ℝ, 0 < b ∧ 0 < B ∧ 0 < C ∧
    ∀ {ρ r : ℕ → ℕ} {F : ℝ → ℝ}, Tendsto ρ atTop atTop → (∀ᶠ j in atTop, r j ≤ R * ρ j) →
    (∀ x : ℝ, Tendsto (fun j => meshProfile q (ρ j) (r j) 0 x) atTop (𝓝 (F x))) →
      Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1) ∧
      AnalyticOnNhd ℝ F Set.univ ∧
      (∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G Set.univ ∧ ∀ x : ℝ, G x = (F x : ℂ)) ∧
      (∀ x : ℝ, b * Real.exp (-B*x^2) ≤ deriv F x ∧
        (0 ≤ x → deriv F x ≤ B * Real.exp (-b*x^2))) ∧
      ∀ k : ℕ,
        TendstoLocallyUniformly (fun j => meshProfile q (ρ j) (r j) k) (iteratedDeriv k F) atTop ∧
        ∀ x : ℝ, |iteratedDeriv k F x| ≤ (C * Real.sqrt k)^k

end SparseColours

end
end

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours

/-- The occurrences with both endpoints in a specified set of vertices. -/
def insideSet {V : Type} [Fintype V] (S : Finset V) (x : Multiset (Pair V)) :=
  x.filter (fun e => e.val.1 ∈ S ∧ e.val.2 ∈ S)

end SparseColours

end
end

/-! Small-density failure probabilities for sublinear budgets. -/

@[expose] public section

open Filter Topology
noncomputable section

namespace SparseColours

/-- Competing probability scales when every colouring incurs at least u errors. -/
def earlyRate (q n u : ℕ) : ℝ :=
  if q = 3 then max (((u:ℝ)/n)^q) (1/((n:ℝ)^2*u)) else ((u:ℝ)/n)^q

/-- Upper bound by induced subgraphs, lower bounds by concentrated edges
and by four-cliques, and the logarithmic rate. -/
structure SparseDeviation : Prop where
  upper (q : ℕ) [NeZero q] (hq : 3 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ u m : ℕ, 1 ≤ u → u ≤ n → 8*m ≤ n →
      failureProb (Fin n) q (u-1) m ≤ (C * earlyRate q n u)^u
  dense (q : ℕ) [NeZero q] (hq : 3 ≤ q) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ (c δ : ℝ) (U : ℕ), 0 < c ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ u m : ℕ, U ≤ u → (u:ℝ) ≤ δ*n → a*n ≤ m → m ≤ n.choose 2 →
        (c * ((u:ℝ)/n)^((q:ℝ)+ε))^u ≤ failureProb (Fin n) q (u-1) m
  cliques {a : ℝ} (ha : 0 < a) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ u m : ℕ, 1 ≤ u → (u:ℝ) ≤ δ*n → a*n ≤ m → m ≤ n.choose 2 →
        (c / ((n:ℝ)^2*u))^u ≤ failureProb (Fin n) 3 (u-1) m
  sharp (q : ℕ) [NeZero q] (hq : 3 ≤ q) {a : ℝ} (ha : 0 < a)
      {u m : ℕ → ℕ} (hu : ∀ᶠ n in atTop, 1 ≤ u n)
      (hsmall : Tendsto (fun n => (u n:ℝ) / n) atTop (𝓝 0))
      (hlarge : q = 3 ∨ Tendsto u atTop atTop)
      (hm : ∀ᶠ n in atTop, a*n ≤ m n ∧ 8*m n ≤ n) :
    Tendsto (fun n =>
      Real.log (failureProb (Fin n) q (u n-1) (m n)) /
        ((u n:ℝ) * Real.log (earlyRate q n (u n)))) atTop (𝓝 1)

end SparseColours

end
end

/-! Failure times with and without repeated pairs. -/

@[expose] public section

open Filter Topology
open scoped Classical
noncomputable section

namespace SparseColours

variable (q : ℕ) [NeZero q] (n r : ℕ)

/-- Survival through m independent draws of loopless pairs. -/
def drawSurvival (m : ℕ) : ℝ :=
  draws (feasible q r) m (0 : Multiset (Pair (Fin n)))

/-- Distribution function of the first failure with replacement. -/
def drawFailure (m : ℕ) : ℝ := 1 - drawSurvival q n r m

/-- Mean of the uncapped failure time via the survival series. -/
def drawMean : ℝ := ∑' m : ℕ, drawSurvival q n r m

/-- Lower quantile with replacement. -/
def drawQuantile (u : ℝ) := sInf {m : ℕ | u ≤ drawFailure q n r m}

/-- Success after k simple draws followed by d independent draws from the full set. -/
def mixedSurvival (k d : ℕ) : ℝ :=
  avg fun ω : Fresh (Fin n) k => draws (feasible q r) d (edgeBag ω)

/-- In one interpolation step, the probability lost on an already used pair is
controlled by the probability of being at the budget. -/
def RepeatStep : Prop :=
  ∀ (Γ n : ℕ), 2 ≤ n → ∀ (q : ℕ) [NeZero q], ∀ r k d : ℕ,
    k < n.choose 2 → k ≤ Γ*n →
    let S := mixedSurvival q n r
    let B := (k:ℝ) * (S k d - S (k+1) d) -
      (n.choose 2:ℝ) * (S k (d+1) - S (k+1) d)
    0 ≤ B ∧ B ≤ Real.exp (8*(Γ:ℝ)^2) * r *
      (drawSurvival q n r (k+d) - drawSurvival q n (r-1) (k+d))

/-- Uniform comparison, including the absolute sum of the distribution function
differences and the displacement of each fixed quantile. -/
structure SamplingLaw : Prop where
  mixed (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      ∀ r k d : ℕ, k+d ≤ Γ*n →
        |mixedSurvival q n r k d - (1 - failureProb (Fin n) q r (k+d))| ≤ C / Real.sqrt n
  global (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ R*n →
      let D := fun m => |failureProb (Fin n) q r m - drawFailure q n r m|
      Summable D ∧ (∑' m, D m) ≤ C ∧ ∀ m, D m ≤ C / Real.sqrt n
  quantiles (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ R*n →
      u ≤ drawFailure q n r (drawQuantile q n r u) ∧
      |(drawQuantile q n r u : ℝ) - crossingQuantile (Fin n) q r u| ≤ C

/-- The mean shift from repeated pairs, including its limit for sublinear budgets. -/
structure SamplingMean : Prop where
  estimate (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ R*n →
      let δ := drawMean q n r - meanAt q n r - (meanAt q n r / n)^2
      HasSum (drawSurvival q n r) (drawMean q n r) ∧
      -(C/n + C * Real.sqrt ((r:ℝ)/n)) ≤ δ ∧ δ ≤ C/n
  limit (q : ℕ) [NeZero q] (hq : 3 ≤ q) {r : ℕ → ℕ}
      (hr : Tendsto (fun n => (r n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n => drawMean q n (r n) - meanAt q n (r n)) atTop (𝓝 (threshold q 0 ^ 2))

/-- The correction to the failure probability for proper colouring. -/
def RepeatCorrection : Prop :=
  ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ Γ : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m+1 ≤ Γ*n →
      let P := failureProb (Fin n) q 0
      0 ≤ P (m+1) - drawFailure q n 0 (m+1) ∧
      |P (m+1) - drawFailure q n 0 (m+1) -
        ((m+1).choose 2:ℝ) / (n.choose 2:ℝ) * (P (m+1) - P m)| ≤ C/n

end SparseColours

end
end

/-! The leading contribution to failure with a fixed positive number of required errors. -/

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Fixed

variable {V : Type} [Fintype V] {m : ℕ}

/-- Vertices incident to at least one edge. -/
def vertices (x : Multiset (Pair V)) : Finset V := univ.filter fun v => 0 < (star x v).card

/-- The largest set inducing minimum degree at least q. -/
def core (q : ℕ) (x : Multiset (Pair V)) : Finset V :=
  univ.filter fun v => ∃ S : Finset V, v ∈ S ∧ ∀ w ∈ S, q ≤ (star (insideSet S x) w).card

/-- Excess of the q-core, equal to zero for the empty core. -/
def coreExcess (q : ℕ) (x : Multiset (Pair V)) : ℕ :=
  (insideSet (core q x) x).card - (core q x).card

variable (q : ℕ) [NeZero q] (u : ℕ)

/-- A witness uses exactly k vertices, has minimum degree q or more on them,
and forces at least u monochromatic edges. -/
def witness (k : ℕ) (x : Multiset (Pair V)) : Prop :=
  (vertices x).card = k ∧ (∀ v ∈ vertices x, q ≤ (star x v).card) ∧ u ≤ opt q x

/-- Number of witnesses of excess a on k labels. Orders and orientations count. -/
def patterns (a k : ℕ) : ℕ :=
  (univ.filter fun ω : Fresh (Fin k) (k+a) => witness q u k (edgeBag ω)).card

/-- Possible excesses. The degree sum bounds the number of vertices by twice
the excess for q at least three. -/
def excesses : Set ℕ := {a | ∃ k ≤ 2*a, 0 < patterns q u a k}

def leastExcess : ℕ := sInf (excesses q u)

/-- A polynomial of the density from finite labelled graph counts. -/
def coefficient (a : ℕ) (d : ℝ) : ℝ :=
  ∑ k ∈ range (2*a+1),
    patterns q u a k * d^(k+a) / ((k.factorial:ℝ) * (k+a).factorial)

/-- Count witnesses in the edge sample by selecting their positions. -/
def copies (a : ℕ) (ω : Fresh V m) : ℝ :=
  ∑ k ∈ range (2*a+1), ∑ I ∈ univ.powersetCard (k+a),
    if witness q u k (I.val.map ω.val) then (1:ℝ) else 0

/-- Expected contribution from all minimum-excess witnesses before excluding overlaps. -/
def firstMoment (a n m : ℕ) : ℝ :=
  ∑ k ∈ range (2*a+1),
    (m.choose (k+a):ℝ) * ((n.choose k:ℝ) * patterns q u a k) /
      (((2:ℕ):ℝ)^(k+a) * (n.choose 2).descFactorial (k+a))

/-- Failure whose core is not a graph of the minimum possible excess. -/
def exceptional (a : ℕ) (x : Multiset (Pair V)) : ℝ :=
  if u ≤ opt q x ∧ coreExcess q x ≠ a then 1 else 0

/-- At a fixed budget the full leading term is given by finite graph counts.
The joint probability estimate controls the conditional structure on failure. -/
structure FixedBudget : Prop where
  minimum (q : ℕ) [NeZero q] (hq : 3 ≤ q) (u : ℕ) (hu : 1 ≤ u) :
    IsLeast (excesses q u) (leastExcess q u)
  positive (q : ℕ) [NeZero q] (hq : 3 ≤ q) (u : ℕ) (hu : 1 ≤ u) {d : ℝ} (hd : 0 < d) :
    0 < coefficient q u (leastExcess q u) d
  asymptotic (q : ℕ) [NeZero q] (hq : 3 ≤ q) (u : ℕ) (hu : 1 ≤ u) :
    let a := leastExcess q u
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 8*m ≤ n →
      |(n:ℝ)^a * failureProb (Fin n) q (u-1) m - coefficient q u a (m/(n:ℝ))| ≤ C/n ∧
      avg (fun ω : Fresh (Fin n) m => exceptional q u a (edgeBag ω)) ≤ C/(n:ℝ)^(a+1)

end SparseColours.Fixed

end
end

/-! The structure of the core conditional on a very early failure. -/

@[expose] public section
open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Fixed

variable {V : Type} [Fintype V]

/-- In a simple graph the indicated vertex sets are complete, and the
total edge count precludes any other edges inside the core. -/
def cliques (q u : ℕ) (S : Finset V) (x : Multiset (Pair V)) : Prop :=
  ∃ F : Finset (Finset V), F.card = u ∧ F.biUnion id = S ∧
    (∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) ∧
    (∀ A ∈ F, A.card = q+1 ∧ (insideSet A x).card = (q+1).choose 2) ∧
    (insideSet S x).card = u * (q+1).choose 2

/-- The core has minimum excess and, in the specified cases, consists of cliques. -/
def typicalCore (q : ℕ) [NeZero q] (u : ℕ) (x : Multiset (Pair V)) : Prop :=
  coreExcess q x = leastExcess q u ∧ ((q = 3 ∨ u = 1) → cliques q u (core q x) x)

/-- The leading exponent in the clique cases and the error probability
conditional on failure, uniformly on compact intervals of positive density. -/
structure CoreLaw : Prop where
  proper (q : ℕ) [NeZero q] (hq : 3 ≤ q) : leastExcess q 1 = paletteExcess q
  three (u : ℕ) (hu : 1 ≤ u) : leastExcess 3 u = 2*u
  classify (q : ℕ) [NeZero q] (hq : 3 ≤ q) (u : ℕ) (hu : 1 ≤ u)
      (h : q = 3 ∨ u = 1) {V : Type} [Fintype V] (x : Multiset (Pair V))
      (hs : (x.map (fun e => ({e.val.1,e.val.2} : Finset V))).Nodup)
      (hf : u ≤ opt q x) (he : coreExcess q x = leastExcess q u) : cliques q u (core q x) x
  conditional (q : ℕ) [NeZero q] (hq : 3 ≤ q) (u : ℕ) (hu : 1 ≤ u) {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, d*n ≤ m → 8*m ≤ n →
      let P := failureProb (Fin n) q (u-1) m
      let bad := avg (fun ω : Fresh (Fin n) m =>
        if u ≤ opt q (edgeBag ω) ∧ ¬ typicalCore q u (edgeBag ω) then (1:ℝ) else 0)
      0 < P ∧ bad / P ≤ C/n

end SparseColours.Fixed

end
end

/-! Closed form of the leading coefficient when the extremisers are unions of cliques. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Fixed

/-- Partitions of the entire vertex set into u blocks of size b. -/
def blocks (V : Type) [Fintype V] (b u : ℕ) : Finset (Finset (Finset V)) :=
  univ.filter fun F => F.card = u ∧ F.biUnion id = univ ∧
    (∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) ∧ ∀ A ∈ F, A.card = b

variable {V : Type} [Fintype V] {t : ℕ}

/-- The union of the edge sets of the complete graphs on the blocks. -/
def blockEdges (F : Finset (Finset V)) := F.biUnion (fun S => S.powersetCard 2)

/-- The unoriented edge set of a simple word. -/
def keys (ω : Fresh V t) :=
  univ.image fun i => ({(ω.val i).val.1,(ω.val i).val.2} : Finset V)

/-- The leading polynomial at a fixed budget for three colours, and
at zero budget for every fixed palette. -/
def CliqueCoefficient : Prop :=
  ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ u : ℕ, 1 ≤ u → (q = 3 ∨ u = 1) → ∀ d : ℝ,
    coefficient q u (leastExcess q u) d =
      ((((2:ℕ):ℝ)*d)^(q+1).choose 2 / (q+1).factorial)^u / u.factorial

end SparseColours.Fixed

end
end

public section

open SparseColours

namespace SparseColoursChallenge

open scoped BigOperators Classical
open Filter Topology

section

variable {V E : Type*} [Fintype V] [Fintype E]
variable (touch : V → E → Bool) (F G : Multiset E → ℝ)

theorem star_deletion {ρ : ℝ} (hr : 0 ≤ ρ) (hF : Monotone F) (hG : ∀ x, 0 ≤ G x)
    (aG : Antitone G) (nF : ∀ x, 0 ≤ F x)
    (hv : ∀ v, avg (hit touch v) = ρ)
    (he : ∀ e, avg (fun v => hit touch v e) = ρ)
    (T : ℕ) (x : Multiset E) :
    ∑ t ∈ Finset.range (T+1), starLoss touch F G t x ≤
      ((1+ρ)^T - 1) * ∑ t ∈ Finset.range (T+1), draws (fun z => F z * G z) (t+1) x := by sorry

end

section

variable {V : Type*} [Fintype V]
variable (q : ℕ) [NeZero q]

theorem graph_deletion (n : 2 ≤ Fintype.card V) (r T : ℕ) (x : Multiset (Pair V)) :
    ∑ t ∈ Finset.range (T+1), starLoss incident (stage q r) (feasible q r) t x ≤
      ((1 + 2 / (Fintype.card V : ℝ))^T - 1) *
        ∑ t ∈ Finset.range (T+1), draws (activity q r) (t+1) x := by sorry

theorem charged_bound (n : 2 ≤ Fintype.card V) (r : ℕ) (x : Multiset (Pair V)) :
    avg (charged q r x) ≤ (activity q r x)^2 := by sorry

theorem test_duration {ι : Type*} (n : 2 ≤ Fintype.card V)
    (r : ℕ) (x : ι → Multiset (Pair V)) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (s : Finset ι) :
    avg (fun e => (∑ i ∈ s, w i * charged q r (x i) e)^2) ≤
      (∑ i ∈ s, w i * activity q r (x i))^2 := by sorry

end

section

variable {V : Type*} [Fintype V]
variable (q : ℕ) [NeZero q]

theorem hit_variance (hn : 2 ≤ Fintype.card V) (r n : ℕ)
    (x : Multiset (Pair V)) :
    variance (fun ω : Fin (n+1) → Pair V => total (feasible q r) x ω) ≤
      (n+1 : ℝ) * avg (fun ω : Fin n → Pair V => total (activity q r) x ω ^ 2) := by sorry

end

section

variable {V : Type*} [Fintype V]
variable (q : ℕ) [NeZero q]

theorem identify_fails (hq : 3 ≤ q) (x : Multiset (Pair V)) (u : V)
    (hu : u ∈ active q x) : ¬quotientOK q (opt q x) x u := by sorry

theorem class_after_incident (x : Multiset (Pair V)) (e : Pair V) (v : V)
    (h : opt q (e ::ₘ x) = opt q x) :
    tied q (e ::ₘ x) e.val.1 v ↔ branch q x e.val.1 e.val.2 v := by sorry

theorem class_common (x : Multiset (Pair V)) (e : Pair V) (u v : V)
    (h : opt q (e ::ₘ x) = opt q x) (ha : branch q x u e.val.1 v)
    (hb : branch q x u e.val.2 v) : tied q (e ::ₘ x) u v := by sorry

end

section

variable {V : Type*} [Fintype V]
variable (R : V → Finset V) (w : ℕ → ℝ)

theorem weighted_wedges (hs : ∀ x y, y ∈ R x ↔ x ∈ R y)
    (hw : ∀ t, 0 ≤ w t) (ha : Antitone w)
    (hb : Monotone (fun t : ℕ => (t : ℝ) * w t)) :
    ∑ x, ((R x).card : ℝ)^2 * w (R x).card ≤
      2 * ∑ y, ∑ z, ((R y ∩ R z).card : ℝ) * w (R y ∩ R z).card := by sorry

end

section

variable {V : Type*} [Fintype V]
variable (q : ℕ) [NeZero q]

theorem retain_cost {x y z : Multiset (Pair V)} {vs : List V}
    (h : peelable q vs x) (hy : y ≤ x) (lo : prune vs y ≤ z) (hi : z ≤ y) :
    opt q z = opt q y := by sorry

end

theorem rank_sets (M m l r : ℕ) (h : m < M) :
    (rankSets M m l r).card = m.choose l * (M - (m+1)).choose r := by sorry

theorem rank_mass (M l r : ℕ) :
    ∑ m ∈ Finset.range M, m.choose l * (M - (m+1)).choose r =
      M.choose (l+r+1) := by sorry

theorem rank_first (M l r : ℕ) :
    ∑ m ∈ Finset.range M, (m+1) * (m.choose l * (M-(m+1)).choose r) =
      (l+1) * (M+1).choose (l+r+2) := by sorry

theorem rank_second (M l r : ℕ) :
    ∑ m ∈ Finset.range M, (m+2) * (m+1) * (m.choose l * (M-(m+1)).choose r) =
      (l+1) * (l+2) * (M+2).choose (l+r+3) := by sorry

theorem rank_cross (M l k r : ℕ) :
    ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range j,
      (i+1) * (j+2) * (i.choose l * (j-(i+1)).choose k * (M-(j+1)).choose r) =
        (l+1) * (l+k+3) * (M+2).choose (l+k+r+4) := by sorry

section

variable {A : Type*} [Fintype A]

theorem clock_moments (N u v : ℕ) (X Y : A → ℕ) (a : ℕ → ℝ)
    (h : ∀ w, 0 < X w ∧ X w ≤ Y w ∧ Y w ≤ N)
    (hu : v ≤ u) (ha : ∀ i < u, 0 < a i)
    (hx : avg (fun w => spacing Nat.cast (X w) (N+1-X w) 1) = spacing a 0 u 1)
    (hy : avg (fun w => spacing Nat.cast (Y w) (N+1-Y w) 1) = spacing a 0 v 1)
    (hxy : avg (fun w => spacing Nat.cast (X w) (Y w-X w) 1 *
          spacing Nat.cast (Y w) (N+1-Y w) 2) =
        spacing a v (u-v) 1 * spacing a 0 v 2) :
    avg (fun w => (X w : ℝ)) = ((N:ℝ)+1) * spacing a 0 u 1 ∧
    avg (fun w => (Y w : ℝ)) = ((N:ℝ)+1) * spacing a 0 v 1 ∧
    avg (fun w => (X w : ℝ) * Y w) -
      avg (fun w => (X w : ℝ)) * avg (fun w => (Y w : ℝ)) =
      avg (fun w => (X w : ℝ)) * avg (fun w => (Y w : ℝ)) *
        (((N:ℝ)+2) / (N+1) *
          (∏ i ∈ Finset.range v, (1 + 1 / (a i * (a i + 2)))) - 1) -
        avg (fun w => (X w : ℝ)) := by sorry

end

theorem chain_moments (h : ℕ) (steps : List (ℕ × ℕ)) (hp : allowed h steps) :
    chainMoment h steps = ((h+1).ascFactorial (degreeSum steps) : ℝ) * chainProduct steps := by sorry

theorem low_moment {V : Type*} [Fintype V] (q : ℕ) [NeZero q] (r : ℕ)
    (x : Multiset (Pair V)) (vs : List V) (h : ℕ → ℝ) (hz : ∀ d, q ≤ d → h d = 0) :
    (vs.map (fun v => h (star x v).card)).prod * feasible q r x =
      (vs.map (fun v => h (star x v).card)).prod * feasible q r (prune vs x) := by sorry

theorem block_moment {V : Type*} [Fintype V] (q : ℕ) [NeZero q] (r : ℕ)
    (x : Multiset (Pair V)) (blocks : List (List V)) (h : List V → ℝ)
    (hz : ∀ vs, h vs ≠ 0 → peelable q vs x) :
    (blocks.map h).prod * feasible q r x =
      (blocks.map h).prod * feasible q r (prune blocks.flatten x) := by sorry

theorem lift_motif {V : Type*} (q : ℕ) (S : Finset V) (edge : V → V → Prop)
    (sym : ∀ {v w}, edge v w → edge w v) (a b : V → Fin q) (ban : Fin q → Option (Fin q))
    (inside : ∀ v ∈ S, ∀ w ∈ S, edge v w → a v ≠ a w)
    (outside : ∀ v ∉ S, ∀ w ∉ S, edge v w → b v ≠ b w)
    (attach : ∀ v ∈ S, ∀ w ∉ S, edge v w → ban (a v) = some (b w))
    (ha : ∀ d, ∃ i, ban i ≠ some d) :
    ∃ c : V → Fin q, (∀ w ∉ S, c w = b w) ∧ ∀ v w, edge v w → c v ≠ c w := by sorry

section

variable {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I]
variable (w : A → ℝ) (z : I → A → ℝ) (b : I → ℝ)

theorem sign_bound (Y P : A → ℝ) (degree : I → ℕ) (D : ℕ) (η : ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (ho : ∀ i j, ∑ x, w x * z i x * z j x = if i = j then 1 else 0)
    (hp : ∀ x, Y x - P x = ∑ i ∈ Finset.univ.filter (fun i => D < degree i), b i * z i x) :
    (D : ℝ) * η^2 *
      (∑ x, w x * ((if Y x * P x ≤ 0 then (1:ℝ) else 0) -
                    (if Y x ^ 2 ≤ η^2 then 1 else 0))) ≤
      ∑ i, (degree i : ℝ) * (b i)^2 := by sorry

end

section

variable {V E : Type*}

theorem arc_density (X B : Finset V) (S : Finset E) (outgoing : V → Finset E) (R : ℕ)
    (hB : B ⊆ X)
    (hs : ∀ x ∈ X, outgoing x ⊆ S)
    (hp : ∀ x ∈ X, (outgoing x).Nonempty)
    (hb : ∀ x ∈ B, R + 1 ≤ (outgoing x).card)
    (he : ∀ e ∈ S, (X.filter (fun x => e ∈ outgoing x)).card ≤ 2)
    (hc : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ e ∈ outgoing x, e ∈ outgoing y →
      ∃ f ∈ outgoing y, f ≠ e) :
    2 * X.card + (R - 1) * B.card ≤ 2 * S.card := by sorry

end

section

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
variable {F : ℝ → ℝ} {C : ℝ} {z : ∀ n, Ω n → ℝ} {x y p : ℕ → ℝ}

theorem extreme_tests (hF : WindowKernel F) (hC : 0 ≤ C)
    (hz : ∀ n, avg (fun a => (z n a)^2) ≤ C)
    (h : Tendsto (fun n => p n - mix F (z n) (x n)) atTop (𝓝 0)) :
    (Tendsto p atTop (𝓝 0) ↔ Tendsto x atTop atBot) ∧
      (Tendsto p atTop (𝓝 1) ↔ Tendsto x atTop atTop) := by sorry

theorem interior_test {u : ℝ} (hF : WindowKernel F) (hC : 0 ≤ C)
    (hz : ∀ n, avg (fun a => (z n a)^2) ≤ C) (hu : 0 < u) (hu' : u < 1)
    (h : Tendsto (fun n => p n - mix F (z n) (x n)) atTop (𝓝 0))
    (hy : Tendsto (fun n => mix F (z n) (y n)) atTop (𝓝 u)) :
    Tendsto p atTop (𝓝 u) ↔ Tendsto (fun n => x n - y n) atTop (𝓝 0) := by sorry

theorem quantile_gap {u v : ℝ} (hF : WindowKernel F) (hC : 0 ≤ C)
    (hz : ∀ n, avg (fun a => (z n a)^2) ≤ C) (hu : 0 < u) (huv : u < v) (hv : v < 1)
    (hx : Tendsto (fun n => mix F (z n) (x n)) atTop (𝓝 u))
    (hy : Tendsto (fun n => mix F (z n) (y n)) atTop (𝓝 v)) :
    ∃ a b : ℝ, 0 < a ∧ ∀ᶠ n in atTop, a ≤ y n - x n ∧ y n - x n ≤ b := by sorry

end

theorem exponential_occupation (Γ : ℕ) :
    ∃ t : ℝ, 0 < t ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r L : ℕ, L ≤ Γ * Fintype.card V →
      avg (fun ω : Fin L → Pair V => Real.exp (t * total (activity q r) 0 ω)) ≤ 2 := by sorry

theorem capped_variance (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r L : ℕ, L ≤ Γ * Fintype.card V →
      variance (fun ω : Fin L → Pair V => total (feasible q r) 0 ω) ≤ C * L := by sorry

theorem simple_occupation (Γ : ℕ) :
    ∃ t B : ℝ, 0 < t ∧ 0 < B ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r L : ℕ, L ≤ Γ * Fintype.card V →
      L ≤ (Fintype.card V).choose 2 →
      avg (fun ω : Fresh V L => Real.exp (t * total (activity q r) 0 ω.val)) ≤ B := by sorry

theorem simple_variance (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ r : ℕ, r ≤ R * Fintype.card V →
      variance (fun ω : Fresh V ((Fintype.card V).choose 2) =>
        total (feasible q r) 0 ω.val) ≤ C * (Fintype.card V : ℝ) := by sorry

theorem simple_atom (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V], 4 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r m : ℕ, m ≤ Γ * Fintype.card V →
      m < (Fintype.card V).choose 2 →
      failureProb V q r (m+1) - failureProb V q r m ≤ C / Real.sqrt (Fintype.card V) := by sorry

theorem sharp_window (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ (c C : ℝ) (N : ℕ), 0 < c ∧ 0 < C ∧ ∀ {V : Type} [Fintype V],
      N ≤ Fintype.card V → ∀ r : ℕ, r ≤ R * Fintype.card V →
      c * Real.sqrt (Fintype.card V) ≤
          (crossingQuantile V q r b : ℝ) - crossingQuantile V q r a ∧
      (crossingQuantile V q r b : ℝ) - crossingQuantile V q r a ≤
          C * Real.sqrt (Fintype.card V) := by sorry

theorem linear_lower (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ {V : Type} [Fintype V],
      N ≤ Fintype.card V → ∀ r : ℕ, r ≤ R * Fintype.card V →
      c * (Fintype.card V : ℝ) ≤
        variance (fun ω : Fresh V ((Fintype.card V).choose 2) =>
          total (feasible q r) 0 ω.val) := by sorry

theorem uniform_occupation (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ t B : ℝ, 0 < t ∧ 0 < B ∧ ∀ {V : Type} [Fintype V], 2*q ≤ Fintype.card V →
      ∀ r : ℕ, r ≤ R * Fintype.card V →
      (∀ L : ℕ, avg (fun ω : Fin L → Pair V =>
        Real.exp (t * total (activity q r) 0 ω)) ≤ B) ∧
      (∀ L : ℕ, L ≤ (Fintype.card V).choose 2 → avg (fun ω : Fresh V L =>
        Real.exp (t * total (activity q r) 0 ω.val)) ≤ B) := by sorry

theorem restart_mean (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V], 2*q ≤ Fintype.card V →
      ∀ r : ℕ, r ≤ R * Fintype.card V →
      Tendsto (fun m => draws (feasible q r) m (0 : Multiset (Pair V))) atTop (𝓝 0) ∧
      ∃ s : ℝ, s ≤ C ∧ IsLUB (Set.range (fun p : ℕ × ℕ =>
        restartPart V q r p.1 p.2)) s ∧
      Tendsto (fun m => restartPart V q r m m) atTop (𝓝 s) := by sorry

theorem increasing_occupation (Γ : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r L : ℕ, L ≤ Γ * Fintype.card V →
      ∀ W : Multiset (Pair V) → ℝ, Monotone W → 0 ≤ W 0 →
      (∑ m ∈ Finset.range (L+1), draws (fun x => activity q r x * W x) m 0) ≤
        K * (W 0 + ∑ m ∈ Finset.range L, draws (fun x =>
          avg fun e => if opt q (e ::ₘ x) ≤ r then W (e ::ₘ x) - W x else 0) m 0) := by sorry

theorem late_independent (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r L : ℕ, L ≤ Γ * Fintype.card V →
      let H : (Fin L → Pair V) → ℝ := total (feasible q r) 0
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        avg (fun ω => Real.exp (t * (H ω - avg H))) ≤ Real.exp (C * L * t^2) := by sorry

theorem late_simple (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R Γ : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ r : ℕ, r ≤ R * Fintype.card V →
      let H : Fresh V ((Fintype.card V).choose 2) → ℝ :=
        fun ω => total (feasible q r) 0 ω.val
      ∀ z : ℝ, 0 ≤ z → z ≤ Γ * (Fintype.card V : ℝ) →
        avg (fun ω => if avg H + z ≤ H ω then 1 else 0) ≤
          C * Real.exp (-c * z^2 / Fintype.card V) := by sorry

theorem stage_second (q : ℕ) [NeZero q] {V : Type} [Fintype V]
    (hn : 2 ≤ Fintype.card V) (j L : ℕ) :
    (j+1:ℝ) * avg (fun ω : Fin (L+1) → Pair V =>
      (total (feasible q (j+1)) 0 ω - total (feasible q j) 0 ω)^2) ≤
    (L+1:ℝ) * avg (fun ω : Fin L → Pair V => total (activity q j) 0 ω ^ 2) := by sorry

theorem budget_stability (Γ : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r s L : ℕ, r ≤ s → L ≤ Γ * Fintype.card V →
      avg (fun ω : Fin L → Pair V =>
        total (feasible q s) 0 ω - total (feasible q r) 0 ω) ≤
        K * Real.sqrt L * (Real.sqrt s - Real.sqrt r) := by sorry

theorem threshold_location (q : ℕ) [NeZero q] (hq : 3 ≤ q) {s : ℝ} (hs : 0 ≤ s) :
    1/2 < threshold q s ∧
    (∀ r : ℕ → ℕ, Tendsto (fun n => (r n:ℝ) / n) atTop (𝓝 s) →
      Tendsto (fun n => meanAt q n (r n) / n) atTop (𝓝 (threshold q s))) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      meanAt q n ⌊s*n⌋₊ ≤ threshold q s * n + C * Real.sqrt n + 1 := by sorry

theorem budget_curve (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ R →
      y-x ≤ threshold q y - threshold q x ∧
      threshold q y - threshold q x ≤ C * (Real.sqrt y - Real.sqrt x) := by sorry

theorem failure_sides (q : ℕ) [NeZero q] (hq : 3 ≤ q) {s c : ℝ} (hs : 0 ≤ s)
    {m r : ℕ → ℕ} (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 c))
    (hr : Tendsto (fun n => (r n:ℝ) / n) atTop (𝓝 s)) :
    (c < threshold q s →
      Tendsto (fun n => failureProb (Fin n) q (r n) (m n)) atTop (𝓝 0)) ∧
    (threshold q s < c →
      Tendsto (fun n => failureProb (Fin n) q (r n) (m n)) atTop (𝓝 1)) := by sorry

theorem critical_probabilities (q : ℕ) [NeZero q] (hq : 3 ≤ q) {s u : ℝ}
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hu' : u ≤ 1)
    {r : ℕ → ℕ} (hr : Tendsto (fun n => (r n:ℝ) / n) atTop (𝓝 s)) :
    ∃ m : ℕ → ℕ, (∀ n, m n ≤ n.choose 2) ∧
      Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 (threshold q s)) ∧
      Tendsto (fun n => failureProb (Fin n) q (r n) (m n)) atTop (𝓝 u) := by sorry

theorem quadratic_onset (q : ℕ) [NeZero q] (hq : 3 ≤ q) :
    ∃ b C c : ℝ, 0 < b ∧ 0 < C ∧ 0 < c ∧
      ∀ n m r : ℕ, ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      (threshold q 0 + δ) * n ≤ m → (r:ℝ) ≤ b*δ^2*n →
      1 - failureProb (Fin n) q r m ≤ C * Real.exp (-c*δ^2*n) := by sorry

theorem palette_separation :
    (∀ (q : ℕ) [NeZero q], 3 ≤ q → threshold q 0 < threshold (q+1) 0) ∧
    Tendsto (fun q : ℕ => threshold (q+1) 0) atTop atTop := by sorry

theorem palette_bound :
    Real.sqrt 5 / 4 ≤ threshold 3 0 ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      Real.sqrt (threshold q 0 * (threshold q 0 + 1)) ≤ threshold (q+1) 0 := by sorry

theorem local_mass (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ R*n →
      ∀ m : ℕ, |(m:ℝ) - meanAt q n r| ≤ δ*n →
      let p := failureProb (Fin n) q r (m+1) - failureProb (Fin n) q r m
      c * Real.exp (-C * ((m:ℝ) - meanAt q n r)^2 / n) / Real.sqrt n ≤ p ∧
        p ≤ C / Real.sqrt n := by sorry

theorem two_tails (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ R*n →
      ∀ m : ℕ, |(m:ℝ) - meanAt q n r| ≤ δ*n →
      let p := failureProb (Fin n) q r m
      let u := ((m:ℝ) - meanAt q n r)^2 / n
      c * Real.exp (-C * u) ≤ min p (1-p) ∧
        (meanAt q n r ≤ m → 1-p ≤ C * Real.exp (-c * u)) := by sorry

theorem critical_extremes (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ)
    {m r : ℕ → ℕ} (hr : ∀ᶠ n in atTop, r n ≤ R*n) :
    (Tendsto (fun n => failureProb (Fin n) q (r n) (m n)) atTop (𝓝 0) ↔
      Tendsto (fun n => ((m n:ℝ) - meanAt q n (r n)) / Real.sqrt n) atTop atBot) ∧
    (Tendsto (fun n => failureProb (Fin n) q (r n) (m n)) atTop (𝓝 1) ↔
      Tendsto (fun n => ((m n:ℝ) - meanAt q n (r n)) / Real.sqrt n) atTop atTop) := by sorry

theorem critical_interior (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ)
    {m r : ℕ → ℕ} (hr : ∀ᶠ n in atTop, r n ≤ R*n) {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    Tendsto (fun n => failureProb (Fin n) q (r n) (m n)) atTop (𝓝 u) ↔
      Tendsto (fun n => ((m n:ℝ) - crossingQuantile (Fin n) q (r n) u) /
        Real.sqrt n) atTop (𝓝 0) := by sorry

theorem floor_probability (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0 ≤ s → s ≤ R →
      c ≤ failureProb (Fin n) q ⌊s*n⌋₊ ⌊threshold q s*n⌋₊ := by sorry

theorem odd_obstruction {m : ℕ → ℕ} {c : ℝ} (hc : 1/2 < c)
    (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => failureProb (Fin n) 2 0 (m n)) atTop (𝓝 1) := by sorry

theorem typical (q : ℕ) [NeZero q] (hq : 3 ≤ q) {m : ℕ → ℕ} {c : ℝ}
    (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 c))
    (hl : lowerBoundary q < c) (hu : c < threshold q 0) :
    Tendsto (fun n => chromaticProb n (m n) q) atTop (𝓝 1) := by sorry

theorem critical_choices (q : ℕ) [NeZero q] (hq : 3 ≤ q) {m : ℕ → ℕ}
    (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 (threshold q 0))) :
    Tendsto (fun n => chromaticProb n (m n) q + chromaticProb n (m n) (q+1)) atTop (𝓝 1) ∧
    (Tendsto (fun n => chromaticProb n (m n) q) atTop (𝓝 1) ↔
      Tendsto (fun n => ((m n:ℝ) - meanAt q n 0) / Real.sqrt n) atTop atBot) ∧
    (Tendsto (fun n => chromaticProb n (m n) (q+1)) atTop (𝓝 1) ↔
      Tendsto (fun n => ((m n:ℝ) - meanAt q n 0) / Real.sqrt n) atTop atTop) ∧
    ∀ u : ℝ, 0 < u → u < 1 →
      (Tendsto (fun n => chromaticProb n (m n) (q+1)) atTop (𝓝 u) ↔
        Tendsto (fun n => ((m n:ℝ) - crossingQuantile (Fin n) q 0 u) /
          Real.sqrt n) atTop (𝓝 0)) := by sorry

theorem critical_mixture (q : ℕ) [NeZero q] (hq : 3 ≤ q) {u : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∃ m : ℕ → ℕ, (∀ n, m n ≤ n.choose 2) ∧
      Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 (threshold q 0)) ∧
      Tendsto (fun n => chromaticProb n (m n) q) atTop (𝓝 (1-u)) ∧
      Tendsto (fun n => chromaticProb n (m n) (q+1)) atTop (𝓝 u) := by sorry

theorem floor_chromatic (q : ℕ) [NeZero q] (hq : 3 ≤ q) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ chromaticProb n ⌊threshold q 0 * n⌋₊ (q+1) := by sorry

theorem sensitivity (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m < Γ*n →
      ∀ F : Multiset (Pair (Fin n)) → ℝ, ignoresLeaves F →
      let X := fun ω : Fresh (Fin n) m => F (edgeBag ω)
      let Y := fun ω : Fresh (Fin n) (m+1) => F (edgeBag ω)
      n * (avg X - avg Y)^2 ≤ C * (variance X + variance Y) := by sorry

theorem hellinger (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m < Γ*n →
      ∀ {A : Type} [Fintype A] (F : Multiset (Pair (Fin n)) → A), ignoresLeaves F →
      n * ∑ a : A, (Real.sqrt (statLaw m F a) - Real.sqrt (statLaw (m+1) F a))^2 ≤ C := by sorry

theorem relative_mass (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m < Γ*n →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r : ℕ,
      let p := failureProb (Fin n) q r m
      let p' := failureProb (Fin n) q r (m+1)
      n * (p' - p)^2 ≤ C * min p' (1-p) := by sorry

theorem late_mass (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ R*n →
      ∀ m : ℕ, meanAt q n r ≤ m → (m:ℝ) - meanAt q n r ≤ δ*n →
      let p := failureProb (Fin n) q r (m+1) - failureProb (Fin n) q r m
      let z := ((m:ℝ) - meanAt q n r)^2/n
      c * Real.exp (-C*z) ≤ Real.sqrt n * p ∧ Real.sqrt n * p ≤ C * Real.exp (-c*z) := by sorry

theorem uniform_location (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s → s ≤ R → ∀ n : ℕ,
      meanAt q n ⌊s*n⌋₊ ≤ threshold q s * n + C * Real.sqrt n + 1 := by sorry

theorem stopped_weight (Γ : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r L : ℕ, L ≤ Γ * Fintype.card V →
      ∀ W : Multiset (Pair V) → ℝ, Monotone W → 0 ≤ W 0 →
      avg (fun ω : Fin L → Pair V => total (fun x => activity q r x * W x) 0 ω) ≤
        K * avg (fun ω : Fin L → Pair V => W (lastSuccess q r 0 ω)) := by sorry

theorem main_answer : MainAnswer := by sorry

theorem location_law : LocationLaw := by sorry

theorem local_law : LocalLaw := by sorry

theorem critical_tests : CriticalTests := by sorry

theorem chromatic_law : ChromaticLaw := by sorry

theorem crossing_window : CrossingWindow := by sorry

theorem defect_curve : DefectCurve := by sorry

theorem occupation_estimates : OccupationEstimates := by sorry

theorem leaf_comparison : LeafComparison := by sorry

theorem binomial_shift : BinomialShift := by sorry

theorem sharp_differences : SharpDifferences := by sorry

theorem budget_slope : BudgetSlope := by sorry

theorem chord_limit : ChordLimit := by sorry

theorem joint_shift : SharpJointShift := by sorry

theorem shift_obstruction : ShiftObstruction := by sorry

theorem early_law : EarlyLaw := by sorry

theorem profile_law : ProfileLaw := by sorry

theorem surplus_witness {V : Type} [Fintype V] (q : ℕ) [NeZero q] (hq : 3 ≤ q)
    (x : Multiset (Pair V)) (hs : (x.map (fun e => ({e.val.1,e.val.2} : Finset V))).Nodup) :
    ∃ F : Finset (Finset V), (∀ S ∈ F, S.Nonempty) ∧
      (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
      opt q x = ∑ S ∈ F, opt q (insideSet S x) ∧
      ∀ S ∈ F, 1 ≤ opt q (insideSet S x) ∧
        S.card + q * opt q (insideSet S x) ≤ (insideSet S x).card + (if q = 3 then 1 else 0) := by sorry

theorem sparse_deviation : SparseDeviation := by sorry

theorem repeat_count (q : ℕ) [NeZero q] (n r k d : ℕ) (hk : k < n.choose 2) :
    (avg fun ω : Fresh (Fin n) k =>
      draws (fun x => ∑ i : Fin k, charged q r x (ω.val i)) d (edgeBag ω)) =
      (k:ℝ) * (mixedSurvival q n r k d - mixedSurvival q n r (k+1) d) -
      (n.choose 2:ℝ) * (mixedSurvival q n r k (d+1) - mixedSurvival q n r (k+1) d) := by sorry

theorem repeat_step : RepeatStep := by sorry

theorem sampling_law : SamplingLaw := by sorry

theorem sampling_mean : SamplingMean := by sorry

theorem repeat_correction : RepeatCorrection := by sorry

theorem repeat_correction_lower (q : ℕ) [NeZero q] (hq : 3 ≤ q) (B : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      |(m:ℝ) - meanAt q n 0| ≤ B * Real.sqrt n →
      b / Real.sqrt n ≤ failureProb (Fin n) q 0 (m+1) - drawFailure q n 0 (m+1) := by sorry

theorem fixed_budget : Fixed.FixedBudget := by sorry

theorem fixed_core : Fixed.CoreLaw := by sorry

theorem clique_coefficient : Fixed.CliqueCoefficient := by sorry

end SparseColoursChallenge
