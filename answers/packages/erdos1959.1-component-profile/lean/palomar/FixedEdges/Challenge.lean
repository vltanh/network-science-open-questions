module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A uniform fixed-edge graph and a component profile.
The labels of the components are auxiliary. Repeated size and edge pairs may
be permuted without changing the profile. -/

@[expose] public noncomputable section

open SimpleGraph Finset
open scoped Classical

namespace FixedEdges

variable {I : Type} {n : ℕ}

/-- The graphs on the labels 0 through n−1 with exactly m edges. -/
def graphs (n m : ℕ) : Finset (SimpleGraph (Fin n)) :=
  univ.filter (fun G => G.edgeSet.ncard = m)

/-- Probability of an event under the uniform law at fixed edge count. -/
def prob (n m : ℕ) (P : SimpleGraph (Fin n) → Prop) : ℝ :=
  ((graphs n m).filter P).card / ((graphs n m).card : ℝ)

/-- The entry of a component is its vertex count and edge count. -/
def entry (G : SimpleGraph (Fin n)) (c : G.ConnectedComponent) : ℕ × ℕ :=
  (c.supp.ncard, c.toSimpleGraph.edgeSet.ncard)

/-- The entries indexed by I list every component exactly once. -/
def profile (k e : I → ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : I ≃ G.ConnectedComponent, ∀ i, entry G (f i) = (k i, e i)

/-- The multiplicity of an entry in the prescribed list. -/
def multiplicity (k e : I → ℕ) (p : ℕ × ℕ) : ℕ :=
  Nat.card {i // (k i, e i) = p}

/-- Product of the factorials of the multiplicities of equal entries. -/
def repeats [Fintype I] (k e : I → ℕ) : ℕ :=
  ∏ p ∈ univ.image (fun i => (k i, e i)), Nat.factorial (multiplicity k e p)

/-- Number of connected labelled simple graphs with given vertex and edge counts. -/
def connectedCount (k e : ℕ) : ℕ :=
  Nat.card {G : SimpleGraph (Fin k) // G.Connected ∧ G.edgeSet.ncard = e}

/-- The largest component has order at most b. -/
def bounded (b : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ c : G.ConnectedComponent, c.supp.ncard ≤ b

/-- A weight on graphs obtained by summing over an event. -/
def mass (n m : ℕ) (w : SimpleGraph (Fin n) → ℝ) (P : SimpleGraph (Fin n) → Prop) : ℝ :=
  ∑ G ∈ (graphs n m).filter P, w G

/-- Probability under a reweighting of the uniform law. -/
def tilted (n m : ℕ) (w : SimpleGraph (Fin n) → ℝ) (P : SimpleGraph (Fin n) → Prop) : ℝ :=
  mass n m w P / mass n m w (fun _ => True)

end FixedEdges

/-! Rate and curvature for a component with prescribed size and excess. -/

open Real
namespace FixedEdges

/-- The connected-graph rate at average degree a and auxiliary root q. -/
def rate (a q : ℝ) : ℝ :=
  a/2 * log ((1-q)/(1+q)) - q * log q / (1-q) - log (1-q)

/-- The exponent for a distinguished component, where x is the fraction
of labels and y is the number of its edges divided by n. -/
def exponent (d x y q : ℝ) : ℝ :=
  let z := d/2
  (-x)*log x - (1-x)*log (1-x) + z*log z - y*log y - (z-y)*log (z-y) +
    2*y*log x + 2*(z-y)*log (1-x) - x*rate (2*y/x) q

/-- Entries of the negative Hessian in size and excess coordinates. -/
def j₁₁ (d q : ℝ) : ℝ :=
  let a := d*(1+q)
  let t := d*q
  let f := q/((1+q)*(1+q-2*t))
  (a-3+2/a+(a-2)^2*f)/(1-q) + (t-3+2/t)/q

def j₁₂ (d q : ℝ) : ℝ :=
  let a := d*(1+q)
  let t := d*q
  let f := q/((1+q)*(1+q-2*t))
  (-2+2/a+(4-2*a)*f)/(1-q) + (-2+2/t)/q

def j₂₂ (d q : ℝ) : ℝ :=
  let a := d*(1+q)
  let t := d*q
  let f := q/((1+q)*(1+q-2*t))
  (2/a+4*f)/(1-q) + 2/(t*q)

/-- The proposed covariance entries per vertex. -/
def v₁₁ (d q : ℝ) : ℝ :=
  q*(1-q)*(1-2*(d*q)*(1-q))/(1-d*q)^2

def v₁₂ (d q : ℝ) : ℝ :=
  q*(1-q)*(d*q*(2-q)-1)/(1-d*q)

def v₂₂ (d q : ℝ) : ℝ :=
  q*(1-q)*(2-d*q*(3-q))/2

/-- Normalization factor squared after removal of the lattice and Gaussian constants. -/
def normalizer (d q : ℝ) : ℝ :=
  2*(1-d*q)^2/(d*(1-q)^2*q^3*(1+q-2*(d*q)))

end FixedEdges

/-! Size and excess cutoffs for a full component profile. -/

open SimpleGraph Finset
open scoped Classical
namespace FixedEdges

variable {n : ℕ}

/-- Positive excess of a component. Trees and unicyclic components contribute zero. -/
def excess (G : SimpleGraph (Fin n)) (c : G.ConnectedComponent) : ℕ :=
  (entry G c).2 - (entry G c).1

/-- The retained profiles have no small complex component. Above the budget H,
all positive excess must belong to one component. -/
def retained (K H : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  letI := Fintype.ofFinite G.ConnectedComponent
  (∀ c, 0 < excess G c → K ≤ (entry G c).1) ∧
    ((∑ c, excess G c) ≤ H ∨
      ∃ c, H < excess G c ∧ ∀ j, j ≠ c → excess G j = 0)

/-- Multiply the connected-count ratios over all components of a retained graph. -/
def weight (K H : ℕ) (r : ℕ × ℕ → ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  letI := Fintype.ofFinite G.ConnectedComponent
  if retained K H G then ∏ c, r (entry G c) else 0

/-- Error per unit of positive excess through H and absolute ratio error
above H. Ratios at infeasible pairs may be set to one. -/
def controlled (K H : ℕ) (r : ℕ × ℕ → ℝ) (α δ : ℝ) : Prop :=
  (∀ p, 0 ≤ r p) ∧
  (∀ p, p.2 ≤ p.1 → r p = 1) ∧
  (∀ p, K ≤ p.1 → p.2 - p.1 ≤ H → |1 - r p| ≤ α * ↑(p.2 - p.1)) ∧
  (∀ p, K ≤ p.1 → H < p.2 - p.1 → |1 - r p| ≤ δ)

end FixedEdges

namespace FixedEdgesChallenge

open SimpleGraph FixedEdges Filter Topology Real Finset
open scoped Classical

section

variable {I : Type} {k e : I → ℕ} {n : ℕ} {G : SimpleGraph (Fin n)}

theorem count_of_profile (h : profile k e G) :
    Nat.card G.ConnectedComponent = Nat.card I := by sorry

theorem largest_of_profile (h : profile k e G) (b : ℕ) :
    bounded b G ↔ ∀ i, k i ≤ b := by sorry

variable [Fintype I]

theorem totals (h : profile k e G) :
    (∑ i, k i) = n ∧ (∑ i, e i) = G.edgeSet.ncard := by sorry

theorem surplus (h : profile k e G) :
    G.edgeSet.ncard + Nat.card G.ConnectedComponent =
      n + ∑ i, (e i + 1 - k i) := by sorry

end

section

variable {I : Type} [Fintype I] {n m : ℕ}

theorem profile_count (k e : I → ℕ) (hk : ∀ i, 0 < k i)
    (hn : ∑ i, k i = n) (hm : ∑ i, e i = m) :
    ((graphs n m).filter (profile k e)).card *
        (repeats k e * ∏ i, Nat.factorial (k i)) =
      Nat.factorial n * ∏ i, connectedCount (k i) (e i) := by sorry

end

section

variable {n m : ℕ}

theorem graph_count (n m : ℕ) :
    (graphs n m).card = (n.choose 2).choose m := by sorry

theorem profile_law {I : Type} [Fintype I] (k e : I → ℕ) (hk : ∀ i, 0 < k i)
    (hn : ∑ i, k i = n) (hm : ∑ i, e i = m) :
    prob n m (profile k e) =
      ((Nat.factorial n * ∏ i, connectedCount (k i) (e i) : ℕ) : ℝ) /
      (((n.choose 2).choose m * (repeats k e * ∏ i, Nat.factorial (k i)) : ℕ) : ℝ) := by sorry

end

section

variable {n m : ℕ}

theorem contains_bound (hn : 2 ≤ n) (hm : m ≤ n.choose 2) (s : Finset (Sym2 (Fin n))) :
    prob n m (fun G => s ⊆ G.edgeFinset) ≤ ((m : ℝ) / n.choose 2) ^ s.card := by sorry

end

section

variable {n m : ℕ}

theorem cycle_bound (hn : 2 ≤ n) (hm : m ≤ n.choose 2) {b : ℝ}
    (hb : b = n * ((m : ℝ) / n.choose 2)) (hlt : b < 1) :
    prob n m (fun G => ¬G.IsAcyclic) ≤ b^3 / (1-b) := by sorry

theorem count_error (hn : 2 ≤ n) (hm : m ≤ n.choose 2) {b : ℝ}
    (hb : b = n * ((m : ℝ) / n.choose 2)) (hlt : b < 1) :
    prob n m (fun G => Nat.card G.ConnectedComponent ≠ n-m) ≤ b^3 / (1-b) := by sorry

theorem sparse_count (m : ℕ → ℕ) (hm : ∀ n, m n ≤ n.choose 2)
    (h : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n => prob n (m n) (fun G => Nat.card G.ConnectedComponent ≠ n-m n))
      atTop (𝓝 0) := by sorry

end

section

variable {n m : ℕ}

theorem matching_bound (hn : 2 ≤ n) (hm : m ≤ n.choose 2) :
    prob n m (fun G => ¬bounded 2 G) ≤
      4 * ((m : ℝ)^2 / n) / (1 - 1 / (n : ℝ))^2 := by sorry

theorem sparse_order (m : ℕ → ℕ) (hm : ∀ n, m n ≤ n.choose 2)
    (h : Tendsto (fun n => (m n : ℝ)^2 / n) atTop (𝓝 0)) :
    Tendsto (fun n => prob n (m n) (fun G => ¬ bounded 2 G)) atTop (𝓝 0) := by sorry

end

section

variable {n m : ℕ} {w : SimpleGraph (Fin n) → ℝ}

theorem comparison (hw : ∀ G ∈ graphs n m, 0 ≤ w G) (P : SimpleGraph (Fin n) → Prop) :
    |tilted n m w P - prob n m P| ≤
      (∑ G ∈ graphs n m, |1 - w G|) / (graphs n m).card := by sorry

theorem omitted (good : SimpleGraph (Fin n) → Prop) (δ : ℝ) (hd : 0 ≤ δ)
    (hw : ∀ G ∈ graphs n m, 0 ≤ w G)
    (hr : ∀ G ∈ graphs n m, good G → |1 - w G| ≤ δ)
    (ho : ∀ G ∈ graphs n m, ¬good G → w G = 0)
    (P : SimpleGraph (Fin n) → Prop) :
    |tilted n m w P - prob n m P| ≤ δ + prob n m (fun G => ¬ good G) := by sorry

theorem uniform_law (m : ℕ → ℕ)
    (w : ∀ n, SimpleGraph (Fin n) → ℝ)
    (good : ∀ n, SimpleGraph (Fin n) → Prop) (δ : ℕ → ℝ) (hd : ∀ n, 0 ≤ δ n)
    (hw : ∀ n G, G ∈ graphs n (m n) → 0 ≤ w n G)
    (hr : ∀ n G, G ∈ graphs n (m n) → good n G → |1 - w n G| ≤ δ n)
    (ho : ∀ n G, G ∈ graphs n (m n) → ¬good n G → w n G = 0)
    (he : Tendsto δ atTop (𝓝 0))
    (ht : Tendsto (fun n => prob n (m n) (fun G => ¬ good n G)) atTop (𝓝 0))
    (P : ∀ n, SimpleGraph (Fin n) → Prop) :
    Tendsto (fun n => |tilted n (m n) (w n) (P n) - prob n (m n) (P n)|) atTop (𝓝 0) := by sorry

end

section

variable {q d : ℝ}

theorem saddle_signs (hq : 0 < q) (hq' : q < 1) (hr : log q = -d*(1-q)) :
    0 < 1+q-2*d*q ∧ d*q < 1 ∧ 2 < d*(1+q) := by sorry

theorem saddle_root (hd : 1 < d) :
    ∃! q : ℝ, 0 < q ∧ q < 1 ∧ log q = -d*(1-q) := by sorry

end

section

variable {q d : ℝ}

theorem center (hd : 1 < d) (hq : 0 < q) (hq' : q < 1) (hr : log q = -d*(1-q)) :
    exponent d (1-q) (d/2*(1-q^2)) q = 0 := by sorry

theorem stationary (hq : 0 < q) (hq' : q < 1) (hr : log q = -d*(1-q)) :
    let a := d*(1+q)
    let f := (1/2 : ℝ)*log ((1-q)/(1+q))
    log (q/(1-q)) + a - d*q - rate a q + a*f = 0 ∧
    log (q^2/((1-q)*(1+q))) + 2*log ((1-q)/q) - 2*f = 0 := by sorry

theorem inverse_entries (hd : 1 < d) (hq : 0 < q) (hq' : q < 1) (hr : log q = -d*(1-q)) :
    j₁₁ d q = normalizer d q * v₂₂ d q ∧
    j₁₂ d q = -normalizer d q * v₁₂ d q ∧
    j₂₂ d q = normalizer d q * v₁₁ d q := by sorry

theorem determinant (hd : 1 < d) (hq : 0 < q) (hq' : q < 1) (hr : log q = -d*(1-q)) :
    0 < normalizer d q ∧
    j₁₁ d q * j₂₂ d q - (j₁₂ d q)^2 = normalizer d q := by sorry

theorem definite (hd : 1 < d) (hq : 0 < q) (hq' : q < 1) (hr : log q = -d*(1-q))
    (x y : ℝ) (hne : x ≠ 0 ∨ y ≠ 0) :
    0 < j₁₁ d q * x^2 + 2*j₁₂ d q*x*y + j₂₂ d q * y^2 := by sorry

theorem prefactor (hd : 1 < d) (hq : 0 < q) (hq' : q < 1) (hr : log q = -d*(1-q)) :
    let a := d*(1+q)
    let t := d*q
    let y := d/2*(1-q^2)
    let h := fun z : ℝ => z/2 + z^2/4
    (2*a*q+a^2*q)/(2*(1+q)) + h d - h a - h t = 0 ∧
    (d/2)/((1-q)*q*y*(d/2-y)) * (1+q-a*q)^2/((1+q)^2-2*a*q) = normalizer d q := by sorry

end

section

variable {n K H : ℕ} {α δ : ℝ} {r : ℕ × ℕ → ℝ} {G : SimpleGraph (Fin n)}

theorem weight_of_profile {I : Type} [Fintype I] {k e : I → ℕ}
    (hp : profile k e G) (h : retained K H G) (r : ℕ × ℕ → ℝ) :
    weight K H r G = ∏ i, r (k i,e i) := by sorry

theorem retained_error (h : retained K H G) (ha : 0 ≤ α) (hd : 0 ≤ δ)
    (hr : controlled K H r α δ) :
    |1 - weight K H r G| ≤ exp (α*H + δ) - 1 := by sorry

theorem cutoff_error (ha : 0 ≤ α) (hd : 0 ≤ δ) (hr : controlled K H r α δ)
    (P : SimpleGraph (Fin n) → Prop) (m : ℕ) :
    |tilted n m (weight K H r) P - prob n m P| ≤
      exp (α*H + δ) - 1 + prob n m (fun G => ¬retained K H G) := by sorry

theorem cutoff_limit (m K H : ℕ → ℕ) (r : ℕ → ℕ × ℕ → ℝ) (α δ : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ α n) (hd : ∀ n, 0 ≤ δ n)
    (hr : ∀ n, controlled (K n) (H n) (r n) (α n) (δ n))
    (he : Tendsto (fun n => α n * H n + δ n) atTop (𝓝 0))
    (ho : Tendsto (fun n => prob n (m n) (fun G => ¬retained (K n) (H n) G)) atTop (𝓝 0))
    (P : ∀ n, SimpleGraph (Fin n) → Prop) :
    Tendsto (fun n => |tilted n (m n) (weight (K n) (H n) (r n)) (P n) -
      prob n (m n) (P n)|) atTop (𝓝 0) := by sorry

end

end FixedEdgesChallenge
