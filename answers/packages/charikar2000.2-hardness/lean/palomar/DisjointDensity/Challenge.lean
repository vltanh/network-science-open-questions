module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace DisjointDensity

variable {V C : Type}

abbrev Arc (V : Type) := V → V → Prop

def Simple (H : Arc V) := (∀ u, ¬ H u u) ∧ ∀ u v, H u v → H v u

def edges (H : Arc V) (S T : Finset V) := #((S ×ˢ T).filter fun p => H p.1 p.2)

def missing (H : Arc V) (S T : Finset V) := #((S ×ˢ T).filter fun p => ¬ H p.1 p.2)

def scale (S T : Finset V) := Real.sqrt ((#S : ℝ) * #T)

def density (H : Arc V) (S T : Finset V) := (edges H S T : ℝ) / scale S T

def Upper (H : Arc V) (d : ℝ) :=
  ∀ S T : Finset V, Disjoint S T → (edges H S T : ℝ) ≤ d * scale S T

def blow (C : Type) (H : Arc V) : Arc (V × C) := fun p q => H p.1 q.1

abbrev Copies (V : Type) := V × Option V × Bool
abbrev Point (V : Type) := V × Copies V

def active (H : Arc V) (x : Point V) := H x.1 x.2.1 ∧ x.2.2.1 = none

def mate (x : Point V) : Point V := (x.1,x.2.1,x.2.2.1,!x.2.2.2)
def across (x : Point V) : Point V := (x.2.1,x.1,x.2.2)

def build (H : Arc V) (x y : Point V) :=
  (x.1 ≠ y.1 ∧ ¬ (active H x ∧ y = across x)) ∨ (active H x ∧ y = mate x)

def block [Fintype V] (S : Finset V) := S ×ˢ (univ : Finset (Copies V))

def width (V : Type) [Fintype V] := Fintype.card (Copies V)

def half (V : Type) [Fintype V] := (Fintype.card V / 2) * width V

def Meets (M B : ℕ) (z : ℝ) := (M : ℝ)^2 ≤ 2 * B + M * z

def Bisects [Fintype V] (H : Arc V) (B : ℕ) :=
  ∃ X : Finset V, 2 * #X = Fintype.card V ∧ edges H X Xᶜ ≤ B

def Accepts (H : Arc V) (M B : ℕ) :=
  ∃ S T : Finset V, S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧ Meets M B (density H S T)

def sample (A : Finset (V × C)) (f : V → C) [Fintype V] :=
  univ.filter fun v => (v,f v) ∈ A

end DisjointDensity

namespace DisjointDensity

variable {V : Type}

/-- An ordered edge weight, with a row for each source. -/
abbrev Kernel (V : Type) := V → V → ℝ

def rectangle (W : Kernel V) (S T : Finset V) := ∑ i ∈ S, ∑ j ∈ T, W i j

def form [Fintype V] (W : Kernel V) (f g : V → ℝ) :=
  ∑ i, ∑ j, W i j * (f i * g j)

def mark (S : Finset V) (i : V) : ℝ := if i ∈ S then 1 else 0

def Stochastic [Fintype V] (W : Kernel V) :=
  (∀ i j, 0 ≤ W i j) ∧ (∀ i j, W i j = W j i) ∧ ∀ i, ∑ j, W i j = 1

def CutBound [Fintype V] (H : Kernel V) (γ : ℝ) :=
  ∀ S : Finset V, 2 * rectangle H S Sᶜ ≤ γ * Fintype.card V

def Box (x : V → ℝ) := ∀ i, 0 ≤ x i ∧ x i ≤ 1

def Calibration (μ : ℝ) := 0 ≤ μ ∧ 9 ≤ 16 * (1 + μ) * (1 / 2 + μ)

def calibrated [Fintype V] (H R : Kernel V) (μ : ℝ) : Kernel V :=
  fun i j => H i j + 1 / (Fintype.card V : ℝ) + μ * R i j

def UpperWeight (W : Kernel V) (d : ℝ) :=
  ∀ S T : Finset V, Disjoint S T → rectangle W S T ≤ d * scale S T

def length₂ [Fintype V] (f : V → ℝ) := Real.sqrt (∑ i, f i ^ 2)

def Near [Fintype V] (A B : Kernel V) (δ : ℝ) :=
  ∀ f g : V → ℝ, |form A f g - form B f g| ≤ δ * length₂ f * length₂ g

def action [Fintype V] (W : Kernel V) (f : V → ℝ) (i : V) :=
  ∑ j, W i j * f j

def compose [Fintype V] (A B : Kernel V) : Kernel V :=
  fun i j => ∑ k, A i k * B k j

def uniform (V : Type) [Fintype V] : Kernel V :=
  fun _ _ => 1 / (Fintype.card V : ℝ)

def threeStep [Fintype V] (A B : Kernel V) := compose A (compose B A)

def sparse [Fintype V] (A B E R : Kernel V) (μ : ℝ) : Kernel V :=
  fun i j => threeStep A B i j + E i j + μ * R i j

def coeff : ℝ := (Real.sqrt 10 - 3) / 4

end DisjointDensity

namespace DisjointDensity

variable {K V : Type}

abbrev Fiber (K : Type) := K × K

def adjacency (G : Arc V) : Kernel V := fun i j => if G i j then 1 else 0

def plane [Field K] (c : K) : Arc (Fiber K) := fun p q => p.2 + q.2 - p.1 * q.1 = c

def times (a : ℝ) (H : Kernel V) : Kernel V := fun i j => a * H i j

def inflate (K : Type) [Fintype K] (H : Kernel V) : Kernel (V × K) :=
  fun p q => H p.1 q.1 / (Fintype.card K : ℝ)

def avg [Fintype V] (x : V → ℝ) := (∑ i, x i) / (Fintype.card V : ℝ)

def centered [Fintype V] (x : V → ℝ) (i : V) := x i - avg x

def regularLabels [Fintype V] (L : V → V → Finset K) (D : ℕ) :=
  (∀ i, L i i = ∅) ∧ (∀ i j, L i j = L j i) ∧ (∀ i, ∑ j, #(L i j) = D)

def multiple (L : V → V → Finset K) : Kernel V := fun i j => #(L i j)

def simpleLift [Field K] (L : V → V → Finset K) : Arc (V × Fiber K) :=
  fun p q => p.2.2 + q.2.2 - p.2.1 * q.2.1 ∈ L p.1 q.1

def Regular [Fintype V] (G : Arc V) (d : ℕ) := ∀ i, #(univ.filter (G i)) = d

end DisjointDensity

namespace DisjointDensity

variable {I V U : Type}

def shuffle (τ : Equiv.Perm I) : Kernel I := fun i j => if τ i = j then 1 else 0

def cloud [Fintype I] (v : I → U) (a : U) := (univ : Finset I).filter (fun i => v i = a)

def project [Fintype I] (v : I → U) : Kernel I :=
  fun i j => if v j = v i then 1 / (#(cloud v (v i)) : ℝ) else 0

def countDarts [Fintype I] (v : I → U) (τ : Equiv.Perm I) : Kernel U :=
  fun a b => ∑ i, (if v i = a then (if v (τ i) = b then 1 else 0) else 0)

def MaxFraction [Fintype I] [Fintype U] (v : I → U) (τ : Equiv.Perm I) (γ : ℝ) :=
  (∀ X : Finset U, 2 * rectangle (countDarts v τ) X Xᶜ ≤ γ * Fintype.card I) ∧
  (∃ X : Finset U, 2 * rectangle (countDarts v τ) X Xᶜ = γ * Fintype.card I)

def sheets (H : Kernel V) : Kernel (Bool × V) :=
  fun p q => if p.1 = q.1 then H p.2 q.2 else 0

def exchange (V : Type) : Equiv.Perm (Bool × V) where
  toFun p := (!p.1, p.2)
  invFun p := (!p.1, p.2)
  left_inv := by rintro ⟨b,i⟩; simp
  right_inv := by rintro ⟨b,i⟩; simp

def Realizes [Fintype V] (H R : Kernel V) (γ : ℝ) : Prop :=
  Stochastic H ∧ (∀ i, H i i = 0) ∧ Stochastic R ∧ CutBound H γ ∧
    ∃ S : Finset V, 2 * #S = Fintype.card V ∧
      2 * rectangle H S Sᶜ = γ * Fintype.card V ∧ rectangle R S Sᶜ = #S

def SpectralBound [Fintype V] (G : Arc V) (b : ℝ) : Prop :=
  ∀ f : V → ℝ, ∑ i, f i = 0 → |form (adjacency G) f f| ≤ b * (length₂ f) ^ 2

def Sandwich [Fintype V] (G : Arc V) (lo hi : ℝ) : Prop :=
  Upper G hi ∧ ∃ S : Finset V, 2 * #S = Fintype.card V ∧
    lo * scale S Sᶜ ≤ (edges G S Sᶜ : ℝ)

def massScale (K : Type) [Fintype K] (d : ℝ) := d * Fintype.card K

def liftError (K : Type) [Fintype K] (D : ℕ) (d δ : ℝ) :=
  massScale K d * (3 * δ) + D * Real.sqrt (Fintype.card K)

end DisjointDensity

namespace DisjointDensity

/-- Reciprocal choices of the eligibility multiplier are equally likely. -/
abbrev Bias := ℕ × ℕ × ℕ

def mixWeights : List (ℕ × ℕ) :=
  [(10,531121),(11,90833),(12,102740),(13,69634),(14,142785),(15,27540),
   (16,12616),(17,16867),(18,3113),(19,1114),(20,1637)]

def biases : List Bias :=
  mixWeights.flatMap fun (u,w) => [(u,10,w),(10,u,w)]

def scoreCurve (c R : ℝ) :=
  let k := 7 / (44 * (c + 1 / c))
  if R ≤ c ^ 2 then R / (2*c) + k / c ^ 2
  else max (c / 2) (c / 2 - k + k * (1 + c ^ 2) / R)

def mixture (R : ℝ) :=
  ((biases.map fun (u,v,w) => (w:ℝ) * scoreCurve (u/v) R).sum) / 2000000

def hemisphere (ρ : ℝ) := 1/2 + Real.arcsin ρ / Real.pi

end DisjointDensity

namespace DisjointDensity

variable {V : Type}

abbrev Dart (H : Arc V) := {p : V × V // H p.1 p.2}

def cliqueComp (H : Arc V) : Arc (Dart H) := fun p q =>
  p.val.1 ≠ q.val.1 ∧ p.val.swap ≠ q.val

def padCompl (F : Arc V) : Arc (V × Bool) := fun p q =>
  p ≠ q ∧ ¬ (p.2 = false ∧ q.2 = false ∧ F p.1 q.1)

def AtLeast (G : Arc V) (p q : ℕ) : Prop :=
  ∃ S T : Finset V, S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧
    p^2 * #S * #T ≤ q^2 * (edges G S T)^2

end DisjointDensity

namespace DisjointDensity

/-- A cut counts a unit edge if its endpoints have different bits. -/
def sepBit (u v : Bool) : ℕ := if u = v then 0 else 1

def bestBit (f : Bool → ℕ) := max (f false) (f true)

def forkCost (a b c d : Bool) := bestBit fun i =>
  sepBit i b + sepBit i c + sepBit i d + bestBit fun j => sepBit i j + sepBit j a

def fourCost (a b c d : Bool) :=
  forkCost a b c d + forkCost b a c d + forkCost c a b d + forkCost d a b c

def parityCost (r a b c : Bool) :=
  if r then bestBit fun d => fourCost a b c d + 2 * sepBit d false
  else fourCost a b c false

end DisjointDensity

namespace DisjointDensity

abbrev Grid (V I : Type) := (V × I) × I

variable {V I : Type}

def Connected [Fintype V] (H : Arc V) :=
  ∀ X : Finset V, X.Nonempty → Xᶜ.Nonempty → ∃ v ∈ X, ∃ w ∈ Xᶜ, H v w

def Bipartite (H : Arc V) := ∃ c : V → Bool, ∀ v w, H v w → c v ≠ c w

def whole (I : Type) [Fintype I] (X : Finset V) : Finset (Grid V I) :=
  (X ×ˢ univ) ×ˢ univ

def rowPart (S : Finset (Grid V I)) (r : V × I) := S.filter fun p => p.1 = r

def RowData [Fintype V] [Fintype I] (H : Arc V) (J : Arc (Grid V I)) : Prop :=
  Simple J ∧
  (∀ (S : Finset (Grid V I)) (r : V × I),
    (rowPart S r).Nonempty → (rowPart Sᶜ r).Nonempty → 2 ≤ edges J (rowPart S r) (rowPart Sᶜ r)) ∧
  (∀ v i j, i ≠ j → ∃ p q, J ((v,i),p) ((v,j),q)) ∧
  (∀ p q p' q', J p q → J p' q' → p.1.1 ≠ q.1.1 → p'.1.1 ≠ q'.1.1 →
     p.1 = p'.1 → p = p' ∧ q = q') ∧
  ∀ X : Finset V, edges J (whole I X) (whole I Xᶜ) = 2 * edges H X Xᶜ

def nonedges (J : Arc V) : Arc V := fun p q => p ≠ q ∧ ¬ J p q

end DisjointDensity
-- END SHARED DEFINITIONS

open DisjointDensity

namespace DisjointDensityChallenge

theorem regular (V : Type) [Fintype V] (H : Arc V) (h : Simple H) :
    Simple (build H) ∧ ∀ x, #(univ.filter (build H x)) = (Fintype.card V - 1) * width V := by sorry

theorem deficit (s t q e M B : ℕ) (hs : 0 < s) (ht : 0 < t)
    (hn : s + t ≤ 2*M) (he : e + q = s*t) (hb : 4*B < M)
    (hm : Meets M B ((e : ℝ) / Real.sqrt ((s : ℝ)*t))) :
    s + t = 2*M ∧ q ≤ 2*B ∧ M^2 ≤ s*t + 4*B := by sorry

theorem blocks (V : Type) [Fintype V] (H : Arc V) (S T : Finset (Point V))
    (h : Disjoint S T) (hc : S ∪ T = univ)
    (hq : 2 * missing (build H) S T + 2 < width V) :
    ∃ X : Finset V, S = block X ∧ T = block Xᶜ := by sorry

theorem cost (V : Type) [Fintype V] (H : Arc V) (X : Finset V) :
    missing (build H) (block X) (block Xᶜ) = 2 * edges H X Xᶜ := by sorry

theorem reduction (V : Type) [Fintype V] (H : Arc V) (a B : ℕ)
    (ha : 1 ≤ a) (hn : Fintype.card V = 2*a) (hb : B ≤ a^2) :
    Accepts (build H) (half V) B ↔ Bisects H B := by sorry

/-- Integer verification at a rational threshold. See `lem:squared`. -/
theorem squared (V : Type) (G : Arc V) (p q : ℕ) (hq : 0 < q) :
    AtLeast G p q ↔ ∃ S T : Finset V, S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧
      (p:ℝ)/q ≤ density G S T := by sorry

/-- The transformation from Simple Max Cut to a regular simple graph with integral test.
See `thm:maxCut`. -/
theorem maxCut (V : Type) [Fintype V] [Nonempty V] (F : Arc V) (hF : Simple F)
    (k : ℕ) (hk : k ≤ (Fintype.card V)^2) :
    let G := build (padCompl F)
    let M := half (V × Bool)
    let a := Fintype.card V
    Simple G ∧ Regular G ((2*a-1) * width (V × Bool)) ∧
      Fintype.card (Point (V × Bool)) = 2*M ∧ M = 4*a^2*(2*a+1) ∧ 0 < M ∧
      (AtLeast G (M^2 - 2*(a^2-k)) M ↔ ∃ X : Finset V, k ≤ edges F X Xᶜ) := by sorry

theorem sampleCounts (V C : Type) [Fintype V] [Fintype C] (H : Arc V)
    (h : ∀ u, ¬ H u u) (S T : Finset (V × C)) :
    (∑ f : V → C, #(sample S f)) * Fintype.card C = Fintype.card (V → C) * #S ∧
    (∑ f : V → C, edges H (sample S f) (sample T f)) * Fintype.card C ^ 2 =
      Fintype.card (V → C) * edges (blow C H) S T := by sorry

theorem scaling (V C : Type) [Fintype V] [Fintype C] [Nonempty C]
    (H : Arc V) (h : ∀ u, ¬ H u u) (d : ℝ) (hd : 0 ≤ d) :
    Upper (blow C H) (Fintype.card C * d) ↔ Upper H d := by sorry

/-- Majority in the dart cliques followed by balancing loses at most half a unit.
See `lem:cliqueLoss`. -/
theorem cliqueLoss (V : Type) [Fintype V] (H : Arc V) (hh : Simple H)
    (a k M : ℕ) (hn : Fintype.card V = 2*a) (hr : Regular H k)
    (hk : 3 ≤ k) (hm : M = a*k) (hm' : 12 ≤ M)
    (S T : Finset (Dart H)) (hs : S.Nonempty) (ht : T.Nonempty) (hd : Disjoint S T) :
    ∃ X : Finset V, #X = a ∧
      (edges H X Xᶜ : ℝ) ≤ (M:ℝ) * (M - density (cliqueComp H) S T) + 1/2 := by sorry

/-- The dense graph obtained by complementing matched dart cliques.
See `thm:cliqueThreshold`. -/
theorem cliqueThreshold (V : Type) [Fintype V] (H : Arc V) (hh : Simple H)
    (a k M B : ℕ) (hn : Fintype.card V = 2*a) (hr : Regular H k)
    (hk : 3 ≤ k) (hm : M = a*k) (hm' : 12 ≤ M) (hb : B ≤ M^2) :
    let G := cliqueComp H
    Fintype.card (Dart H) = 2*M ∧ Simple G ∧ Regular G (2*M-k-1) ∧
      (AtLeast G (M^2 - B) M ↔ Bisects H B) := by sorry

/-- For a connected graph of maximum degree three, the complement itself suffices.
See `thm:subcubic`. -/
theorem subcubic (V : Type) [Fintype V] (H : Arc V) (hh : Simple H)
    (hc : ∀ X : Finset V, X.Nonempty → Xᶜ.Nonempty → ∃ v ∈ X, ∃ w ∈ Xᶜ, H v w)
    (hd : ∀ v, #(univ.filter (H v)) ≤ 3)
    (M B : ℕ) (hn : Fintype.card V = 2*M) (hm : 12 ≤ M) (hb : B ≤ M^2) :
    let G : Arc V := fun x y => x ≠ y ∧ ¬ H x y
    AtLeast G (M^2 - B) M ↔ Bisects H B := by sorry

/-- Bipartite regular graphs with the prescribed row and port structure.
See `lem:rowConstruction`. -/
theorem rowConstruction (V : Type) [Fintype V] [Nonempty V] (H : Arc V) (hh : Simple H)
    (w k : ℕ) (hk : 3 ≤ k) (hw : k ≤ w) (hv : Fintype.card V ≤ w) :
    ∃ J : Arc (Grid V (Fin w × Bool)), RowData H J ∧ Regular J k ∧
      Bipartite J ∧ (Connected H → Connected J) := by sorry

/-- A high-scoring pair yields a bisection of cost at most the budget.
At equality the pair consists of whole blocks. See `lem:rowRound`. -/
theorem rowRound (V I : Type) [Fintype V] [Fintype I]
    (H : Arc V) (J : Arc (Grid V I)) (hJ : RowData H J)
    (a B m M : ℕ) (ha : 1 ≤ a) (hn : Fintype.card V = 2*a)
    (hw : Fintype.card I = m) (hm : 5*B < m) (hM : M = a*m^2)
    (S T : Finset (Grid V I)) (hs : S.Nonempty) (ht : T.Nonempty)
    (hd : Disjoint S T) (h : Meets M B (density (nonedges J) S T)) :
    ∃ X : Finset V, #X = a ∧ edges H X Xᶜ ≤ B ∧
      (edges H X Xᶜ = B → S = whole I X ∧ T = whole I Xᶜ) := by sorry

/-- Fixed complement degree and a bipartite graph of missing edges.
See `thm:rowGap`. -/
theorem rowGap (V I : Type) [Fintype V] [Fintype I]
    (H : Arc V) (J : Arc (Grid V I)) (hJ : RowData H J)
    (a B m M : ℕ) (ha : 1 ≤ a) (hn : Fintype.card V = 2*a)
    (hw : Fintype.card I = m) (hm : 5*B < m) (hM : M = a*m^2)
    (k : ℕ) (hr : Regular J k) (hp : Bipartite J) :
    let G := nonedges J
    Fintype.card (Grid V I) = 2*M ∧ Simple G ∧ Regular G (2*M-k-1) ∧
      Bipartite (nonedges G) ∧ (AtLeast G (M^2 - 2*B) M ↔ Bisects H B) := by sorry

/-- The Max Cut test with a connected bipartite regular complement.
See `thm:fixedDegree`. -/
theorem fixedDegree (V : Type) [Fintype V] [Nonempty V] (F : Arc V) (hh : Simple F)
    (k b : ℕ) (hk : 3 ≤ k) (hb : b ≤ (Fintype.card V)^2) :
    let a := Fintype.card V
    let w := 3*a^2 + k
    let M := a*(2*w)^2
    let W := Grid (V × Bool) (Fin w × Bool)
    ∃ G : Arc W, Fintype.card W = 2*M ∧ Simple G ∧ Regular G (2*M-k-1) ∧
      Bipartite (nonedges G) ∧ Connected (nonedges G) ∧ Regular (nonedges G) k ∧
      (AtLeast G (M^2 - 2*(a^2-b)) M ↔ ∃ X : Finset V, b ≤ edges F X Xᶜ) := by sorry

/-- A loopless cut form attains its maximum on indicator vectors. See `lem:roundCut`. -/
theorem roundCut (V : Type) [Fintype V] (H : Kernel V) (hH : ∀ i, H i i = 0)
    (x : V → ℝ) (hx : Box x) :
    ∃ S : Finset V, form H x (fun i => 1 - x i) ≤ rectangle H S Sᶜ := by sorry

/-- Complete omitted vertices by unbiased independent choices. See `lem:completion`. -/
theorem completion (V : Type) [Fintype V] (H : Kernel V)
    (hH : Stochastic H) (hd : ∀ i, H i i = 0)
    (S T : Finset V) (hst : Disjoint S T) :
    ∃ X : Finset V, rectangle H S T + ((Fintype.card V : ℝ) - #S - #T) / 4 ≤
      rectangle H X Xᶜ := by sorry

/-- The endpoint of the admissible interval for the matching weight. See `lem:coefficient`. -/
theorem coefficient (μ : ℝ) : Calibration μ ↔ coeff ≤ μ := by sorry

/-- The scalar comparison for a pair of unequal or incomplete sides. See `lem:calibration`. -/
theorem calibration (s t e n μ : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
    (hn : s + t ≤ n) (he : e ≤ s) (hμ : Calibration μ) :
    n * e + s * t + n * μ * s ≤
      (2 * e + (n - s - t) / 2 + n * (1 / 2 + μ)) * Real.sqrt (s * t) := by sorry

/-- A cut upper bound controls all disjoint rectangles. See `thm:transfer`. -/
theorem transfer (V : Type) [Fintype V] (H R : Kernel V) (γ μ : ℝ)
    (hH : Stochastic H) (hd : ∀ i, H i i = 0) (hR : Stochastic R)
    (hc : CutBound H γ) (hμ : Calibration μ) :
    UpperWeight (calibrated H R μ) (γ + 1 / 2 + μ) := by sorry

/-- A bisecting cut that crosses the entire auxiliary kernel attains the bound.
See `lem:attainment`. -/
theorem attainment (V : Type) [Fintype V] (H R : Kernel V) (γ μ : ℝ)
    (S : Finset V) (hS : 2 * #S = Fintype.card V)
    (hH : 2 * rectangle H S Sᶜ = γ * Fintype.card V) (hR : rectangle R S Sᶜ = #S) :
    rectangle (calibrated H R μ) S Sᶜ = (γ + 1 / 2 + μ) * scale S Sᶜ := by sorry

/-- Below the matching threshold a triangle profile beats the balanced score.
See `lem:triangle`. -/
theorem triangle (μ : ℝ) (hμ : μ < coeff) :
    ∃ t : ℝ, 1 < t ∧ t < 2 ∧
      (2/(1+t) + 1/2 + μ) * Real.sqrt t < 1 + t/(1+t) + μ := by sorry

/-- A disjoint union of two sheets converts any maximum cut fraction into a balanced witness.
See `thm:dartProfile`. -/
theorem dartProfile (I U : Type) [Fintype I] [Fintype U]
    (v : I → U) (τ : Equiv.Perm I) (γ : ℝ)
    (hi : Function.Involutive τ) (hl : ∀ i, v i ≠ v (τ i)) (hγ : MaxFraction v τ γ) :
    Realizes (threeStep (sheets (project v)) (sheets (shuffle τ)))
      (shuffle (exchange I)) γ := by sorry

/-- A bilinear error bound perturbs every rectangular score by at most the same amount.
See `lem:robust`. -/
theorem robust (V : Type) [Fintype V] (A B : Kernel V) (δ : ℝ)
    (h : Near A B δ) (S T : Finset V) :
    |rectangle A S T - rectangle B S T| ≤ δ * scale S T := by sorry

/-- Expander replacement changes the bilinear form by at most three mixing errors.
See `lem:replacement`. -/
theorem replacement (V : Type) [Fintype V] (A P B E R : Kernel V) (μ δ : ℝ)
    (hA : Stochastic A) (hP : Stochastic P) (hB : Stochastic B)
    (hδ : 0 ≤ δ) (h : Near A P δ) (he : Near E (uniform V) δ) :
    Near (sparse A B E R μ) (calibrated (threeStep P B) R μ) (3 * δ) := by sorry

/-- The incidence graph of a shifted affine plane has small discrepancy. See `lem:incidence`. -/
theorem incidence (K : Type) [Field K] [Fintype K] (c : K) :
    (∀ p, ∑ q, adjacency (plane c) p q = Fintype.card K) ∧
    Near (adjacency (plane c)) (times (Fintype.card K) (uniform (Fiber K)))
      (Real.sqrt (Fintype.card K)) := by sorry

/-- Replacing parallel edges by disjoint incidence graphs preserves exact regularity.
See `lem:simplicity`. -/
theorem simplicity (V K : Type) [Fintype V] [Field K] [Fintype K]
    (L : V → V → Finset K) (D : ℕ) (h : regularLabels L D) :
    Simple (simpleLift L) ∧ Regular (simpleLift L) (D * Fintype.card K) := by sorry

/-- Uniform error for a simultaneous lift of all edge occurrences.
See `thm:fiberError`. -/
theorem fiberError (V K : Type) [Fintype V] [Field K] [Fintype K]
    (L : V → V → Finset K) (D : ℕ) (h : regularLabels L D) :
    Near (adjacency (simpleLift L))
      (times (Fintype.card K) (inflate (Fiber K) (multiple L)))
      (D * Real.sqrt (Fintype.card K)) := by sorry

/-- Uniform duplication preserves the operator error after degree normalization.
See `lem:inflation`. -/
theorem inflation (V C : Type) [Fintype V] [Fintype C] [Nonempty C]
    (H R : Kernel V) (δ : ℝ) (hδ : 0 ≤ δ) (h : Near H R δ) :
    Near (inflate C H) (inflate C R) δ := by sorry

/-- Fractional cuts of a uniformly duplicated loopless kernel can be rounded on the base.
See `lem:blockCut`. -/
theorem blockCut (V C : Type) [Fintype V] [Fintype C] [Nonempty C]
    (H : Kernel V) (hH : ∀ i, H i i = 0) (γ : ℝ) (h : CutBound H γ) :
    CutBound (inflate C H) γ := by sorry

/-- A sparse simple regular graph inherits the calibrated score and spectral bound.
See `thm:transferGap`. -/
theorem transferGap (V K : Type) [Fintype V] [Field K] [Fintype K]
    (A P B E R : Kernel V) (L : V → V → Finset K)
    (D : ℕ) (d δ γ μ : ℝ)
    (hA : Stochastic A) (hP : Stochastic P) (hB : Stochastic B)
    (hc : Realizes (threeStep P B) R γ) (hμ : Calibration μ)
    (hd : 0 ≤ d) (hδ : 0 ≤ δ) (hm : Near A P δ) (he : Near E (uniform V) δ)
    (hl : regularLabels L D) (hw : multiple L = times d (sparse A B E R μ)) :
    let G := simpleLift L
    let W := massScale K d
    let ε := liftError K D d δ
    Simple G ∧ Regular G (D * Fintype.card K) ∧
    Sandwich G (W * (γ + 1 / 2 + μ) - ε) (W * (γ + 1 / 2 + μ) + ε) ∧
    SpectralBound G (W * (1 + μ) + ε) := by sorry

/-- Sparse transference from darts and local and global expanders. See `thm:graphGap`. -/
theorem graphGap (I U K : Type) [Fintype I] [Fintype U] [Field K] [Fintype K]
    (v : I → U) (τ : Equiv.Perm I) (γ : ℝ)
    (hi : Function.Involutive τ) (hl : ∀ i, v i ≠ v (τ i)) (hγ : MaxFraction v τ γ)
    (A E : Kernel (Bool × I)) (h b : ℕ) (μ δ : ℝ)
    (hA : Stochastic A) (hE : Stochastic E)
    (hc : ∀ i j, v i.2 ≠ v j.2 → A i j = 0) (he : ∀ i, E i i = 0)
    (ha : ∀ i j, ∃ n : ℕ, (n:ℝ) = h * A i j)
    (hen : ∀ i j, ∃ n : ℕ, (n:ℝ) = (h:ℝ)^2 * E i j)
    (hb : (b:ℝ) = (h:ℝ)^2 * μ) (hμ : coeff ≤ μ)
    (hδ : 0 ≤ δ) (hm : Near A (sheets (project v)) δ)
    (hm' : Near E (uniform _) δ) (hq : 2*h^2 + b ≤ Fintype.card K) :
    let D := 2*h^2 + b
    let W := massScale K ((h:ℝ)^2)
    let ε := liftError K D ((h:ℝ)^2) δ
    ∃ G : Arc ((Bool × I) × Fiber K), Simple G ∧ Regular G (D * Fintype.card K) ∧
      Sandwich G (W * (γ + 1/2 + μ) - ε) (W * (γ + 1/2 + μ) + ε) ∧
      SpectralBound G (W * (1 + μ) + ε) := by sorry

/-- Optimal local cut values of the parity gadgets. See `lem:parity`. -/
theorem parity (r a b c : Bool) :
    parityCost r a b c = 14 + (if r then 2 else 0) +
      (if (a ^^ b ^^ c) = r then 2 else 0) := by sorry

/-- The limiting ratios and the expansion bound. See `lem:ratios`. -/
theorem ratios :
    let offset := 1/2 + coeff
    (16/21 + offset)/(17/21 + offset) =
      (43 + 21*Real.sqrt 10)/(47 + 21*Real.sqrt 10) ∧
    (16/21 + offset)/(17/21 + offset) < 219/227 ∧
    (3/4 + offset)/((1+1/Real.sqrt 2)/2 + offset) < 463/500 ∧
    (1 + coeff)/(2 + coeff) < 51/100 := by sorry

/-- Spectral control of an arbitrary rectangle. See `lem:mixBound`. -/
theorem mixBound (V : Type) [Fintype V] [Nonempty V] (G : Arc V)
    (D : ℕ) (Λ : ℝ) (hg : Simple G) (hd : Regular G D) (hp : 0 ≤ Λ)
    (hl : SpectralBound G Λ) (S T : Finset V) :
    (edges G S T : ℝ) ≤ (Λ + D * scale S T / Fintype.card V) * scale S T := by sorry

/-- Small rectangles are controlled by mixing, large ones by deleting common vertices.
See `thm:overlap`. -/
theorem overlap (V : Type) [Fintype V] [Nonempty V] (G : Arc V) (D : ℕ)
    (Λ u α β : ℝ) (hg : Simple G) (hd : Regular G D) (hp : 0 ≤ Λ)
    (hl : SpectralBound G Λ) (hu : 0 ≤ u) (hub : Upper G u)
    (ha : 0 < α) (hb : 0 ≤ β) (S T : Finset V)
    (hk : (#(S ∩ T) : ℝ) ≤ β * Fintype.card V) :
    (edges G S T : ℝ) ≤ max (Λ + D * α) (u + D * β / α) * scale S T := by sorry

/-- Enlarging one side realizes any prescribed intersection up to half the order.
See `lem:enlarge`. -/
theorem enlarge (V : Type) [Fintype V] (G : Arc V) (S : Finset V)
    (hs : 2 * #S = Fintype.card V) (k : ℕ) (hk : 2 * k ≤ Fintype.card V) :
    ∃ T : Finset V, #(S ∩ T) = k ∧ edges G S Sᶜ ≤ edges G S T ∧
      2 * scale S T ≤ (Fintype.card V : ℝ) + k := by sorry

/-- Putting the entire clique in both sets realizes the fixed-size score. See `lem:coreLift`. -/
theorem coreLift (V : Type) (F : Arc V) (C X : Finset V) (h : Disjoint X C) :
    let G : Arc V := fun i j =>
      (i ∈ C ∧ j ∈ C ∧ i ≠ j) ∨ (i ∉ C ∧ j ∉ C ∧ F i j)
    #(C ∪ X) = #C + #X ∧
      edges G (C ∪ X) (C ∪ X) = #C * (#C - 1) + edges F X X := by sorry

/-- A lower bound on overlap reduces to an induced subgraph of prescribed size.
See `thm:coreBound`. -/
theorem coreBound (V : Type) (F : Arc V) (C W : Finset V) (k : ℕ)
    (hw : ∀ i j, F i j → i ∈ W ∧ j ∈ W)
    (hc : 6 * #W + 1 ≤ #C) (hk : k ≤ #C) (S T : Finset V)
    (hst : #C + k ≤ #(S ∩ T)) :
    let G : Arc V := fun i j =>
      (i ∈ C ∧ j ∈ C ∧ i ≠ j) ∨ (i ∉ C ∧ j ∉ C ∧ F i j)
    ∃ X : Finset V, Disjoint X C ∧ #X = k ∧
      (edges G S T : ℝ) * (#C + k) ≤
        ((#C : ℝ) * (#C - 1 : ℕ) + edges F X X) * scale S T := by sorry

/-- Near the upper bound the omitted mass and the side imbalance are small.
See `lem:capDeficit`. -/
theorem capDeficit (P K s t e q δ D : ℝ)
    (hp : 4 ≤ P) (hs : 0 ≤ s) (ht : 0 ≤ t) (he : e ≤ s*t) (hδ : 0 ≤ δ) (hq : 0 ≤ q)
    (htot : s+t+δ = 2*P) (hm : e+q+K-δ ≤ s*t)
    (hscore : P^2 ≤ K+D+P*(e/Real.sqrt (s*t))) (hpos : 0 < s*t) :
    q ≤ D ∧ P*δ ≤ 4*D ∧ (P-s)^2 ≤ 4*D ∧ (P-t)^2 ≤ 4*D := by sorry

/-- Rounding block profiles with a cap on the overlap. See `thm:portCut`. -/
theorem portCut (V : Type) [Fintype V] (H : Arc V) (a B : ℕ)
    (ha : 1 ≤ a) (hn : Fintype.card V = 2*a) (hB : B ≤ a^2)
    (r L K P s t e q δ : ℝ) (hr : 1 ≤ r) (hL : 100*(a:ℝ)^4*r ≤ L)
    (hK : 0 ≤ K) (hP : P = a*L+K) (hs : 0 < s) (ht : 0 < t)
    (he : e ≤ s*t) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (htot : s+t+δ = 2*P) (hm : e+q+K-δ ≤ s*t)
    (x y : V → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ L) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ L)
    (hcov : ∀ i, L-δ ≤ x i+y i)
    (hsx : s ≤ K + ∑ i, x i) (hty : t ≤ K + ∑ i, y i)
    (hbl : ∑ i, min (x i) (y i) * (max (x i) (y i) - 1) ≤ q)
    (hport : ∑ p ∈ (univ.filter fun p : V × V => H p.1 p.2),
      max 0 (r+x p.1-L) * max 0 (r+y p.2-L) ≤ q)
    (hscore : P^2 ≤ K + (B+1/2 : ℝ)*r^2 + P*(e/Real.sqrt (s*t))) :
    Bisects H B := by sorry

/-- The hyperplane estimate for the contribution of one eligible arc. See `lem:angle`. -/
theorem angle (z b ρ : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (hρ : ρ ≤ 1) (hmin : -(1 - z) ≤ ρ) (hjoint : b - 3/2 * (1-z) ≤ ρ) :
    z * (1/2 + b / Real.pi) ≤ hemisphere ρ := by sorry

/-- An individual normalized level in the semidefinite rounding rule. See `lem:oneLevel`. -/
theorem oneLevel (c R z r t ρ : ℝ) (hc : 0 < c) (hR : 1 ≤ R)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hr : 0 ≤ r) (hm : r ≤ min (R/c) c)
    (ht : 0 ≤ t) (ht' : c*t ≤ 1) (hρ : ρ ≤ 1)
    (hl : z*r/R - min (r/R) (t*(1-z/R)) - c*(1-z) ≤ (c+1/c)*ρ) :
    z * (1/2 + (r/R - min (r/R) (t*(1-1/R))) / (c+1/c) / Real.pi) ≤ hemisphere ρ := by sorry

/-- Piecewise evaluation of the integrated lower bound for an arc. See `lem:curve`. -/
theorem curve (c R : ℝ) (hc : 0 < c) (hR : 1 ≤ R) :
    let m := min (R / c) c
    scoreCurve c R = m/2 + 7*m/(44*(c+1/c)*R) * max 0 (m - (R-1)/c) := by sorry

/-- Midpoint quadrature for one arc, with its eligibility and conflict thresholds.
See `thm:arcScore`. -/
theorem arcScore (I : Type) [Fintype I] (c R z ν l : ℝ)
    (hc : 0 < c) (hR : 1 ≤ R) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hν : 0 ≤ ν) (hl : 0 ≤ l) (hl' : l ≤ min (R/c) c) (hcl : c*ν*l ≤ 1)
    (r w ρ : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i)
    (hm : ∀ i, r i ≤ min (R/c) c) (hρ : ∀ i, ρ i ≤ 1)
    (hcor : ∀ i, z*r i/R - min (r i/R) ((if r i ≤ l then ν*r i else 0) * (1-z/R)) -
      c*(1-z) ≤ (c+1/c)*ρ i)
    (hmass : ∑ i, w i = min (R/c) c)
    (hfirst : ∑ i, w i*r i = (min (R/c) c)^2/2)
    (hpart : ∑ i, w i * (if r i ≤ l then r i else 0) = l^2/2) :
    z * scoreCurve c R ≤ ∑ i, w i * hemisphere (ρ i) := by sorry

/-- Exact lower bound for the bias distribution. See `lem:certificate`. -/
theorem certificate (R : ℝ) (hR : 1 ≤ R) : 51001/100000 ≤ mixture R := by sorry

/-- The potential guarantees the required disjoint density. See `lem:penalty`. -/
theorem penalty (s t c e x y f : ℝ)
    (hs : 0 < s) (ht : 0 < t) (hc : 0 < c) (he : 0 ≤ e)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 < f - 51*e/200 * (c*x/s + y/(c*t))) :
    51/100 * (e / Real.sqrt (s*t)) * Real.sqrt (x*y) < f := by sorry

/-- A finite mixture of sufficiently profitable trials has a profitable deterministic realization.
See `lem:trial`. -/
theorem trial (I : Type) [Fintype I] (a gain cost value : I → ℝ)
    (e : ℝ) (he : 1 ≤ e) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    (hg : 51001/400000 * (e-1/1000000) ≤ ∑ i, a i*gain i)
    (hc : ∑ i, a i*cost i ≤ 1/2)
    (hv : ∀ i, gain i - 51*e/200 * cost i - 1/1000000 ≤ value i) :
    ∃ i, 0 < value i := by sorry

/-- Conditional choice with errors in averaging and in the evaluation of candidates.
See `lem:conditional`. -/
theorem conditional (I : Type) [Fintype I] (a exactValue estimate : I → ℝ)
    (v ε δ : ℝ) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    (hv : v - ε ≤ ∑ i, a i * exactValue i)
    (he : ∀ i, |exactValue i - estimate i| ≤ δ)
    (j : I) (hj : ∀ i, estimate i ≤ estimate j) :
    v - ε - 2*δ ≤ exactValue j := by sorry

end DisjointDensityChallenge
