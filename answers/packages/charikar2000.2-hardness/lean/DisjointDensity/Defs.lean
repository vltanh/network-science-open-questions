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
