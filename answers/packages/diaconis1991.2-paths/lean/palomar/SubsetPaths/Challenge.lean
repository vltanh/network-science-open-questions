module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-!
# Local paths in the Johnson graph

The finite statements concern distance moments, continuation counts,
mixing estimates for local tests, seed averaging and radial cuts.
The realization as a routing algorithm is in the manuscript.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SubsetPaths

/-- A path uses each directed edge at most once. -/
def load {Q E : Type} [Fintype Q] (path : Q → Finset E) (e : E) : ℕ :=
  ∑ q, if e ∈ path q then (path q).card else 0

def shell (k b j : ℕ) : ℕ := k.choose j * b.choose j

def avg {Ω : Type} [Fintype Ω] (p f : Ω → ℝ) : ℝ := ∑ w, p w * f w

/-- Sum over choices of the marked vertices, averaged over pair orientations.
There are d vertices of each color and z monochromatic pairs in all. -/
def tally (d z : ℝ) : ℝ := d - z + z / 2 + (d-z) * (d-z-1) / (2 * (z+2))

/-- A test of a bounded set of coordinates. -/
def Reads {Ω X Y : Type} (σ : Ω → X → Y) (I : Finset X) (f : Ω → ℝ) : Prop :=
  (∀ w, |f w| ≤ 1) ∧ ∀ v w, (∀ i ∈ I, σ v i = σ w i) → f v = f w

/-- Linear combinations of local tests, charged by absolute coefficients. -/
inductive Cost {Ω X Y : Type} (σ : Ω → X → Y) : ℕ → ℝ → (Ω → ℝ) → Prop
  | basic {I f} (h : Reads σ I f) : Cost σ I.card 1 f
  | scale {d b f} (r : ℝ) (h : Cost σ d b f) :
      Cost σ d (|r| * b) (fun w => r * f w)
  | add {d b c f g} (h : Cost σ d b f) (k : Cost σ d c g) :
      Cost σ d (b+c) (fun w => f w + g w)
  | pad {d e b f} (h : Cost σ d b f) (hde : d ≤ e) : Cost σ e b f

def Mix {Ω X Y : Type} [Fintype Ω] (σ : Ω → X → Y) (p q : Ω → ℝ)
    (d : ℕ) (ε : ℝ) : Prop :=
  ∀ I : Finset X, I.card ≤ d → ∀ f, Reads σ I f → |avg q f - avg p f| ≤ ε

def score {Ω : Type} (D J M : Ω → ℝ) (w : Ω) : ℝ :=
  D w + 2 * J w / M w

end SubsetPaths

open SubsetPaths

namespace SubsetPathsChallenge

theorem floorBound {Q E : Type} [Fintype Q] [Fintype E] (path : Q → Finset E)
    (d : Q → ℕ) (B : ℕ) (hd : ∀ q, d q ≤ (path q).card)
    (hu : ∀ e, load path e ≤ B) :
    ∑ q, (d q)^2 ≤ Fintype.card E * B := by sorry

theorem moments (k b : ℕ) :
    (∑ j ∈ range (k+2), j * shell (k+1) (b+1) j) = (k+1) * (k+b+1).choose (k+1) ∧
    (∑ j ∈ range (k+2), j^2 * shell (k+1) (b+1) j) = (k+1) * (b+1) * (k+b).choose k := by sorry

theorem orientations (d : ℕ) (p : ℕ → ℝ) (h1 : p 1 = 0)
    (h2 : p (d+1) = 0) (h3 : p (d+2) = 0)
    (hs : ∀ z ≤ d, p z * (d-(z:ℝ)) * (d-(z:ℝ)-1) = p (z+2) * ((z:ℝ)+2)^2) :
    ∑ z ∈ range (d+1), p z * tally d z = (d:ℝ) * ∑ z ∈ range (d+1), p z := by sorry

theorem orbit {H : Type} [Fintype H] (v : ℕ → H → ℝ) (ρ : ℝ)
    (h0 : ∀ i, |v 0 i| ≤ 1)
    (hc : ∀ j, ∑ i, (v (j+1) i)^2 ≤ ρ^2 * ∑ i, (v j i)^2)
    (j : ℕ) (i : H) : (v j i)^2 ≤ (ρ^2)^j * Fintype.card H := by sorry

theorem product {Ω X Y : Type} {σ : Ω → X → Y} {f g : Ω → ℝ}
    {d e : ℕ} {b c : ℝ} (hf : Cost σ d b f) (hg : Cost σ e c g) :
    Cost σ (d+e) (b*c) (fun w => f w * g w) := by sorry

theorem transfer {Ω X Y : Type} [Fintype Ω] {σ : Ω → X → Y} {p q : Ω → ℝ}
    {s d : ℕ} {ε b : ℝ} {f : Ω → ℝ}
    (hm : Mix σ p q s ε) (hf : Cost σ d b f) (hd : d ≤ s) :
    |avg q f - avg p f| ≤ b * ε := by sorry

theorem comparison {Ω X Y : Type} [Fintype Ω] {σ : Ω → X → Y}
    {p q D J M x : Ω → ℝ} {t : ℕ} {a b c m ε : ℝ}
    (hm : 0 < m) (hp : ∀ w, 0 ≤ p w) (hq : ∀ w, 0 ≤ q w)
    (hj : ∀ w, 0 ≤ J w ∧ J w ≤ 1) (hM : ∀ w, 2 ≤ M w)
    (hx : ∀ w, x w = 1 - 4 * M w / m)
    (hd : Cost σ 4 a D) (hJ : Cost σ 4 b J) (hX : Cost σ 2 c x)
    (hmix : Mix σ p q (4*t+4) ε) :
    |avg q (score D J M) - avg p (score D J M)| ≤
      (a + 8/m * (b * ∑ i ∈ range (2*t), c^i) + c^(2*t)) * ε +
      avg p (fun w => (x w)^(2*t)) := by sorry

theorem propagate {Ω : Type} [Fintype Ω] {p D J M f : Ω → ℝ} {y ε δ : ℝ}
    (hp : ∀ w, 0 ≤ p w) (hs : ∑ w, p w = 1) (hd : 0 ≤ δ)
    (hj : ∀ w, 0 ≤ J w ∧ J w ≤ 1)
    (hf : ∀ w, J w ≠ 0 → |f w - 2/M w| ≤ δ)
    (he : |avg p (score D J M) - y| ≤ ε) :
    |avg p (fun w => D w + J w * f w) - y| ≤ δ + ε := by sorry

theorem extract {Ω B C : Type} [Fintype Ω] [AddGroup B] [Fintype B]
    (data : Ω → C) (seed : Ω → B) (f : C → B → ℝ)
    (ht : ∀ b, ∃ τ : Equiv.Perm Ω, ∀ w, data (τ w) = data w ∧ seed (τ w) = seed w + b) :
    (Fintype.card B : ℝ) * (∑ w, f (data w) (seed w)) = ∑ w, ∑ b, f (data w) b := by sorry

theorem aggregate {I : Type} [Fintype I] (u v : I → ℝ) (s : Finset I)
    {ε δ B : ℝ} (hu : ∀ i, 0 ≤ u i) (he : 0 ≤ ε) (hb : 0 ≤ B)
    (hs : ∑ i ∈ sᶜ, u i ≤ δ * ∑ i, u i)
    (hc : ∀ i ∈ s, |v i - u i| ≤ ε * u i)
    (ht : ∀ i ∈ sᶜ, |v i - u i| ≤ B * u i) :
    |∑ i, v i - ∑ i, u i| ≤ (ε + B * δ) * ∑ i, u i := by sorry

theorem drift (k b j : ℝ) (hk : k ≠ 0) (hb : b ≠ 0) (hn : k+b ≠ 0) :
    ((k-j)*(b-j)-j^2) / (k*b) = (k+b) / (k*b) * (k*b / (k+b) - j) := by sorry

theorem radial {X : Type} [Fintype X] (s : Finset X) (π f : X → ℝ) (P : X → X → ℝ)
    (g μ : ℝ) (hn : ∑ i, π i = 1) (hm : ∑ i, π i * f i = μ)
    (hr : ∀ i j, π i * P i j = π j * P j i)
    (hd : ∀ i, ∑ j, P i j * (f j - f i) = g * (μ - f i))
    (hs : ∀ i ∈ s, ∀ j ∈ sᶜ, P i j ≠ 0 → f j - f i = 1) :
    ∑ i ∈ s, ∑ j ∈ sᶜ, π i * P i j =
      g * ∑ i ∈ s, ∑ j ∈ sᶜ, π i * π j * (f j - f i) := by sorry

theorem rounding {Q E I : Type} [Fintype Q] [Fintype E] [Fintype I]
    (block : I → Q) (A : E → I → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hA : ∀ e i, 0 ≤ A e i) (hc : ∀ i, ∑ e, A e i ≤ T)
    (S : Finset I) (p : I → ℝ) (hp : ∀ i ∈ S, 0 < p i)
    (hs : ∀ q, ∑ i ∈ S, (if block i = q then p i else 0) = 1) :
    ∃ R ⊆ S, (∀ q, (R.filter fun i => block i = q).card = 1) ∧
      ∀ e, ∑ i ∈ R, A e i ≤ (∑ i ∈ S, A e i * p i) + T := by sorry

theorem roundedPaths {Q E I : Type} [Fintype Q] [Fintype E] [Fintype I]
    (block : I → Q) (path : I → Finset E) (k : ℕ) (hl : ∀ i, (path i).card ≤ k)
    (p : I → ℝ) (hp : ∀ i, 0 < p i)
    (hs : ∀ q, ∑ i, (if block i = q then p i else 0) = 1) :
    ∃ R : Finset I, (∀ q, (R.filter fun i => block i = q).card = 1) ∧
      ∀ e, (∑ i ∈ R, if e ∈ path i then ((path i).card:ℝ) else 0) ≤
        (∑ i, (if e ∈ path i then ((path i).card:ℝ) else 0) * p i) + (k:ℝ)^2 := by sorry

end SubsetPathsChallenge
