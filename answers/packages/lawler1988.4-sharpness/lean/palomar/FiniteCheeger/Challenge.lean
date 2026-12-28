module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Sharp finite Cheeger estimates with and without killing

Use undirected conductances and vertex masses. The budget specifies the
fraction of killing charged against the unit rate bound.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiniteCheeger

variable {V E : Type}

/-- Vertex mass, killing flow and one conductance per undirected edge. -/
structure Network (V E : Type) where
  mass : V → ℝ
  loss : V → ℝ
  left : E → V
  right : E → V
  weight : E → ℝ
  massPos : ∀ i, 0 < mass i
  lossNonneg : ∀ i, 0 ≤ loss i
  weightNonneg : ∀ e, 0 ≤ weight e

def indicator (f : V → ℝ) : Prop := ∀ x, f x = 0 ∨ f x = 1

namespace Network

variable [Fintype V] [Fintype E] (G : Network V E)

def vol (g : V → ℝ) := ∑ x, G.mass x * g x

def flow (g : V → ℝ) :=
  (∑ e, G.weight e * |g (G.left e) - g (G.right e)|) + ∑ x, G.loss x * g x

def energy (f : V → ℝ) :=
  (∑ e, G.weight e * (f (G.left e) - f (G.right e))^2) + ∑ x, G.loss x * (f x)^2

/-- Unit rate budget with coefficient b for killing. -/
def budget (b : ℝ) : Prop := ∀ g : V → ℝ, (∀ x, 0 ≤ g x) →
  (∑ e, G.weight e * (g (G.left e) + g (G.right e))) +
    b * (∑ x, G.loss x * g x) ≤ G.vol g

def expands (h : ℝ) : Prop := ∀ g : V → ℝ, indicator g → h * G.vol g ≤ G.flow g

end Network

def arc (h : ℝ) := 1 - Real.sqrt (1 - h^2)

def lower (h : ℝ) := if h ≤ 4/5 then arc h else (4*h - 2) / 3

/-- A path has sites 0 through N. The last edge terminates at the boundary. -/
def forward (r : ℝ) := 1 / (1 + r^2)
def drift (r : ℝ) := (1 - r^2) / (1 + r^2)
def first (r : ℝ) := 1 / (1 - r^2)
def scale (r : ℝ) (i : ℕ) := 1 / (r^i)^2
def edge (r : ℝ) (i : ℕ) := forward r * scale r i

def volume (N : ℕ) (r : ℝ) (g : ℕ → ℝ) :=
  first r * g 0 + ∑ i ∈ range N, scale r (i+1) * g (i+1)

def boundary (N : ℕ) (r : ℝ) (g : ℕ → ℝ) (z : ℝ) :=
  (∑ i ∈ range N, edge r i * |g i - g (i+1)|) + edge r N * |g N - z|

def power (N : ℕ) (r : ℝ) (f : ℕ → ℝ) (z : ℝ) :=
  (∑ i ∈ range N, edge r i * (f i - f (i+1))^2) + edge r N * (f N - z)^2

def curve (r : ℝ) := (1 - r)^2 / (1 + r^2)

def trial (N : ℕ) (r : ℝ) : ℝ :=
  (N * curve r + forward r) / (N + first r)

/-- Total mass against functions on two branches and their common center. -/
def total (N : ℕ) (r L : ℝ) (f g : ℕ → ℝ) (z : ℝ) :=
  volume N r f + volume N r g + L * z

end FiniteCheeger

open FiniteCheeger

namespace FiniteCheegerChallenge

theorem coarea {V E : Type} [Fintype V] [Fintype E]
    {G : Network V E} {h : ℝ} (hc : G.expands h) (g : V → ℝ) (hg : ∀ x, 0 ≤ g x) :
    h * G.vol g ≤ G.flow g := by sorry

theorem edgeBound {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c)
    (he : (1 + c)^2 = 1 + t^2) (x y : ℝ) :
    t * |x^2 - y^2| ≤ (x-y)^2 + c * (x^2 + y^2) := by sorry

theorem tangent {V E : Type} [Fintype V] [Fintype E] {G : Network V E} {h b t c : ℝ}
    (hex : G.expands h) (hb : G.budget b) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (he : (1+c)^2 = 1 + t^2) (hk : t ≤ 1 + b*c) (f : V → ℝ) :
    (t*h-c) * G.vol (fun x => (f x)^2) ≤ G.energy f := by sorry

theorem envelope {V E : Type} [Fintype V] [Fintype E] {G : Network V E} {h : ℝ}
    (hex : G.expands h) (hb : G.budget (1/2)) (hh : 0 ≤ h) (f : V → ℝ) :
    lower h * G.vol (fun x => (f x)^2) ≤ G.energy f := by sorry

theorem fullBudget {V E : Type} [Fintype V] [Fintype E] {G : Network V E} {h : ℝ}
    (hex : G.expands h) (hb : G.budget 1) (hh : 0 ≤ h) (hu : h < 1) (f : V → ℝ) :
    arc h * G.vol (fun x => (f x)^2) ≤ G.energy f := by sorry

theorem pairEquality {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) :
    (∀ x y : ℝ, (2-a)*(x+3*y) ≤ a*|x-y| + (2-2*a)*x + (6-2*a)*y) ∧
    (∀ x y : ℝ, a*(x-y)^2 + (2-2*a)*x^2 + (6-2*a)*y^2 =
      lower (2-a)*(x^2+3*y^2) + a/3*(x-3*y)^2) := by sorry

theorem pathRates {r : ℝ} (hr : 0 < r) (hu : r < 1) (i : ℕ) :
    0 < first r ∧ 0 < scale r i ∧ 0 < edge r i ∧
    edge r 0 = drift r * first r ∧ edge r 0 ≤ first r ∧
    edge r (i+1) + edge r i = scale r (i+1) ∧
    edge r (i+1) - edge r i = drift r * scale r (i+1) := by sorry

theorem pathCut {r : ℝ} (hr : 0 < r) (hu : r < 1) (N : ℕ) (g : ℕ → ℝ) :
    drift r * volume N r g ≤ boundary N r g 0 ∧
    drift r * volume N r (fun _ => 1) = boundary N r (fun _ => 1) 0 := by sorry

theorem twinCut {r L : ℝ} (hr : 0 < r) (hu : r < 1) (N : ℕ)
    (hL : 2 * volume N r (fun _ => 1) ≤ L) (f g : ℕ → ℝ) {z : ℝ}
    (hz : z = 0 ∨ z = 1) :
    drift r * min (total N r L f g z)
      (total N r L (fun i => 1 - f i) (fun i => 1 - g i) (1-z)) ≤
      boundary N r f z + boundary N r g z ∧
    drift r * min (total N r L (fun _ => 1) (fun _ => 0) 0)
      (total N r L (fun _ => 0) (fun _ => 1) 1) =
      boundary N r (fun _ => 1) 0 + boundary N r (fun _ => 0) 0 ∧
    2 * edge r N ≤ L := by sorry

theorem pathTrial {r : ℝ} (hr : 0 < r) (hu : r < 1) (N : ℕ) :
    volume N r (fun i => (r^i)^2) = N + first r ∧
    power N r (fun i => r^i) 0 = N * curve r + forward r ∧
    curve r < trial N r ∧ trial N r ≤ curve r + 1 / ((N:ℝ)+1) := by sorry

theorem twinTrial {r : ℝ} (hr : 0 < r) (hu : r < 1) (N : ℕ) (L : ℝ) :
    total N r L (fun i => r^i) (fun i => -(r^i)) 0 = 0 ∧
    (power N r (fun i => r^i) 0 + power N r (fun i => -(r^i)) 0) /
      total N r L (fun i => (r^i)^2) (fun i => (-(r^i))^2) 0 = trial N r := by sorry

theorem prescribed {h : ℝ} (hp : 0 < h) (hu : h < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ drift r = h ∧ curve r = arc h ∧
      ∀ N : ℕ, arc h < trial N r ∧ trial N r ≤ arc h + 1 / ((N:ℝ)+1) := by sorry

theorem shifted {h : ℝ} (hp : 4/5 ≤ h) (hu : h < 2) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ b * drift (1/3) + 2*(1-b) = h ∧
      ∀ N : ℕ, lower h < b * trial N (1/3) + 2*(1-b) ∧
        b * trial N (1/3) + 2*(1-b) ≤ lower h + 1 / ((N:ℝ)+1) := by sorry

theorem quadratic {k : ℕ} (hk : 4 ≤ k) :
    let r := (k:ℝ) / (k+1)
    2 * trial (k^4) r ≤ (1 + 3 / (k:ℝ)^2) * (drift r)^2 := by sorry

theorem projection {V I : Type} [Fintype V] [Fintype I] (g : V → ℝ) (p : I → V → ℝ)
    (ho : ∀ i j, i ≠ j → ∑ x, p i x * p j x = 0)
    (hp : ∀ i, ∑ x, g x * p i x = ∑ x, (p i x)^2) :
    ((Fintype.card I : ℝ) - 1) * (∑ x, (g x)^2) ≤
      ∑ i, ∑ x, (g x - p i x)^2 := by sorry

theorem assemble {T H Q F W C δ ε L : ℝ} (hH : 0 ≤ H) (hL : 0 < L)
    (hw : W ≤ 2 * ε * L^2) (hT : 0 ≤ T) (hs : 2*(T+H) ≤ W + L^2)
    (hf : δ*T - C*H ≤ F) (hq : 0 ≤ Q)
    (hd : δ + C ≤ Q * (1/2-ε)) :
    δ * (T + H) ≤ F + Q * H * (1 - H/L^2) := by sorry

theorem transfer {N : ℕ} {r L a : ℝ} (hr : 0 < r) (hu : r < 1)
    (hl : 0 ≤ L) (ha : 0 ≤ a) :
    (∀ f : ℕ → ℝ, a * volume N r (fun i => (f i)^2) ≤ power N r f 0) ↔
      ∀ (f g : ℕ → ℝ) (z : ℝ), total N r L f g z = 0 →
        a * total N r L (fun i => (f i)^2) (fun i => (g i)^2) (z^2) ≤
          power N r f z + power N r g z := by sorry

theorem hubParameters {d x A L : ℝ} (hd : 1 ≤ d) (hx : 0 < x)
    (hg : 2*x + 1 ≤ d) (ha : 1 ≤ A) (hl : (8*d)^2 * d * A < L) :
    let t := 8*d
    let D := t*L
    let C := 2*t^2*x*A
    let W := 2*D*d*A
    W ≤ 2 * (1/t) * L^2 ∧
    (t-1)*(L-1) ≤ D-C ∧ D-C ≤ L^2-1 ∧
    D*x/d + C ≤ (t-2)*L * (1/2-1/t) := by sorry

theorem realization {a b : ℝ} (hb : 0 < b) (h : b < a) (D : ℝ) (N : ℕ) :
    let r := Real.sqrt (b/a)
    let d := a+b
    let x := a-b
    let Z := D*d*x*b^N
    0 < r ∧ r < 1 ∧ drift r = x/d ∧
    Z * first r = D*d*a*b^N ∧ Z * edge r 0 = D*d*a*b^N*(x/d) ∧
    ∀ i ≤ N, Z * scale r i = D*d*x*a^i*b^(N-i) ∧
      Z * edge r i = D*d*x*a^i*b^(N-i)*(a/d) := by sorry

end FiniteCheegerChallenge
