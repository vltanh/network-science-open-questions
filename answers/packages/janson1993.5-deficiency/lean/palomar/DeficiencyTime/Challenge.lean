module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# The first crossing of a deficiency threshold

The finite reversal and coefficient identities describe the marked kernel
law. The limits are stated with explicit hypotheses on the static weights,
the mixed moments and the coupling of the path counts.
-/

@[expose] public section
open Finset Function Filter Topology
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace DeficiencyTime

def first (d m : ℕ) (D : ℕ → ℕ) : Prop :=
  d < D m ∧ ∀ j, j < m → D j ≤ d

def hit (d m : ℕ) (D : ℕ → ℕ) (x : ℝ) : ℝ :=
  if first d m D then x else 0

def exposed (d after before : ℕ) (x : ℝ) : ℝ :=
  if d < after ∧ before ≤ d then x else 0

/-- For a cubic loop, b is the degree at the far end of its remaining path. -/
def remaining (loop : Bool) (a b : ℕ) : ℕ :=
  if loop then
    if a = 3 then b - 4 else (a - 5) + (b - 3)
  else (a - 4) + (b - 4)

def loss (loop : Bool) (a b : ℕ) : ℕ :=
  (a - 3) + (b - 3) - remaining loop a b

/-- Mark a position in a path with i internal vertices. -/
def markedSum (F : ℕ → ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ a ∈ range (i+1), F a (i-a)

/-- Applying an Euler derivative to the tree and pole factors. -/
def derivatives (u : ℝ) (C : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, a, k => C a k
  | n+1, a, k => a * derivatives u C n a (k+1) +
      (u+k) * derivatives u C n (a+1) (k+2)

/-- One branch of the binary tree in a retained kernel neighborhood. -/
def arm (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (2 * arm q n - (arm q n)^2) / (2-q)

def below {I : Type} (x a : I → ℕ) : ℝ :=
  if ∀ i, x i ≤ a i then 1 else 0

def cap (a x : ℕ) : ℝ := (min x (a+1) : ℕ)

end DeficiencyTime
-- END SHARED DEFINITIONS

open DeficiencyTime
open scoped Classical

namespace DeficiencyTimeChallenge

theorem reverseHit {Ω : Type} [Fintype Ω] (m d : ℕ) (D : Ω → ℕ → ℕ)
    (del : Ω → Fin m → ℕ) (w : Ω → ℝ) (f : Ω → Fin m → ℝ)
    (σ : Fin m → Equiv.Perm Ω) (hm : ∀ h, Monotone (D h))
    (hs : ∀ i h, D (σ i h) m = D h m ∧ D (σ i h) (m-1) = del h i ∧ w (σ i h) = f h i) :
    (m:ℝ) * ∑ h, hit d m (D h) (w h) = ∑ h, ∑ i, exposed d (D h m) (del h i) (f h i) := by sorry

theorem dropLaw (l : Bool) (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    loss l a b ≤ 2 ∧
    (1 ≤ loss l a b ↔ (a ≥ 4 ∨ b ≥ 4)) ∧
    (2 ≤ loss l a b ↔ if l then a ≥ 5 else a ≥ 4 ∧ b ≥ 4) := by sorry

theorem meanCount {Ω A B : Type} [Fintype Ω] (p : Ω → ℝ)
    (a : Finset A) (b : Finset B) (x : Ω → A → ℝ) (y : Ω → B → ℝ)
    (u v : ℝ) (hx : ∀ i ∈ a, ∑ h, p h * x h i = u)
    (hy : ∀ i ∈ b, ∑ h, p h * y h i = v) :
    ∑ h, p h * ((∑ i ∈ a, x h i) + ∑ i ∈ b, y h i) = a.card * u + b.card * v := by sorry

theorem splitPath (n : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ i ∈ range (n+1), markedSum F i =
      ∑ a ∈ range (n+1), ∑ b ∈ range (n+1-a), F a b := by sorry

theorem crossingLaw {Ω K E : Type} [Fintype Ω] [Fintype K] (m d : ℕ) (D : Ω → ℕ → ℕ)
    (del : Ω → Fin m → ℕ) (w : Ω → ℝ) (f : Ω → Fin m → ℝ)
    (σ : Fin m → Equiv.Perm Ω) (hm : ∀ h, Monotone (D h))
    (hs : ∀ i h, D (σ i h) m = D h m ∧ D (σ i h) (m-1) = del h i ∧ w (σ i h) = f h i)
    (eligible : K → Finset E) (F : Ω → K → E → ℝ) (p : K → ℝ) (Z : ℝ)
    (hf : ∀ h, (∑ i, exposed d (D h m) (del h i) (f h i)) =
      ∑ k, ∑ e ∈ eligible k, F h k e)
    (hz : ∀ k, ∀ e ∈ eligible k, ∑ h, F h k e = p k * Z) :
    (m:ℝ) * ∑ h, hit d m (D h) (w h) = (∑ k, p k * (eligible k).card) * Z := by sorry

theorem shift (u : ℕ → ℝ) (C : ℕ → ℕ → ℕ → ℝ)
    (hu : Tendsto u atTop (𝓝 0)) (hc : ∀ k, Tendsto (fun n => C n 0 k) atTop (𝓝 1))
    (hs : ∀ n i k, C n (i+1) k = C n i k - u n * C n i (k+1)) (i k : ℕ) :
    Tendsto (fun n => C n i k) atTop (𝓝 1) := by sorry

theorem localLimit (h : ℕ) (c t : ℝ) (ht : 0 < t)
    (m x b f g : ℕ → ℝ) (hm : Tendsto m atTop (𝓝 (1/2)))
    (hx : Tendsto x atTop (𝓝 t)) (hb : Tendsto b atTop (𝓝 (4*h)))
    (hf : Tendsto f atTop (𝓝 c)) (hg : Tendsto g atTop (𝓝 1)) :
    Tendsto (fun n => f n * b n * g n / (2 * x n * m n)) atTop (𝓝 (4*h*c/t)) := by sorry

theorem exhaust {I : Type} [Fintype I] (p q : I → ℝ) (s : Finset I)
    (e d : ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hu : ∑ i, p i ≤ 1) (hv : ∑ i, q i ≤ 1)
    (he : ∑ i ∈ s, |p i - q i| ≤ e) (hd : 1-d ≤ ∑ i ∈ s, q i) :
    ∑ i, |p i - q i| ≤ 2*(e+d) := by sorry

theorem ratio (j : ℕ) (hj : 0 < j) (a : ℝ) (ha : 0 < a)
    (b c r : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 (4*j)))
    (hc : Tendsto c atTop (𝓝 (8*j*((j:ℝ)-1)/6))) (hr : Tendsto r atTop (𝓝 a)) :
    Tendsto (fun n => c n / (b n * r n)) atTop (𝓝 (((j:ℝ)-1)/(3*a))) := by sorry

theorem reciprocal (p : ℕ → ℝ) (C : ℝ) (K : ℕ) (hC : 0 ≤ C)
    (hp : ∀ k ≤ K, ∑ i ∈ range k, p (i+1) ≤ C*k^2) :
    ∑ i ∈ range K, p (i+1) / (i+1:ℝ) ≤ 2*C*K := by sorry

theorem moments (u : ℝ) (C : ℕ → ℕ → ℕ → ℝ) (μ : ℕ → ℝ)
    (hμ : Tendsto μ atTop (𝓝 0))
    (hc : ∀ a k, Tendsto (fun n => μ n ^ k * C n a k) atTop (𝓝 1)) (b a k : ℕ) :
    Tendsto (fun n => μ n ^ (k+2*b) * derivatives u (C n) b a k)
      atTop (𝓝 (∏ i ∈ range b, (u+k+2*i))) := by sorry

theorem average {Ω I : Type} [Fintype Ω] [Fintype I] (p : Ω → ℝ)
    (y : Ω → I → ℝ) (a b : ℝ) (hd : ∀ i, ∑ h, p h * y h i * y h i = a)
    (ho : ∀ i j, i ≠ j → ∑ h, p h * y h i * y h j = b) :
    ∑ h, p h * (∑ i, y h i)^2 =
      (Fintype.card I:ℝ) * a + Fintype.card I * ((Fintype.card I:ℝ) - 1) * b := by sorry

theorem depth (q : ℝ) (hq : 0 ≤ q) (hu : q ≤ 1) (n : ℕ) :
    q ≤ arm q n ∧ arm q n ≤ 1 ∧ arm q n - q ≤ (2*(1-q)/(2-q))^n := by sorry

theorem survive (q : ℝ) (hq : 0 < q) (hu : q ≤ 1) :
    Tendsto (fun n => arm q n ^ 4) atTop (𝓝 (q^4)) := by sorry

theorem rectangle {Ω I : Type} [Fintype Ω] [Fintype I] (p : Ω → ℝ)
    (x y : Ω → I → ℕ) (a : I → ℕ)
    (hp : ∀ h, 0 ≤ p h) (hxy : ∀ h i, x h i ≤ y h i) :
    0 ≤ ∑ h, p h * (below (x h) a - below (y h) a) ∧
    (∑ h, p h * (below (x h) a - below (y h) a)) ≤
      ∑ i, ((∑ h, p h * cap (a i) (y h i)) - ∑ h, p h * cap (a i) (x h i)) := by sorry

end DeficiencyTimeChallenge
