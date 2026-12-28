module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-!
# Conductance and edge orbits

The finite statements cover invariant loads, cut bounds, walks of
prescribed length, orbit types detected by walk counts, parameters
for a prescribed proportion and spectral estimates for a cut.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace OrbitCuts

def mass {X : Type} (p : X → ℝ) (S : Finset X) : ℝ := ∑ x ∈ S, p x

def separated {X : Type} (S : Finset X) (x y : X) : Prop :=
  (x ∈ S ∧ y ∉ S) ∨ (y ∈ S ∧ x ∉ S)

/-- Expected edge use for two independent endpoints of law p. -/
def load {X E : Type} [Fintype X] (p : X → ℝ) (R : X → X → E → ℝ) (e : E) : ℝ :=
  ∑ x, ∑ y, p x * p y * R x y e

def orbit {E I : Type} [Fintype E] (o : E → I) (e : E) : Finset E :=
  univ.filter fun f => o f = o e

def conductance {X E : Type} [Fintype E] (p : X → ℝ) (S : Finset X) (T : Finset E) : ℝ :=
  T.card / (2 * (Fintype.card E : ℝ) * mass p S)

/-- A walk of prescribed length in a relation. -/
inductive Steps {X : Type} (R : X → X → Prop) : ℕ → X → X → Prop
  | nil (x : X) : Steps R 0 x x
  | cons {n : ℕ} {x y z : X} (h : R x y) (w : Steps R n y z) : Steps R (n+1) x z

def hd {J A : Type} [Fintype J] (x y : J → A) : ℕ :=
  (univ.filter fun i => x i ≠ y i).card

def rich (A : Type) : Prop :=
  ∀ x y : A, ∃ z, z ≠ x ∧ z ≠ y

def combined {J A B C : Type} [Fintype J] (V : (J → B) × C → (J → B) × C → Prop)
    (x y : (J → A) × (J → B) × C) : Prop :=
  (hd x.1 y.1 = 1 ∧ hd x.2.1 y.2.1 = 1) ∨ (x.1 = y.1 ∧ V x.2 y.2)

/-- Walk counts under Cartesian product. -/
def weave (a b : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range (n+1), n.choose i * a i * b (n-i)

def horizontal (D q r N : ℕ) : ℕ := D^2 * (q-1) * (r-1) * N

def vertical (D r b : ℕ) : ℕ := 2*b*(r-1)^D

def upper (a q : ℝ) : ℝ := a * (q+1) / (2*(q-1))

end OrbitCuts

open OrbitCuts

namespace OrbitCutsChallenge

theorem invariant {X E : Type} [Fintype X] (p : X → ℝ) (R : X → X → E → ℝ)
    (e f : E) (σ : Equiv.Perm X) (hp : ∀ x, p (σ x) = p x)
    (hs : ∀ x y, R (σ x) (σ y) f = R x y e) : load p R e = load p R f := by sorry

theorem orbitBound {X E I : Type} [Fintype X] [Fintype E] [Nonempty E]
    (p : X → ℝ) (R : X → X → E → ℝ) (o : E → I)
    (S : Finset X) (T : Finset E) (L : ℝ)
    (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1)
    (hs : 0 < mass p S) (hh : mass p S ≤ 1/2) (hl : 0 < L)
    (hc : ∀ x y, (if separated S x y then (1:ℝ) else 0) ≤ ∑ e ∈ T, R x y e)
    (he : ∀ e f, o e = o f → load p R e = load p R f)
    (hb : ∀ e, (Fintype.card E:ℝ) * (∑ f ∈ orbit o e, load p R f) ≤
      L * (orbit o e).card) :
    (1 - mass p S) / L ≤ conductance p S T ∧ 1 / (2*L) ≤ conductance p S T := by sorry

theorem shareBound {X E I : Type} [Fintype X] [Fintype E] [Nonempty E]
    (p : X → ℝ) (R : X → X → E → ℝ) (o : E → I)
    (S : Finset X) (T : Finset E) (D a : ℝ)
    (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1)
    (hs : 0 < mass p S) (hh : mass p S ≤ 1/2) (hd : 0 < D) (ha : 0 < a)
    (hc : ∀ x y, (if separated S x y then (1:ℝ) else 0) ≤ ∑ e ∈ T, R x y e)
    (hr : ∀ x y e, 0 ≤ R x y e) (hD : ∀ x y, ∑ e, R x y e ≤ D)
    (he : ∀ e f, o e = o f → ∃ σ : Equiv.Perm X, (∀ x, p (σ x) = p x) ∧
      ∀ x y, R (σ x) (σ y) f = R x y e)
    (hb : ∀ e, a * Fintype.card E ≤ (orbit o e).card) :
    a / (2*D) ≤ conductance p S T := by sorry

theorem hamming {J A : Type} [Fintype J] [Nonempty J]
    (ha : rich A) (x y : J → A) (n : ℕ) (hn : 2 ≤ n) (hl : hd x y ≤ n) :
    Steps (fun u v => hd u v = 1) n x y := by sorry

theorem diameter {J A B C : Type} [Fintype J] [Nonempty A] [Nonempty B] [Nonempty C]
    (V : (J → B) × C → (J → B) × C → Prop) (ha : rich A) (hb : rich B)
    (hj : 2 ≤ Fintype.card J) :
    (∀ x y : (J → A) × (J → B) × C, Steps (combined V) (Fintype.card J) x y) ∧
      ∃ x y : (J → A) × (J → B) × C, ∀ n, Steps (combined V) n x y → Fintype.card J ≤ n := by sorry

theorem oddWalk (l n : ℕ) (s w : ℤ) (ho : n % 2 = 1)
    (hs : s % 2 = (n:ℤ) % 2) (hb : -(n:ℤ) ≤ s ∧ s ≤ n)
    (hw : s = w*l) : l ≤ n := by sorry

theorem cancel (a b c : ℕ → ℕ) (hc : c 0 = 1)
    (he : weave a c = weave b c) : a = b := by sorry

theorem separate (a b u v c : ℕ → ℕ) (n : ℕ) (hn : n % 2 = 0)
    (ha : 0 < a n) (hb : b 0 = 1) (hc : c 0 = 1)
    (hu : ∀ k ≤ n, k % 2 = 0 → u k = 0)
    (hv : ∀ k ≤ n, k % 2 = 1 → v k = 0) :
    weave (weave a b) c ≠ weave (weave u v) c := by sorry

theorem parameters (D b N : ℕ) (hd : 2 ≤ D) (hb : 0 < b) (hn : 0 < N)
    (a ε : ℝ) (ha : 0 < a) (he : 0 < ε) :
    ∃ q r : ℕ, 3 ≤ q ∧ 3 ≤ r ∧
      horizontal D q r N = vertical D r b ∧
      2*D*(q-1)*N < (q-2)*(r-2)*N ∧
      upper a q < a/2 + ε := by sorry

theorem halfCut (D q r N b B t : ℝ) (hd : 0 < D) (hq : 1 < q) (hr : 1 < r)
    (hn : 0 < N) (hb : 0 < b) (hB : 0 < B) (ht : 0 < t)
    (he : D^2 * (q-1) * (r-1) * N = 2*b*t) :
    D * ((q+1)/2 * D * (r-1) * N) / (2*B*t) = upper (b/B) q := by sorry

theorem rigid (n k v c : ℝ) (hn : 8 ≤ n) (hk : 0 < k) (hs : 2*k ≤ n)
    (hv : k*(n-4) ≤ v) (hc : v - k*(k-1) ≤ c) :
    1/4 ≤ c/v := by sorry

theorem copies (D q b N : ℕ) (hd : 2 ≤ D) (hq : 4 ≤ q) (hb : 0 < b) (hn : 5 ≤ N) :
    ∃ c r : ℕ, 0 < c ∧ 4 ≤ r ∧
      horizontal D q r (c*N) = vertical D r b ∧
      2*D*(q-1)*(c*N) < (q-2)*(r-2)*(c*N) := by sorry

theorem mode (D q r a h v : ℝ) (hd : 2 ≤ D) (hq : 4 ≤ q) (hr : 4 ≤ r)
    (ha : 0 ≤ a) (hb : a ≤ 1/2) (hh : h ≤ 1) (hv : v ≤ 1)
    (hm : v ≤ 1/(r-1) ∨ h = 0 ∨ h ≤ 1-q/(D*(q-1))) :
    a*h+(1-a)*v ≤ 1-a*q/(D*(q-1)) := by sorry

theorem indicator {X I : Type} [Fintype X] [Fintype I]
    (p : X → ℝ) (P : X → X → ℝ) (S : Finset X) (u : I → X → ℝ) (w c : I → ℝ) (g : ℝ)
    (hs : 0 < mass p S) (ht : mass p S ≤ 1/2) (hg : 0 ≤ g)
    (hp : ∀ x, ∑ y, P x y = 1)
    (hu : ∀ x, (if x ∈ S then (1:ℝ) else 0) = mass p S + ∑ i, c i * u i x)
    (hc : ∀ i, ∑ x ∈ S, p x * u i x = c i)
    (he : ∀ i x, ∑ y, P x y * u i y = w i * u i x)
    (hb : ∀ i, w i ≤ 1-g) :
    g/2 ≤ (∑ x ∈ S, p x * ∑ y ∈ Sᶜ, P x y) / mass p S := by sorry

end OrbitCutsChallenge
