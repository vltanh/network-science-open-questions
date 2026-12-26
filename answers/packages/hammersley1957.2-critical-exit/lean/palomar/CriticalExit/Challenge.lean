module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open Finset
namespace CriticalExit

noncomputable section
open scoped Classical

/-- Each physical bond has one open bit. The flag permits reverse traversal. -/
structure Bond (V : Type*) where
  tail : V
  head : V
  back : Bool

def Bond.allows {V : Type*} (e : Bond V) (u v : V) : Prop :=
  (e.tail = u ∧ e.head = v) ∨ (e.back = true ∧ e.tail = v ∧ e.head = u)

variable {V I : Type*}

/-- Walks may end outside the permitted set of starting points. -/
inductive Wet (g : I → Bond V) (o : Finset I) (B : Finset V) (x : V) : V → Prop
  | start : Wet g o B x x
  | step {u v : V} {i : I} (path : Wet g o B x u) (hu : u ∈ B) (hi : i ∈ o)
      (arc : (g i).allows u v) : Wet g o B x v

def core (g : I → Bond V) (o : Finset I) (B : Finset V) (x : V) : Finset V :=
  B.filter (Wet g o B x)

def spans (g : I → Bond V) (C : Finset V) (x : V) (o : Finset I) : Prop :=
  x ∈ C ∧ ∀ v ∈ C, Wet g o C x v

def crosses (e : Bond V) (C T : Finset V) : Prop :=
  ∃ u ∈ C, ∃ v ∈ T, v ∉ C ∧ e.allows u v

def cut (g : I → Bond V) (s : Finset I) (C T : Finset V) : Finset I :=
  s.filter (fun i => crosses (g i) C T)

/-- Probability mass and event probabilities on finite bond sets. -/
def mass (p : ℝ) (s o : Finset I) : ℝ := ∏ i ∈ s, if i ∈ o then p else 1-p

def prob (p : ℝ) (s : Finset I) (A : Finset I → Prop) : ℝ :=
  ∑ o ∈ s.powerset, if A o then mass p s o else 0

def closed (g : I → Bond V) (s : Finset I) (p : ℝ) (C T : Finset V) : ℝ :=
  if C ⊆ T then (1-p) ^ #(cut g s C T) else 0

def miss (g : I → Bond V) (s : Finset I) (p : ℝ) (B Y : Finset V) (x : V) : ℝ :=
  prob p s (fun o => ∀ y ∈ Y, ¬Wet g o B x y)

def exits (g : I → Bond V) (s : Finset I) (p : ℝ) (B Y : Finset V) (x : V) : ℝ :=
  ∑ y ∈ Y, prob p s (fun o => Wet g o B x y)

/-- A linear combination of columns depends only on finite cuts. -/
def price (K : Finset V → Finset V → ℝ) (B : Finset V)
    (a : Finset V → ℝ) (C : Finset V) : ℝ :=
  ∑ T ∈ B.powerset, K C T * a T

def bill (B : Finset V) (a : Finset V → ℝ) (x : V) : ℝ :=
  ∑ T ∈ B.powerset, if x ∈ T then a T else 0

def demand (K : Finset V → Finset V → ℝ) (B Y C : Finset V) : ℝ :=
  ∑ y ∈ Y, (K C B - K C (insert y B))

end
end CriticalExit

open Finset
open scoped Classical
namespace CriticalExit

open Filter
noncomputable section

/-- Finite outgoing lists include a two-way bond at both of its endpoints. -/
structure Medium (V I : Type*) where
  edge : I → Bond V
  outgoing : V → Finset I
  lists : ∀ x i, i ∈ outgoing x ↔ ∃ y, (edge i).allows x y

namespace Medium
variable {V I : Type*} (G : Medium V I)

def incident (B : Finset V) : Finset I := B.biUnion G.outgoing

def ball (x : V) : ℕ → Finset V
  | 0 => {x}
  | n+1 => let B := ball x n
           B ∪ (G.incident B).biUnion fun i => {(G.edge i).tail, (G.edge i).head}

def layer (x : V) (n : ℕ) : Finset V := G.ball x (n+1) \ G.ball x n

def K (p : ℝ) (x : V) (n : ℕ) : Finset V → Finset V → ℝ :=
  closed G.edge (G.incident (G.ball x n)) p

def stay (x : V) (p : ℝ) (n : ℕ) : ℝ :=
  miss G.edge (G.incident (G.ball x n)) p (G.ball x n) (G.layer x n) x

/-- The probability of a finite wet set is the supremum of the confinement
probabilities on the increasing balls. -/
def critical (x : V) : ℝ :=
  sSup {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ t : ℝ, t < 1 → ∃ n, t < G.stay x p n}

/-- Supremum over all sources at distance n + 1, including an infinite value. -/
def response (p : ℝ) (n : ℕ) : EReal :=
  ⨆ x : V, (exits G.edge (G.incident (G.ball x n)) p (G.ball x n) (G.layer x n) x : EReal)

def cutPoint (x : V) : ℝ :=
  sSup {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ t : ℝ, t < 1 → ∃ n a,
    t < bill (G.ball x n) a x ∧
    ∀ C ⊆ G.ball x n, price (G.K p x n) (G.ball x n) a C ≤
      G.K p x n C (G.ball x n ∪ G.layer x n)}

/-- A common radius for the upper test and a possibly varying root for the lower test. -/
def passes (p : ℝ) : Prop :=
  (∀ t : ℝ, 1 < t → ∀ N : ℕ, ∃ n ≥ N, ∀ x, ∃ a, bill (G.ball x n) a x ≤ t ∧
    ∀ C ⊆ G.ball x n, demand (G.K p x n) (G.ball x n) (G.layer x n) C ≤
      price (G.K p x n) (G.ball x n) a C) ∧
  (∀ t : ℝ, t < 1 → ∃ N : ℕ, ∀ n ≥ N, ∃ x a, t < bill (G.ball x n) a x ∧
    ∀ C ⊆ G.ball x n, price (G.K p x n) (G.ball x n) a C ≤
      demand (G.K p x n) (G.ball x n) (G.layer x n) C)

end Medium
end
end CriticalExit

open Finset
open scoped Classical
namespace CriticalExit

noncomputable section
variable {V I : Type*}

def avg (p : ℝ) (s : Finset I) (f : Finset I → ℝ) := ∑ o ∈ s.powerset, mass p s o * f o

/-- Use the first configuration on D and the second on the remaining bonds. -/
def splice (D a b : Finset I) := (a ∩ D) ∪ (b \ D)

/-- The wet set in U from seed set S. -/
def reach (g : I → Bond V) (o : Finset I) (U S : Finset V) :=
  U.filter fun y => ∃ x ∈ S, Wet g o U x y

def touches (g : I → Bond V) (s : Finset I) (C : Finset V) :=
  s.filter fun i => (g i).tail ∈ C ∨ (g i).head ∈ C

namespace Medium

variable (G : Medium V I)

def swept (n : ℕ) (U : Finset V) (x : V) (o : Finset I) :=
  core G.edge o (G.ball x n ∩ U) x

def fresh (n : ℕ) (U : Finset V) (x : V) (o : Finset I) :=
  (G.layer x n ∩ U).filter (Wet G.edge o (G.ball x n ∩ U) x)

def area (n : ℕ) (U S : Finset V) :=
  (S.biUnion fun x => G.ball x n) ∩ U

def count (n : ℕ) (x : V) (o : Finset I) :=
  #((G.layer x n).filter (Wet G.edge o (G.ball x n) x))

end Medium
end
end CriticalExit

open Finset Filter CriticalExit
open scoped Classical
namespace CriticalExitChallenge

theorem column_cost {V I : Type*} {B T : Finset V}
    (g : I → Bond V) (s : Finset I) (p : ℝ) (x : V) (hT : T ⊆ B) :
    (∑ C ∈ B.powerset, closed g s p C T * prob p s (spans g C x)) =
      if x ∈ T then 1 else 0 := by sorry

theorem exit_formula {V I : Type*} {B Y : Finset V} {x : V}
    (g : I → Bond V) (s : Finset I) (p : ℝ) (hx : x ∈ B)
    (hd : Disjoint B Y) :
    exits g s p B Y x = ∑ C ∈ B.powerset,
      demand (closed g s p) B Y C * prob p s (spans g C x) := by sorry

theorem miss_formula {V I : Type*} {B Y : Finset V} {x : V}
    (g : I → Bond V) (s : Finset I) (p : ℝ) (hx : x ∈ B)
    (hd : Disjoint B Y) :
    miss g s p B Y x = ∑ C ∈ B.powerset, closed g s p C (B ∪ Y) * prob p s (spans g C x) := by sorry

theorem exact_cost {V I : Type*}
    (g : I → Bond V) (s : Finset I) (p : ℝ) (B : Finset V) (f : Finset V → ℝ) :
    ∃ a : Finset V → ℝ, (∀ C ⊆ B, price (closed g s p) B a C = f C) ∧
      ∀ x : V, bill B a x = ∑ C ∈ B.powerset, f C * prob p s (spans g C x) := by sorry

theorem majorant {V I : Type*} {B Y : Finset V} {x : V} {p t : ℝ}
    (g : I → Bond V) (s : Finset I) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ B) (hd : Disjoint B Y) :
    exits g s p B Y x ≤ t ↔ ∃ a : Finset V → ℝ, bill B a x ≤ t ∧
      ∀ C ⊆ B, demand (closed g s p) B Y C ≤ price (closed g s p) B a C := by sorry

theorem minorant {V I : Type*} {B Y : Finset V} {x : V} {p t : ℝ}
    (g : I → Bond V) (s : Finset I) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ B) (hd : Disjoint B Y) :
    t < exits g s p B Y x ↔ ∃ a : Finset V → ℝ, t < bill B a x ∧
      ∀ C ⊆ B, price (closed g s p) B a C ≤ demand (closed g s p) B Y C := by sorry

theorem confined {V I : Type*} {B Y : Finset V} {x : V} {p t : ℝ}
    (g : I → Bond V) (s : Finset I) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ B) (hd : Disjoint B Y) :
    t < miss g s p B Y x ↔ ∃ a : Finset V → ℝ, t < bill B a x ∧
      ∀ C ⊆ B, price (closed g s p) B a C ≤ closed g s p C (B ∪ Y) := by sorry

theorem cut_point {V I : Type*} (G : Medium V I) (x : V)
    : G.cutPoint x = G.critical x := by sorry

theorem criterion {V I : Type*} (G : Medium V I) (x : V)
    : liminf (G.response (G.critical x)) atTop = 1 ↔ G.passes (G.cutPoint x) := by sorry

theorem layer_bound {V I : Type*} (G : Medium V I)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (x : V) (n : ℕ) :
    #(G.layer x n) * p^(n+1) ≤
      exits G.edge (G.incident (G.ball x n)) p (G.ball x n) (G.layer x n) x := by sorry

theorem area_cost {V I : Type*} (G : Medium V I) {x : V} {n M : ℕ}
    {S U C Y : Finset V} (cap : ∀ u, #(G.layer u n) ≤ M)
    (hx : x ∈ S) (hc : C ⊆ G.ball x n ∩ U) (hy : Y ⊆ G.layer x n) :
    #C + #(G.area n (U \ C) ((S \ C) ∪ Y)) ≤
      #(G.area n U S) + ((n+1) * M) * #Y := by sorry

theorem refresh {I : Type*}
    (p : ℝ) (s : Finset I) (D : Finset I → Finset I)
    (stable : ∀ a ⊆ s, ∀ b ⊆ s, D (splice (D a) a b) = D a) (f : Finset I → ℝ) :
    avg p s f = avg p s (fun a => avg p s (fun b => f (splice (D a) a b))) := by sorry

theorem last_visit {V I : Type*} (G : Medium V I) {a b s : Finset I}
    (ha : a ⊆ s) (hb : b ⊆ s) (x : V) (U : Finset V) (n : ℕ) (S : Finset V) :
    let C := G.swept n U x a
    let Y := G.fresh n U x a
    let o := splice (touches G.edge s C) a b
    reach G.edge o U S ⊆ C ∪ reach G.edge b (U \ C) ((S \ C) ∪ Y) := by sorry

theorem moment {V I : Type*} (G : Medium V I) {p a w : ℝ} {n M : ℕ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (ha : 1 ≤ a) (hw : 1 ≤ w)
    (cap : ∀ u, #(G.layer u n) ≤ M)
    (localBound : ∀ s : Finset I, ∀ U : Finset V, ∀ x,
      avg p s (fun o => (w*a^((n+1)*M))^#(G.fresh n U x o)) ≤ w)
    (s : Finset I) (U S : Finset V) (hs : S ⊆ U) :
    avg p s (fun o => a ^ #(reach G.edge o U S)) ≤ a ^ #(G.area n U S) * w ^ #S := by sorry

theorem span_witness {V I : Type*} (G : Medium V I) {x : V}
    (o : Finset I) {U : Finset V} (hx : x ∈ U) :
    ∃ t ⊆ o, #t + 1 ≤ #(core G.edge o U x) ∧
      core G.edge o U x ⊆ G.ball x (#(core G.edge o U x) - 1) ∧
      core G.edge o U x ⊆ core G.edge t U x := by sorry

theorem thin {I : Type*}
    (s : Finset I) (p q : ℝ) (f : Finset I → ℝ) :
    avg p s (fun a => avg q s (fun b => f (a ∩ b))) = avg (p*q) s f := by sorry

theorem compare {V I : Type*} (G : Medium V I) {p q a w : ℝ} {M n : ℕ} {x : V} {U : Finset V}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (ha : 1 ≤ a) (hw : 1 ≤ w)
    (cap : ∀ u, #(G.layer u n) ≤ M)
    (localBound : ∀ s : Finset I, ∀ U : Finset V, ∀ x,
      avg (p*q) s (fun o => (w*a^((n+1)*M))^#(G.fresh n U x o)) ≤ w)
    (s : Finset I) (hx : x ∈ U) :
    avg p s (fun o => (a*q)^#(core G.edge o U x)) ≤ a^#(G.ball x n) * w := by sorry

theorem escape_bound {V I : Type*} (G : Medium V I) {p a : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (ha : 1 ≤ a) (x : V) (n : ℕ) :
    a^(n+1)*(1-G.stay x p n) ≤
      avg p (G.incident (G.ball x n)) (fun o => a^#(core G.edge o (G.ball x (n+1)) x)) := by sorry

theorem secant {b : ℝ} {M : ℕ}
    (hb : 1 ≤ b) (hM : 0 < M) {k : ℕ} (hk : k ≤ M) :
    b^k ≤ 1+((b^M-1)/M)*k := by sorry

theorem response_bound {V I : Type*} (G : Medium V I) {p a b f : ℝ} {n M : ℕ}
    (h0 : 0 < p) (h1 : p ≤ 1) (hf : G.response p n ≤ f)
    (cap : ∀ u, #(G.layer u n) ≤ M)
    {d : ℝ} (hd : 0 ≤ d) (line : ∀ k : ℕ, k ≤ M → b^k ≤ 1+d*k)
    (ha : 1 ≤ a) (hw : 1 ≤ 1+d*f) (budget : (1+d*f)*a^((n+1)*M) ≤ b)
    (r : ℝ) (hr : p ≤ r) (hr1 : r ≤ 1) (hra : r < a*p) (x : V) :
    r ≤ G.critical x := by sorry

theorem room {V I : Type*} (G : Medium V I) {p : ℝ} {n : ℕ}
    (hp : 0 < p) (hp1 : p < 1) (hf : G.response p n < 1) (x : V) :
    p < G.critical x := by sorry

theorem at_threshold {V I : Type*} (G : Medium V I)
    (x : V) (hp : 0 < G.critical x)
    (infinite : ∀ n, (G.layer x n).Nonempty) (n : ℕ) :
    1 ≤ G.response (G.critical x) n := by sorry

theorem zero_response {V I : Type*} (G : Medium V I)
    (x : V) (n : ℕ) : G.response 0 n = 0 := by sorry

theorem exit_test {V I : Type*} (G : Medium V I)
    (x : V) (infinite : ∀ n, (G.layer x n).Nonempty) :
    liminf (G.response (G.critical x)) atTop = 1 ↔
      0 < G.cutPoint x ∧ ∀ t : ℝ, 1 < t → ∀ N : ℕ, ∃ n ≥ N, ∀ y, ∃ a,
        bill (G.ball y n) a y ≤ t ∧ ∀ C ⊆ G.ball y n,
        demand (G.K (G.cutPoint x) y n) (G.ball y n) (G.layer y n) C ≤
          price (G.K (G.cutPoint x) y n) (G.ball y n) a C := by sorry

theorem layers_nonempty {V I : Type*} (G : Medium V I)
    (hf : ∀ U : Finset V, U.Nonempty →
    ∃ u ∈ U, ∃ v ∉ U, ∃ i, (G.edge i).allows u v) (x : V) (n : ℕ) :
    (G.layer x n).Nonempty := by sorry

theorem gate_sufficient {V I : Type*} (G : Medium V I) {n : ℕ}
    (x : V) (hp : 0 < G.critical x)
    (infinite : ∀ n, (G.layer x n).Nonempty) (one : ∀ v, #(G.layer v n) ≤ 1) :
    liminf (G.response (G.critical x)) atTop = 1 := by sorry

theorem endpoint {V I : Type*} (G : Medium V I)
    (x : V) (hp : G.critical x = 1)
    (infinite : ∀ n, (G.layer x n).Nonempty) :
    liminf (G.response (G.critical x)) atTop = 1 ↔ ∃ n, ∀ v, #(G.layer v n) ≤ 1 := by sorry

theorem last_exit_loss {V : Type*} (M : ℝ) (X : Finset V) {A B : Finset V} (hb : B ⊆ A) :
    M * #X - (if B.Nonempty then 1 else 0) =
      (M * #X - #A) + (#(A \ B) : ℝ) + ((#B : ℝ) - if B.Nonempty then 1 else 0) := by sorry

theorem influence_gap {M f p q t a b : ℝ} (hm : 0 < M) (hp : 0 ≤ p)
    (loss : t + p * a ≤ M) (fromC : q * M ≤ a)
    (budget : M ≤ t * f) (hf : 0 ≤ f) (frac : b ≤ p*q) :
    1 ≤ (1-b)*f := by sorry

theorem degree_cap {V I : Type*} (G : Medium V I) {x : V} {n M : ℕ}
    (symm : ∀ (i : I) (u v : V), (G.edge i).allows u v →
    ∃ j, (G.edge j).allows v u) (infinite : ∀ k, (G.layer x k).Nonempty)
    (cap : ∀ u, #(G.layer u n) ≤ M) : #(G.layer x 0) ≤ 3*M := by sorry

theorem uniform_decay {V : Type*}
    {A : V → ℕ → ℝ}
    (bound : ∀ v, A v 0 ≤ 1) (mono : ∀ v, Antitone (A v))
    (loss : ∀ t : ℝ, 0 < t → ∃ d : ℝ, 0 < d ∧ ∀ n : ℕ, ∃ m ≥ n, ∀ v,
      t ≤ A v m → A v m + d ≤ A v n) :
    ∀ t : ℝ, 0 < t → ∃ n, ∀ v, A v n < t := by sorry

theorem continuation {A : Type*} (s : Finset A) {w P H : A → ℝ} {h : ℝ}
    (hp : 0 < h) (hH : ∀ y ∈ s, 0 < H y) (hP : ∀ y ∈ s, 0 ≤ P y)
    (hn : ∑ y ∈ s, P y = 1) (hw : ∀ y ∈ s, P y * h ≤ w y * H y) :
    1 + Real.log h - ∑ y ∈ s, P y * Real.log (H y) ≤ ∑ y ∈ s, w y := by sorry

theorem simple_tree {D S : ℕ → ℕ → ℝ} {H : ℕ → ℝ} {p M : ℝ}
    (hp : 0 ≤ p) (hd : ∀ i, D 0 i = 1)
    (bound : ∀ k, ∃ b, ∀ i, D k i ∈ Set.Icc (0 : ℝ) b ∧ S k i ∈ Set.Icc (0 : ℝ) b)
    (base : ∀ i, S 1 (i+1) = D 1 (i+1) + p)
    (step : ∀ k i, S (k+2) (i+1) + p^2 * D k (i+1) = D (k+2) (i+1) + p * S (k+1) i)
    (neg : ∀ i, H i ≤ 0) (h : ∀ k i, 1 + H i - H (i+k) ≤ D k i)
    (k : ℕ) (top : ∀ i, S (k+1) i ≤ M) : 1 + p ≤ M := by sorry

theorem truncate {A B : Type*} (s : Finset A) (t : Finset B) (f : A → B)
    (w : A → ℝ) (u : B → ℝ) {c : ℝ} (into : ∀ i ∈ s, f i ∈ t)
    (fibres : ∀ j ∈ t, c * (∑ i ∈ s with f i = j, w i) ≤ u j) :
    c * ∑ i ∈ s, w i ≤ ∑ j ∈ t, u j := by sorry

theorem bundle_tree {D S : ℕ → ℕ → ℝ} {H : ℕ → ℝ} {c b M : ℝ} {n L : ℕ}
    (hc : 0 ≤ c) (hcb : c*b ≤ 1) (neg : ∀ i, H i ≤ 0)
    (h : ∀ k i, 1 + H i - H (i+k) ≤ D k i)
    (shift : ∀ i, D n (i+L) + c * (D (n+L) i - b * D n (i+L)) ≤ S n (i+L))
    (top : ∀ i, S n i ≤ M) : 1 + c*(1-b) ≤ M := by sorry

theorem separate {V W : Type*} (s : Finset V) (F : V → Finset W) :
    ∃ t ⊆ s, (∀ u ∈ t, ∀ v ∈ t, u ≠ v → Disjoint (F u) (F v)) ∧
      (∀ x ∈ s, x ∉ t → ∃ y ∈ t, ¬ Disjoint (F x) (F y)) := by sorry

theorem collision_count {V : Type*} {Y Z : Finset V} (dep : ∀ y ∈ Y, y ∉ Z →
    ∃ z ∈ Y, z ∈ Z) :
    (#(Y \ Z) : ℝ) + (if Y.Nonempty then 1 else 0) ≤ #Y := by sorry

theorem graded_gap {M U D a b k f : ℝ} (hm : 0 < M) (ha : 0 < a)
    (hb : 0 < b) (hk : 0 < k)
    (mass : 1 ≤ k * (U+D))
    (overlap : a * U * M ≤ (f-1)*M)
    (pattern : b * D * M ≤ (f-1)*M) :
    1 + a*b/(k*(a+b)) ≤ f := by sorry

theorem rigidity {J : Type*} [Fintype J] {W : J → J → ℝ} {H : J → ℝ} {Z : ℕ → J → ℝ}
    (hw : ∀ i j, 0 ≤ W i j)
    (strong : ∀ i j, Relation.ReflTransGen (fun x y => 0 < W y x) i j)
    (pos : ∀ i, 0 < H i) (init : ∀ i, Z 0 i = H i)
    (rec : ∀ n i, Z (n+1) i = ∑ j, W i j * Z n j)
    (sub : ∀ i, H i ≤ ∑ j, W i j * H j)
    (bound : ∃ b : ℝ, ∀ n : ℕ, ∃ m ≥ n, ∀ i, Z m i ≤ b)
    (u : J) : H u = ∑ j, W u j * H j := by sorry

theorem phase_row {J : Type*} [Fintype J] {W : J → J → ℝ}
    {K : Type*} (color : J → K) (next : K → K) (h : K → ℝ)
    (e : ∀ i j, W i j ≠ 0 → color j = next (color i))
    (eqn : ∀ i, h (color i) = ∑ j, W i j * h (color j)) (i : J) :
    (∑ j, W i j) * h (next (color i)) = h (color i) := by sorry

theorem periodic_layers {J : Type*} [Fintype J] {W : J → J → ℝ} {Z : ℕ → J → ℝ}
    {K : Type*} (color : J → K) (next : K → K) (h : K → ℝ)
    (e : ∀ i j, W i j ≠ 0 → color j = next (color i))
    (eqn : ∀ i, h (color i) = ∑ j, W i j * h (color j))
    (init : ∀ i, Z 0 i = 1) (rec : ∀ n i, Z (n+1) i = ∑ j, W i j * Z n j)
    (n : ℕ) (i : J) : Z n i * h (next^[n] (color i)) = h (color i) := by sorry

end CriticalExitChallenge
