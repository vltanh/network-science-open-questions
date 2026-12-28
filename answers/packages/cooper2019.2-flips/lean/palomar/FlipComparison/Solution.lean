module

public import FlipComparison.Main

public section
open Finset
open scoped Classical
open FlipComparison

namespace FlipComparisonChallenge

theorem weighted {I : Type} [Fintype I] (D E U : I → ℝ) (s d t a : ℝ)
    (hd : 0 < d) (ht : 0 < t) (hs : t ≤ |s|) (ha : 0 ≤ a)
    (hb : 2*a ≤ t) (hc : 64*a*d ≤ t^2)
    (hD : ∀ i, 0 ≤ D i) (hE : ∀ i, 0 ≤ E i) (hU : ∀ i, 0 ≤ U i)
    (h : ∀ i, (s-D i)^2 * E i ≤ 2*D i*U i)
    (hu : ∑ i, U i = 2*d * ∑ i, E i) :
    3*a * (∑ i, E i) ≤ 4 * ∑ i, D i * E i := by
  exact FlipComparison.weighted D E U s d t a hd ht hs ha hb hc hD hE hU h hu

theorem decay (p : ℕ → ℝ) (g B : ℝ) (hg : 0 < g) (hg' : g ≤ 1) (hb : 0 ≤ B)
    (h : ∀ t, p (t+1) ≤ (1-g)*p t + B) (t : ℕ) :
    p t ≤ (1-g)^t * p 0 + B / g := by
  exact FlipComparison.decay p g B hg hg' hb h t

theorem codegree {I : Type} [Fintype I] (u v r s : I → ℝ)
    (a c e t d k b y : ℝ) (hd : 0 ≤ d) (hk : 0 ≤ k) (hc : c ≤ d)
    (ha : 0 ≤ a) (hu : ∀ i, |u i| ≤ 1) (hv : ∀ i, |v i| ≤ 1)
    (hr : ∑ i, |r i| ≤ b) (hs : ∑ i, |s i| ≤ b)
    (hy : y ≤ k * (t - (d-1)*c - d*a) + correction r u + correction s v)
    (ht : t ≤ e) : y ≤ k * (e - d*c + d) + 2*b := by
  exact FlipComparison.codegree u v r s a c e t d k b y hd hk hc ha hu hv hr hs hy ht

theorem colors {I : Type} [Fintype I] (p z : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hb : ∀ i, p i ≤ 3/8) (hs : ∑ i, p i = 1) :
    (∑ i, ∑ j, p i * p j * (z i - z j)^2) ≤
      (16/5 : ℝ) * ∑ i, p i * (1-p i) * z i ^ 2 := by
  exact FlipComparison.colors p z hp hb hs

theorem increments {X I : Type} [Fintype X] [Fintype I] (p : X → ℝ)
    (b r : X → I → ℝ) (V : ℝ) (hp : ∀ x, 0 ≤ p x)
    (h : (∑ x, p x * combined (b x)^2) ≤ 8/5 * ∑ x, p x * sumSquares (b x))
    (hr : ∀ x, combined (r x) ^ 2 ≤ 3 * sumSquares (r x))
    (hb : ∑ x, p x * sumSquares (b x) ≤ V) (he : ∑ x, p x * sumSquares (r x) ≤ V/300) :
    (∑ x, p x * (combined (b x) + combined (r x))^2) ≤ 19/10 * V := by
  exact FlipComparison.increments p b r V hp h hr hb he

theorem restrictCell {I : Type} [Fintype I] (b : I → Prop)
    (x y z : I → ℝ) (V : ℝ)
    (hx : selected b x ≤ selected b (fun i => y i + z i))
    (hz : selected b z ≤ V/24) :
    selected b x ≤ 2 * selected b y + V/12 := by
  exact FlipComparison.restrictCell b x y z V hx hz

theorem absorb {I : Type} [Fintype I] (b : I → Prop) (x y z : I → ℝ)
    (G V : ℝ) (h : V ≤ sumSquares x) (hg : 0 ≤ G)
    (hx : selected b x ≤ selected b (fun i => y i + z i))
    (hz : selected b z ≤ V/24)
    (hy : selected b y ≤ 2*G) (hc : sumSquares x - selected b x ≤ G) :
    sumSquares x ≤ 6 * G := by
  exact FlipComparison.absorb b x y z G V h hg hx hz hy hc

theorem boost {I : Type} [Fintype I] (p : I → ℝ) (H D R L c : ℝ)
    (hh : 0 < H) (hd : R ≤ D) (hr : c*H ≤ R) (hl : R ≤ L)
    (h : H^2 = H + D + ∑ i, p i) (a : ℝ) (hp : a * H ≤ ∑ i, p i)
    (hc : 0 ≤ c) :
    1 + c + a ≤ H ∧ c * (1 + c + a) ≤ L := by
  exact FlipComparison.boost p H D R L c hh hd hr hl h a hp hc

theorem line {E V : Type} [Fintype E] [Fintype V] (a : Arcs E V)
    (g : V → ℝ) (c m d t : ℝ) (hm : 0 < m) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hg : ∀ e, (∑ j ∈ over a.tail (a.tail e), (a.val j - g (a.tail e))) = 0)
    (hlo : ∀ e, m ≤ ((over a.tail (a.tail e)).card : ℝ))
    (hhi : ∀ v, ((over a.tail v).card : ℝ) ≤ d)
    (hp : (∑ v, (g v - c)^2) ≤
      t * ∑ e, (g (a.tail e) - g (a.tail (a.rev e)))^2) :
    m * (∑ e, ∑ j, (a.val e - a.val j)^2) ≤
      4 * (Fintype.card E : ℝ) * (2 + 8*d*t) * starCost a := by
  exact FlipComparison.line a g c m d t hm hd ht hg hlo hhi hp

theorem adjacent {V : Type} (H : V → V → ℝ) (p b q r : V)
    (h1 : p ≠ b) (h2 : p ≠ q) (h3 : p ≠ r) (h4 : b ≠ q) (h5 : b ≠ r) (h6 : q ≠ r)
    (hp : H p b = 0) (hq : H b q = 0) (hr : H b r = 0)
    (hpq : H p q = 1) (hqr : H q r = 1) :
    Legal (mark H b p q) p b q r ∧ swap (mark H b p q) p b q r = mark H b q r := by
  exact FlipComparison.adjacent H p b q r h1 h2 h3 h4 h5 h6 hp hq hr hpq hqr

theorem square {V : Type} (H : V → V → ℝ) (a b c w x y : V) :
    swap (mark H b x y) a b c w = mark (swap H a b c w) b x y := by
  exact FlipComparison.square H a b c w x y

theorem marked {M S B F : Type} [Fintype M] [Fintype S] [Fintype B] [Fintype F]
    (s : M → S) (l r : M → B) (j : M → F) (x : S → ℝ) (y : B → ℝ) (z : F → ℝ)
    (A C D K : ℝ) (hc : 0 ≤ C)
    (hs : ∀ i, A ≤ ((over s i).card : ℝ))
    (hl : ∀ i, ((over l i).card : ℝ) ≤ C)
    (hr : ∀ i, ((over r i).card : ℝ) ≤ C)
    (hj : ∀ i, ((over j i).card : ℝ) ≤ D)
    (hw : ∀ i, x (s i) = y (l i) + z (j i) + y (r i))
    (hy : sumSquares y ≤ K * sumSquares z) :
    A * sumSquares x ≤ 3 * (2*C*K + D) * sumSquares z := by
  exact FlipComparison.marked s l r j x y z A C D K hc hs hl hr hj hw hy

theorem killed {X : Type} [Fintype X] (P : X → X → ℝ) (bad : X → Prop)
    (u v : ℕ → X → ℝ) (hp : ∀ x y, 0 ≤ P x y) (hs : ∀ y, ∑ x, P x y = 1)
    (hu : ∀ x, 0 ≤ u 0 x) (h0 : ∀ x, v 0 x = if bad x then 0 else u 0 x)
    (hf : ∀ t x, u (t+1) x = step P (u t) x)
    (hv : ∀ t x, v (t+1) x = if bad x then 0 else step P (v t) x)
    (ε : ℝ) (he : ∀ t, (∑ x, if bad x then u t x else 0) ≤ ε) (t : ℕ) :
    (∀ x, 0 ≤ v t x ∧ v t x ≤ u t x) ∧ ∑ x, |u t x - v t x| ≤ (t+1:ℝ)*ε := by
  exact FlipComparison.killed P bad u v hp hs hu h0 hf hv ε he t

theorem perron {X : Type} [Fintype X] (x y r : X → ℝ) (a : ℝ)
    (hx : ∑ i, x i = 0) (hy : ∀ i, 0 ≤ y i) :
    (∑ i, |x i|) ≤ 2 * ((∑ i, |x i - (a*y i + r i)|) + ∑ i, |r i|) := by
  exact FlipComparison.perron x y r a hx hy

end FlipComparisonChallenge
