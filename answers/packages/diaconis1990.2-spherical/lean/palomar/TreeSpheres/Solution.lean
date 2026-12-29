module

public import TreeSpheres.Bounds

public section
open Finset
open TreeSpheres
open scoped Classical

namespace TreeSpheresChallenge

theorem leaf (p q x : ℝ) (hp : p ≠ 0) (hs : p+q = 1) (n : ℕ) :
    defect p q x (n+1) = (x^2-1) * B p q x n := by
  exact TreeSpheres.leaf p q x hp hs n

theorem sine (p q t θ : ℝ) (hp : p ≠ 0) (hq : q = p*t^2) (n : ℕ) :
    B p q (2*p*t*Real.cos θ) n * Real.sin θ =
    t^n * Real.sin (((n:ℝ)+1)*θ) := by
  exact TreeSpheres.sine p q t θ hp hq n

theorem roots (p q t θ : ℝ) (hp : p ≠ 0) (hs : p+q = 1)
    (hq : q = p*t^2) (ht : t ≠ 0) (hθ : Real.sin θ ≠ 0) (n : ℕ) :
    defect p q (2*p*t*Real.cos θ) (n+1) = 0 ↔
      (2*p*t*Real.cos θ)^2 = 1 ∨ Real.sin (((n:ℝ)+1)*θ) = 0 := by
  exact TreeSpheres.roots p q t θ hp hs hq ht hθ n

theorem first (p q : ℝ) (d i n : ℕ) (h : n ≤ i) (hi : i < d ∨ d = 0) :
    ret p q d n i = if n = i then q^i else 0 := by
  exact TreeSpheres.first p q d i n h hi

theorem agree (p q : ℝ) (d i n : ℕ) (hi : i ≤ d) (hn : n+i < 2*d) :
    ret p q d n i = ret p q 0 n i := by
  exact TreeSpheres.agree p q d i n hi hn

theorem front (p q : ℝ) (hs : p+q = 1) (d i j : ℕ) (hi : 0 < i) (hd : i+j = d) :
    ret p q d (d+j) i - ret p q 0 (d+j) i = p^(j+1)*q^(d-1) := by
  exact TreeSpheres.front p q hs d i j hi hd

theorem sharp (p q : ℝ) (hs : p+q = 1) (d : ℕ) (hd : 0 < d) :
    ret p q d (2*d) 0 - ret p q 0 (2*d) 0 = p^d*q^(d-1) := by
  exact TreeSpheres.sharp p q hs d hd

theorem positiveB (p q x : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (hs : p+q = 1) (hx : 1 ≤ x) (n : ℕ) :
    1 ≤ B p q x n ∧ B p q x n ≤ B p q x (n+1) := by
  exact TreeSpheres.positiveB p q x hp hq hs hx n

theorem passage (p q x : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (hs : p+q = 1) (hx : 1 ≤ x) (i : ℕ) :
    pass p q x (i+1) = B p q x i / B p q x (i+1) := by
  exact TreeSpheres.passage p q x hp hq hs hx i

theorem increment (p q x : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (hs : p+q = 1) (hx : 1 ≤ x) (i : ℕ) :
    clock p q x (i+2) =
      clock p q x (i+1) * (pass p q x (i+1) / pass p q 1 (i+1)) := by
  exact TreeSpheres.increment p q x hp hq hs hx i

theorem normalization (p q a : ℝ) (hp : p ≠ 0) (hs : p+q = 1)
    (ha : q = p*a) (n : ℕ) :
    (1-a) * B p q 1 n = 1-a^(n+1) := by
  exact TreeSpheres.normalization p q a hp hs ha n

theorem block (p q a : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (hs : p+q = 1) (ha : q = p*a) (ha₀ : 0 ≤ a) (ha₁ : a < 1) (n k : ℕ) :
    (∏ j ∈ range k, pass p q 1 (n+1+j)) = (1-a^(n+1))/(1-a^(n+1+k)) := by
  exact TreeSpheres.block p q a hp hq hs ha ha₀ ha₁ n k

theorem exponential (r p q b R : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : 1 ≤ b)
    (hR : R*b = r*b + (1-r)*(p+q*b^2)) (n k : ℕ) :
    survive r p q n k ≤ b^k * R^n := by
  exact TreeSpheres.exponential r p q b R hr hr' hp hq hb hR n k

theorem geometric (R : ℝ) (hR : 0 ≤ R) (hR' : R < 1) (d k : ℕ) :
    (∑ j ∈ range k, R^(2*(d+j))) ≤ R^(2*d)/(1-R^2) := by
  exact TreeSpheres.geometric R hR hR' d k

theorem eventGap (Z u v : ℝ) (hZ : 0 < Z) (hu : 0 ≤ u) (hu' : u ≤ Z)
    (hv : 0 ≤ v) (hv' : v ≤ 1-Z) :
    |u/Z-(u+v)| ≤ 1-Z := by
  exact TreeSpheres.eventGap Z u v hZ hu hu' hv hv'

theorem variation (Z ε : ℝ) (hZ : 0 < Z) (events : Set (ℝ × ℝ))
    (h : ∀ z ∈ events, 0 ≤ z.1 ∧ z.1 ≤ Z ∧ 0 ≤ z.2 ∧ z.2 ≤ 1-Z)
    (w : ∃ u, (u,0) ∈ events ∧ 1-ε ≤ u) :
    (1-Z)*(1-ε) ≤ discrepancy Z events ∧ discrepancy Z events ≤ 1-Z := by
  exact TreeSpheres.variation Z ε hZ events h w

end TreeSpheresChallenge
