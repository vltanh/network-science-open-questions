module

public import Frieze.Triangle

public section
open Finset
open Frieze
open scoped Classical

namespace FriezeChallenge

theorem parts (n : ℕ) (x y : Vec) :
    prodSum (n+1) x (bd n y) = prodSum n (jump x) y := by
  exact Frieze.parts n x y

theorem dirichlet {n : ℕ} {c : ℝ} {w : Vec} (hw : Ground n c w) (y : Vec) :
    (2-c) * mass2 n y ≤ mass2 (n+1) (bd n y) ∧
    mass2 (n+1) (bd n y) ≤ (2+c) * mass2 n y := by
  exact Frieze.dirichlet hw y

theorem chord {n : ℕ} {c : ℝ} {w : Vec} (hw : Ground n c w)
    (hc : 0 ≤ c) (hc' : c < 2) (x y : Vec) (h : ∀ i ≤ n, x i = bd n y i) :
    (2-c) * mass2 (n+1) x ≤ mass2 n (jump x) ∧
    mass2 n (jump x) ≤ (2+c) * mass2 (n+1) x := by
  exact Frieze.chord hw hc hc' x y h

theorem aggregate {I : Type} [Fintype I] (n : I → ℕ) (x y w : I → Vec)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c < 2) (hw : ∀ i, Ground (n i) c (w i))
    (h : ∀ i j, j ≤ n i → x i j = bd (n i) (y i) j) :
    (2-c) * (∑ i, mass2 (n i+1) (x i)) ≤ ∑ i, mass2 (n i) (jump (x i)) ∧
    (∑ i, mass2 (n i) (jump (x i))) ≤ (2+c) * (∑ i, mass2 (n i+1) (x i)) := by
  exact Frieze.aggregate n x y w hc hc' hw h

theorem sine {m n : ℕ} (hm : 2 ≤ m) (hn : n+1 ≤ m) :
    Ground n (2 * Real.cos (Real.pi / m))
      (fun i => Real.sin (((i : ℝ)+1) * (Real.pi / m))) := by
  exact Frieze.sine hm hn

theorem optimal {I : Type} [Fintype I] {m : ℕ} (hm : 2 ≤ m)
    (n : I → ℕ) (x : I → Vec) (hn : ∀ i, n i+1 ≤ m)
    (hz : ∀ i, ∑ j ∈ range (n i+1), x i j = 0) :
    let c := 2 * Real.cos (Real.pi / m)
    0 ≤ c ∧ c < 2 ∧
    (2-c) * (∑ i, mass2 (n i+1) (x i)) ≤ ∑ i, mass2 (n i) (jump (x i)) ∧
    (∑ i, mass2 (n i) (jump (x i))) ≤ (2+c) * (∑ i, mass2 (n i+1) (x i)) := by
  exact Frieze.optimal hm n x hn hz

theorem comparison {X : Type} {V A F : X → ℝ} {a b c : ℝ}
    (ha : IsGap V A a) (hb : IsGap V F b) (hc' : c < 2)
    (h : ∀ f, (2-c) * F f ≤ 4 * A f ∧ 4 * A f ≤ (2+c) * F f) :
    (2-c) * b ≤ 4 * a ∧ 4 * a ≤ (2+c) * b := by
  exact Frieze.comparison ha hb hc' h

theorem copies {I : Type} [Fintype I] (r e : I → ℝ) {S C E : ℝ} (hc : 0 ≤ C)
    (he : ∑ i, e i ≤ E) (h : ∀ i, S + r i ≤ C * e i) :
    Fintype.card I * S + (∑ i, r i) ≤ C * E := by
  exact Frieze.copies r e hc he h

theorem splitSquare {m : ℝ} (hm : 0 < m) (x y : ℝ) :
    m * (x+y)^2 ≤ (m+1) * x^2 + m * (m+1) * y^2 := by
  exact Frieze.splitSquare hm x y

theorem chamber {m k W C E S D V : ℝ} (hm : 2 ≤ m) (hk : 0 < k)
    (hw : 0 < W) (he : 0 ≤ E)
    (hsize : 4*m*(m+1)*C ≤ k) (hmass : 2*m*(m-1)*(m+1)*C ≤ W)
    (hs : k*S ≤ C*E)
    (hd : m*(m-1)*D ≤ (m+1)*E + 4*m*(m+1)*S)
    (hv : 2*m*V ≤ (m+1)*W*D + 2*m*(m+1)*C*E) :
    2*m^2*(m-1)*V ≤ W*((m+1)*(m+2)+m)*E := by
  exact Frieze.chamber hm hk hw he hsize hmass hs hd hv

theorem sharpness {X : Type} {V A F : X → ℝ} {a b W m : ℝ} (hm : 2 ≤ m)
    (hw : 0 < W) (ha : IsGap V A a) (hb : IsGap V F b)
    (h : ∀ f, 2*m^2*(m-1)*V f ≤ W*((m+1)*(m+2)+m)*A f)
    (p : X) (hv : 0 < V p) (hp : W * F p ≤ 2*m*V p) :
    m*(m-1)*b ≤ ((m+1)*(m+2)+m)*a := by
  exact Frieze.sharpness hm hw ha hb h p hv hp

theorem reversal :
    let p : Fin 4 → ℝ := ![1,0,0,0]
    tv (stepA^[5] p) = 3/128 ∧ tv (stepF^[5] p) = 7/216 := by
  exact Frieze.reversal

end FriezeChallenge
