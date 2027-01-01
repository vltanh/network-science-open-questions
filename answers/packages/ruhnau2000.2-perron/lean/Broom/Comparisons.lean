module

public import Broom.Tangents

@[expose] public section
open Finset
noncomputable section

namespace Broom

variable {n d : ℕ} {x S : ℝ}

lemma RootData.aboveStar (R : RootData n d x S) (h : d+1 < n) (hx : x ≤ 2) :
    1 + Real.sqrt ((n:ℝ)-1) < S := by
  have hd := R.degree
  have b := R.weak.2
  rw [max_eq_left hx, (pathBoundary (n-d-1)).2, (pathBoundary 2).1,
    Nat.cast_sub (by omega : 1 ≤ n-d), Nat.cast_sub (by omega : d ≤ n)] at b
  norm_num at b
  have a : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have e : (d:ℝ)+2 ≤ n := by exact_mod_cast (show d+2 ≤ n by omega)
  have z : 4/3 < x := by nlinarith [R.square, R.pos]
  have t : Real.sqrt ((n:ℝ)-1) < x+((n:ℝ)-d-1)/3 := by
    rw [Real.sqrt_lt (by linarith) (by linarith)]
    have p : 1 ≤ (n:ℝ)-d-1 := by linarith
    nlinarith [mul_lt_mul_of_pos_right z (show 0 < (n:ℝ)-d-1 by linarith), R.square]
  linarith

private lemma starTen (hn : 10 ≤ n) : 4 ≤ 1+Real.sqrt ((n:ℝ)-1) := by
  have t : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have l : 3 ≤ Real.sqrt ((n:ℝ)-1) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  linarith

/-- The weak cost excludes a nonempty deeper layer at small spectral radius. See `lem:exclude`. -/
theorem smallRadius (n d : ℕ) (x S : ℝ) (R : RootData n d x S)
    (h : d+1 < n) (hx : x ≤ Real.sqrt 5) :
    (n ≤ 9 → 1 + Real.sqrt ((n:ℝ)-1) < S) ∧ (10 ≤ n → 4 < S) := by
  rcases le_total x 2 with b|b
  · have hstar := R.aboveStar h b
    exact ⟨fun _ => hstar, fun hn => (starTen hn).trans_lt hstar⟩
  have hd : d ≤ 4 := by
    have s : (d:ℝ) < 5 := by
      nlinarith [R.strict b h, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    have lt : d < 5 := by exact_mod_cast s
    omega
  have u : x ≤ 9/4 := by
    apply hx.trans
    rw [Real.sqrt_le_iff]
    norm_num
  obtain ⟨h1, h2, h3, h5⟩ := smallLines b u
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  constructor
  · intro t
    by_cases p : n ≤ 6
    · have k := h1.trans_le (R.cutoffBound b (by omega : 1 ≤ n-d-1))
      have m : (n:ℝ) ≤ 6 := by exact_mod_cast p
      have q : Real.sqrt ((n:ℝ)-1) < 231/100 := by
        rw [Real.sqrt_lt (by linarith) (by norm_num)]
        linarith
      linarith
    by_cases p' : n = 7
    · have k := h2.trans_le (R.cutoffBound b (by omega : 2 ≤ n-d-1))
      subst n
      have q : Real.sqrt 6 < 13/5 := by rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num
      norm_num
      linarith
    have k := h3.trans_le (R.cutoffBound b (by omega : 3 ≤ n-d-1))
    have m : (n:ℝ) ≤ 9 := by exact_mod_cast t
    have q : Real.sqrt ((n:ℝ)-1) < 283/100 := by
      rw [Real.sqrt_lt (by linarith) (by norm_num)]
      linarith
    linarith
  · intro t
    exact h5.trans_le (R.cutoffBound b (by omega : 5 ≤ n-d-1))

lemma shortBound (R : RootData n d x S) (h : d+1 < n) (hd : d ≤ 5)
    (hx : Real.sqrt 5 ≤ x) (hn : n ≤ 8) : 1 + Real.sqrt ((n:ℝ)-1) < S := by
  by_cases e : n ≤ 6
  · rcases lt_or_eq_of_le hx with a|a
    · have t : (n:ℝ) ≤ 6 := by exact_mod_cast e
      have z := Real.sqrt_le_sqrt (show (n:ℝ)-1 ≤ 5 by linarith)
      linarith [R.base]
    · exact (smallRadius n d x S R h a.ge).1 (by omega)
  have t := shortLines hx
  rcases (show n=7 ∨ n=8 by omega) with rfl|rfl
  · have b := t.1.trans_le (R.lengthBound hx (by omega : 2 ≤ 7-d))
    have q : Real.sqrt 6 < 49/20 := by rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num
    norm_num
    linarith
  · have b := t.2.trans_le (R.lengthBound hx (by omega : 3 ≤ 8-d))
    have q : Real.sqrt 7 < 1323/500 := by rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num
    norm_num
    linarith

lemma endpointUpper {j : ℕ} (hj : 2 ≤ j) : pathCost j (5/2) < 4 := by
  obtain ⟨μ, b, _, he, _⟩ := degreeSixRoot j hj
  exact (degreeSixUpper j hj μ (by linarith) he).2

private lemma highBound {a : ℝ} (R : RootData n d x S) (h : d+1 < n) (hd : 7 ≤ d)
    (ha : 5/2 ≤ a) (hb : a < ((d-1 : ℕ) : ℝ)/a + pathRatio a 2) :
    pathCost (n-d) a < S := by
  have t : (7 : ℝ) ≤ d := by exact_mod_cast hd
  have hx : 2 ≤ x := by nlinarith [R.pos, R.square]
  have b := R.lowerRadius h hx (by linarith) hb
  have e : Real.sqrt 5 ≤ x := by
    rw [Real.sqrt_le_iff]
    constructor <;> nlinarith [R.square]
  exact (endpointIncreasing (by omega : 2 ≤ n-d) ha (ha.trans b.le) b).trans_le (R.strong e)

/-- Degree seven and eight cannot minimize the mass. See `lem:exclude`. -/
theorem degreeSevenEight (n d : ℕ) (x S : ℝ) (R : RootData n d x S)
    (h : d+1 < n) (hd : d = 7 ∨ d = 8) : pathCost (n-6) (5/2) < S := by
  rcases hd with rfl|rfl
  · have t := highBound R h le_rfl (show (5/2 : ℝ) ≤ 669/250 by norm_num)
      (by norm_num [pathRatio])
    by_cases hn : n ≤ 11
    · apply lt_trans _ t
      rcases (show n=9 ∨ n=10 ∨ n=11 by omega) with rfl|rfl|rfl <;>
        norm_num [pathCost, pathDeep, pathMass, pathRatio]
    have m := pathCostMonotone (show (2 : ℝ) ≤ 669/250 by norm_num)
      (show 5 ≤ n-7 by omega)
    have k : 4 < pathCost 5 (669/250) := by norm_num [pathCost, pathDeep, pathMass, pathRatio]
    exact (endpointUpper (by omega : 2 ≤ n-6)).trans (k.trans (m.trans_lt t))
  · have t := highBound R h (by decide) (show (5/2 : ℝ) ≤ 57/20 by norm_num)
      (by norm_num [pathRatio])
    by_cases hn : n ≤ 11
    · apply lt_trans _ t
      rcases (show n=10 ∨ n=11 by omega) with rfl|rfl <;>
        norm_num [pathCost, pathDeep, pathMass, pathRatio]
    have m := pathCostMonotone (show (2 : ℝ) ≤ 57/20 by norm_num)
      (show 4 ≤ n-8 by omega)
    have k : 4 < pathCost 4 (57/20) := by norm_num [pathCost, pathDeep, pathMass, pathRatio]
    exact (endpointUpper (by omega : 2 ≤ n-6)).trans (k.trans (m.trans_lt t))

end Broom
