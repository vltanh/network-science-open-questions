module

public import ScoreOrbits.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ScoreOrbits



private theorem atomSum {V : Type} [DecidableEq V] (A : Finset V) (x : V) :
    ∑ z ∈ A, unitAt x z = if x ∈ A then 1 else 0 := by
  exact sum_ite_eq' A x (fun _ => (1:ℝ))

/-- A triangle reversal creates one disagreement on each side and is reversible. See `lem:exchange`. -/
theorem flipPair {V : Type} [DecidableEq V] (A B : Finset V) (s : V → ℝ) (j : ℕ)
    (T : Board V) (x y : V) (hd : Disjoint A B) (hx : x ∈ A) (hy : y ∈ B)
    (hl : layer A B s j T) (hf : forward T x y) :
    layer A B s (j+1) (turn x y T) ∧ back (turn x y T) x y ∧
      turn y x (turn x y T) = T := by
  obtain ⟨hM,hU,hT,hS,hA,hB⟩ := hl
  obtain ⟨rx,ry,xy⟩ := hf
  have xy' : x ≠ y := fun h => disjoint_left.mp hd hx (h.symm ▸ hy)
  have xB := disjoint_left.mp hd hx
  have yA := disjoint_left.mp hd.symm hy
  have yx : T.2 y x = 0 := by
    have h := hT x y
    rw [ite_eq_right xy', xy] at h
    linarith
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro z
    by_cases a : z = x
    · subst z; simp [turn, unitAt, rx, xy', bit]
    by_cases b : z = y
    · subst z; simp [turn, unitAt, ry, xy'.symm, bit]
    simpa [turn, unitAt, a, b] using hM z
  · intro z w
    by_cases a : z = x
    · subst z
      by_cases d : w = y
      · subst w; simp [turn, unitAt, xy, xy', bit]
      simpa [turn, unitAt, d, xy'] using hU x w
    by_cases b : z = y
    · subst z
      by_cases c : w = x
      · subst w; simp [turn, unitAt, yx, xy'.symm, bit]
      simpa [turn, unitAt, c, xy'.symm] using hU y w
    simpa [turn, unitAt, a, b] using hU z w
  · intro z w
    simp only [turn]
    rw [← hT]
    ring
  · intro z
    simp only [turn, sum_add_distrib, sum_sub_distrib, ← mul_sum, atomSum,
      ite_eq_left hx, ite_eq_left hy, ite_eq_right xB, ite_eq_right yA]
    linarith [hS z]
  · simp only [turn, show ∀ a b c : ℝ, 1-(a-b+c) = 1-a+b-c from by intros; ring,
      sum_sub_distrib, sum_add_distrib, atomSum, ite_eq_left hx, ite_eq_right yA, Nat.cast_add, Nat.cast_one]
    rw [sum_sub_distrib] at hA
    linarith
  · simp only [turn, sum_add_distrib, sum_sub_distrib, atomSum,
      ite_eq_left hy, ite_eq_right xB, Nat.cast_add, Nat.cast_one]
    linarith
  · simp [back, turn, unitAt, rx, ry, xy', xy'.symm]
  · apply Prod.ext
    · funext z
      simp only [turn]
      ring
    · funext z w
      simp only [turn]
      ring

private theorem internal {V : Type} [DecidableEq V] (T : Board V) (A : Finset V)
    (h : ∀ z w, T.2 z w + T.2 w z = if z = w then 0 else 1) :
    2 * (∑ z ∈ A, ∑ w ∈ A, T.2 z w) = (A.card : ℝ) * (A.card - 1 : ℝ) := by
  have hpair : ∀ z ∈ A, (∑ w ∈ A, (T.2 z w + T.2 w z)) = A.card - (1:ℝ) := by
    intro z hz
    calc
      _ = ∑ w ∈ A, (1 - unitAt z w) := by
        refine sum_congr rfl fun w _ => ?_
        rw [h]
        by_cases hzw : z = w
        · simp [unitAt, hzw]
        simp [unitAt, hzw, Ne.symm hzw]
      _ = _ := by rw [sum_sub_distrib, atomSum, ite_eq_left hz]; simp
  have htot := sum_congr (s₁ := A) rfl hpair
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at htot
  rw [sum_comm (s := A) (t := A) (f := fun z w => T.2 w z)] at htot
  linarith

/-- The score lower bound forces many forward reversals. See `lem:forward`. -/
theorem outSteps {V : Type} [DecidableEq V] (A B : Finset V) (s : V → ℝ) (n : ℝ)
    (j : ℕ) (T : Board V) (hr : room A B s n) (hl : layer A B s j T)
    (hj : 256 * (j:ℝ) ≤ n) :
    n^2 ≤ 64 * ∑ x ∈ A, ∑ y ∈ B, (if forward T x y then (1:ℝ) else 0) := by
  obtain ⟨hM,hU,hT,hS,hA,hB⟩ := hl
  obtain ⟨hn,ha,hb,hc,hs⟩ := hr
  have op : ∀ x y, T.2 x y - (1-T.1 x) - T.1 y ≤
      (if forward T x y then (1:ℝ) else 0) := by
    intro x y
    rcases hM x with hx | hx <;> rcases hM y with hy | hy <;>
      rcases hU x y with hh | hh <;> norm_num [forward, hx, hy, hh]
  have lo := sum_le_sum (s := A) fun x _ => sum_le_sum (s := B) fun y _ => op x y
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hB] at lo
  rw [sum_sub_distrib] at hA
  have hi := sum_le_sum (s := A) fun x hx => hs x hx
  have eq' : (∑ x ∈ A, ((∑ y ∈ A, T.2 x y) + (∑ y ∈ B, T.2 x y) +
      (1 - T.1 x))) = ∑ x ∈ A, s x := by
    apply sum_congr rfl
    intro x hx
    simpa [hx] using hS x
  simp only [sum_add_distrib, sum_sub_distrib] at eq'
  simp only [sum_const, nsmul_eq_mul] at hA eq'
  have hAB := congrArg (fun z => (B.card:ℝ)*z) hA
  simp only [sum_const, nsmul_eq_mul, ← mul_sum] at hi
  have h₁ := internal T A hT
  have h₂ := mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ A.card)
  have h₃ := mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ n)
  have h₄ := mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ j)
  have h₅ := mul_le_mul_of_nonneg_right (show (A.card:ℝ) ≤ n by linarith)
    (by positivity : (0:ℝ) ≤ j)
  have h₆ := mul_le_mul_of_nonneg_right hj (by linarith : 0 ≤ n)
  nlinarith [show (j:ℝ) ≤ n * j by nlinarith]

/-- The reverse candidate count is the square of the discrepancy. See `lem:back`. -/
theorem backSteps {V : Type} [DecidableEq V] (A B : Finset V) (s : V → ℝ)
    (j : ℕ) (T : Board V) (hl : layer A B s j T) :
    (∑ x ∈ A, ∑ y ∈ B, (if back T x y then (1:ℝ) else 0)) = (j:ℝ)^2 := by
  obtain ⟨hM,_,_,_,hA,hB⟩ := hl
  have he : ∀ x y, (if back T x y then (1:ℝ) else 0) = (1-T.1 x)*T.1 y := by
    intro x y
    rcases hM x with hx|hx <;> rcases hM y with hy|hy <;> norm_num [back, hx, hy]
  simp only [he, ← mul_sum, ← sum_mul, hA, hB, pow_two]

/-- A fixed triple with identical external relations has exponentially small mass. See `thm:rare`. -/
theorem rare {V : Type} [DecidableEq V] (A B : Finset V) (s : V → ℝ) (n : ℝ)
    (F : ℕ → Finset (Board V)) (k : ℕ) (hd : Disjoint A B) (hr : room A B s n)
    (hF : ∀ j T, T ∈ F j ↔ layer A B s j T) (hk : 256 * (k:ℝ) ≤ n) :
    1024^k * ((F 0).card : ℝ) ≤ (F k).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast at hk
    have hk' : 256 * (k:ℝ) ≤ n := by linarith
    have hxy : ∀ x ∈ A, ∀ y ∈ B,
        (∑ T ∈ F k, (if forward T x y then (1:ℝ) else 0)) ≤
        (∑ T ∈ F (k+1), (if back T x y then (1:ℝ) else 0)) := by
      intro x hx y hy
      rw [sum_boole, sum_boole, Nat.cast_le]
      have hflip : ∀ T ∈ (F k).filter (fun T => forward T x y),
          turn x y T ∈ (F (k+1)).filter (fun T => back T x y) ∧
          turn y x (turn x y T) = T := by
        intro T ht
        obtain ⟨ht,hf⟩ := mem_filter.mp ht
        obtain ⟨hl,hb,hi⟩ := flipPair A B s k T x y hd hx hy ((hF k T).mp ht) hf
        exact ⟨mem_filter.mpr ⟨(hF _ _).mpr hl, hb⟩, hi⟩
      refine card_le_card_of_injOn (turn x y) (fun T ht => (hflip T ht).1) ?_
      intro T ht U hu he
      exact (hflip T ht).2.symm.trans ((congrArg (turn y x) he).trans (hflip U hu).2)
    have tot := sum_le_sum (s := A) fun x hx => sum_le_sum (s := B) (hxy x hx)
    simp_rw [sum_comm (s := B) (t := F k), sum_comm (s := B) (t := F (k+1))] at tot
    rw [sum_comm (s := A) (t := F k), sum_comm (s := A) (t := F (k+1))] at tot
    have hf := sum_le_sum (s := F k) (fun T ht => outSteps A B s n k T hr
      ((hF k T).mp ht) hk')
    have hrb := sum_congr (s₁ := F (k+1)) rfl (fun T ht => backSteps A B s (k+1)
      T ((hF (k+1) T).mp ht))
    rw [hrb] at tot
    simp only [sum_const, nsmul_eq_mul, ← mul_sum, Nat.cast_add, Nat.cast_one] at hf tot
    have hsq := pow_le_pow_left₀ (by positivity) hk 2
    have hsq' := mul_le_mul_of_nonneg_left hsq (by positivity : (0:ℝ) ≤ (F (k+1)).card)
    have hn : 0 < n := by linarith [hr.1]
    have step : 1024 * ((F k).card:ℝ) ≤ (F (k+1)).card := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < n^2)
      linarith
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih hk') (by norm_num)).trans step

end ScoreOrbits
