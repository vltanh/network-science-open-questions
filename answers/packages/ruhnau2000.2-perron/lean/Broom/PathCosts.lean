module

public import Broom.Paths

@[expose] public section
open Finset
noncomputable section

namespace Broom

/-- The determinant identity for path polynomials, with both indices shifted by one.
See `lem:costs`. -/
theorem pathDeterminant (x : ℝ) (k j : ℕ) (hkj : k ≤ j) :
    pathPolynomial x (k+1) * pathPolynomial x (j+1) -
      pathPolynomial x k * pathPolynomial x (j+2) = pathPolynomial x (j-k) := by
  induction k generalizing j with
  | zero => simp [pathPolynomial]
  | succ k ih =>
    cases j with
    | zero => omega
    | succ j =>
      have d := ih j (by omega)
      rw [Nat.succ_sub_succ_eq_sub, ← d]
      have rk : pathPolynomial x (k+2) =
          x * pathPolynomial x (k+1) - pathPolynomial x k := rfl
      have rj : pathPolynomial x (j+3) =
          x * pathPolynomial x (j+2) - pathPolynomial x (j+1) := rfl
      rw [rk, rj]
      ring

private lemma polynomialFacts {x : ℝ} (hx : 2 ≤ x) (j : ℕ) :
    0 < pathPolynomial x j ∧
    pathRatio x (j+1) * pathPolynomial x (j+1) = pathPolynomial x j := by
  have step (j : ℕ) : pathPolynomial x (j+1) = (x-pathRatio x j) * pathPolynomial x j →
      pathRatio x (j+1) * pathPolynomial x (j+1) = pathPolynomial x j := by
    intro e
    rw [e, ← mul_assoc, ratioStep hx, one_mul]
  induction j with
  | zero => exact ⟨by simp [pathPolynomial], step 0 (by simp [pathPolynomial, pathRatio])⟩
  | succ j ih =>
    have r : pathPolynomial x (j+2) = (x-pathRatio x (j+1)) * pathPolynomial x (j+1) := by
      rw [pathPolynomial, sub_mul, ih.2]
    refine ⟨?_, step (j+1) r⟩
    by_contra! h
    have h0 := mul_nonpos_of_nonneg_of_nonpos (ratioBounds hx (j+1)).1 h
    linarith [ih.1, ih.2]

private lemma massPolynomial {x : ℝ} (hx : 2 ≤ x) (j : ℕ) :
    pathMass x j * pathPolynomial x j = ∑ k ∈ range j, pathPolynomial x k := by
  induction j with
  | zero => simp [pathMass]
  | succ j ih =>
    rw [pathMass, mul_comm (pathRatio x _), mul_assoc, (polynomialFacts hx j).2,
      add_mul, ih, sum_range_succ]
    ring

private lemma deepPolynomial {x : ℝ} (hx : 2 ≤ x) (j : ℕ) :
    pathDeep x (j+1) * pathPolynomial x (j+1) = ∑ k ∈ range j, pathPolynomial x k := by
  rw [deepSucc, mul_comm (pathRatio x _), mul_assoc, (polynomialFacts hx j).2,
    massPolynomial hx]

/-- Consecutive differences of the deeper mass. See `lem:costs`. -/
theorem deepIncrement (x : ℝ) (hx : 2 ≤ x) (j : ℕ) :
    pathDeep x (j+2) - pathDeep x (j+1) =
      (∑ k ∈ range (j+1), pathPolynomial x (k+1)) /
        (pathPolynomial x (j+1) * pathPolynomial x (j+2)) := by
  have hd : (∑ k ∈ range j, pathPolynomial x (k+1)) * pathPolynomial x (j+1) -
      (∑ k ∈ range j, pathPolynomial x k) * pathPolynomial x (j+2) =
        ∑ k ∈ range j, pathPolynomial x (k+1) := by
    rw [sum_mul, sum_mul, ← sum_sub_distrib]
    conv_rhs => rw [← sum_range_reflect]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    rw [pathDeterminant x k j (by omega)]
    congr 1
    omega
  apply (eq_div_iff (mul_pos (polynomialFacts hx (j+1)).1
    (polynomialFacts hx (j+2)).1).ne').mpr
  rw [sub_mul, ← mul_assoc (pathDeep x (j+1)), deepPolynomial hx j,
    mul_comm (pathPolynomial x (j+1)), ← mul_assoc, deepPolynomial hx (j+1),
    sum_range_succ' (pathPolynomial x), sum_range_succ]
  rw [show pathPolynomial x 0 = 1 by rfl]
  linarith


lemma rayGapStep {q : ℝ} (hq : 0 < q) (hu : q < 1) (j : ℕ) :
    q - pathRatio (q+1/q) (j+1) =
      q * pathRatio (q+1/q) (j+1) * (q - pathRatio (q+1/q) j) := by
  have t := congrArg (fun z => q*z) (ratioStep (rayX hq hu).le j)
  have id : (q^2 + 1)/q = q+1/q := by field_simp
  field_simp at t
  rw [id] at t
  linarith

lemma ratioBelowRay {q : ℝ} (hq : 0 < q) (hu : q < 1) (j : ℕ) :
    pathRatio (q+1/q) j < q := by
  induction j with
  | zero => simpa [pathRatio] using hq
  | succ j ih =>
    rw [← sub_pos, rayGapStep hq hu]
    apply mul_pos _ (sub_pos.mpr ih)
    rw [pathRatio]
    exact mul_pos hq (one_div_pos.mpr (ratioDenom (rayX hq hu).le j))

lemma cutoff : 2 < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

private lemma cutoffGap {x : ℝ} (hx : Real.sqrt 5 ≤ x) (j : ℕ) :
    1 ≤ x - 2 * pathRatio x j := by
  obtain ⟨q, hq, hu, rfl⟩ := rayParameter (cutoff.trans_le hx)
  have b := (Real.sqrt_le_iff.mp hx).2
  have gap : (q+1/q - 2*q)^2 = (q+1/q)^2-4 := by
    field_simp
    ring
  have pos : 0 < q+1/q - 2*q := by linarith [rayX hq hu]
  nlinarith [ratioBelowRay hq hu j]

private lemma tailConcave {x : ℝ} (hx : Real.sqrt 5 ≤ x) :
    Antitone (fun i => pathDeep x (i+2) - pathDeep x (i+1)) := by
  have h := cutoff.le.trans hx
  apply antitone_nat_of_succ_le
  intro j
  let A := ∑ k ∈ range (j+1), pathPolynomial x (k+1)
  have pa : pathPolynomial x (j+1) ≤ A := by
    dsimp [A]
    rw [sum_range_succ]
    exact le_add_of_nonneg_left (sum_nonneg fun k _ => (polynomialFacts h (k+1)).1.le)
  have p1 := (polynomialFacts h (j+1)).1
  have p2 := (polynomialFacts h (j+2)).1
  have p3 := (polynomialFacts h (j+3)).1
  have b : pathPolynomial x (j+1) ≤ (x-2*pathRatio x (j+2))*A := by
    exact pa.trans (le_mul_of_one_le_left (p1.le.trans pa) (cutoffGap hx (j+2)))
  have b' := mul_le_mul_of_nonneg_right b p2.le
  have r := congrArg (fun z => A*z) (polynomialFacts h (j+1)).2
  have t : (A + pathPolynomial x (j+2)) * pathPolynomial x (j+1) ≤
      A * pathPolynomial x (j+3) := by
    conv_rhs => rw [pathPolynomial]
    linarith
  rw [deepIncrement x h (j+1), deepIncrement x h j,
    div_le_div_iff₀ (mul_pos p2 p3) (mul_pos p1 p2), sum_range_succ]
  change (A + pathPolynomial x (j+2)) * _ ≤ A * _
  linarith [mul_le_mul_of_nonneg_right t p2.le]

/-- The deeper cost has decreasing increments and is subadditive above the spectral
cutoff. See `lem:costs`. -/
theorem tailSubadditive (x : ℝ) (hx : Real.sqrt 5 ≤ x) :
    Antitone (fun i => pathDeep x (i+2) - pathDeep x (i+1)) ∧
    SubAdd (fun i => pathDeep x (i+1)) := by
  exact ⟨tailConcave hx, merge _ (by simp [deepSucc, pathMass]) (tailConcave hx)⟩

/-- Canonical path comparisons for the first layer and total mass. See `lem:tree`. -/
theorem pathTree (x : ℝ) (hx : 2 ≤ x) (p a s : ℝ) (k m : ℕ)
    (F : Forest x p k m a s) :
    pathRatio x (k+m) * p ≤ a ∧ pathMass x (k+m) * p ≤ a+s := by
  exact tree x _ _ (pathProfile x hx).1 p a s k m F

/-- A normalized root with degree k+1 and m deeper vertices. See `lem:costs`. -/
theorem rootCosts (x : ℝ) (hx : 2 ≤ x) (a s : ℝ) (k m : ℕ)
    (F : Forest x 1 (k+1) m a s) :
    (k : ℝ)/x + pathRatio x (m+1) ≤ a ∧ pathRatio x 2 * pathMass x m ≤ s := by
  obtain ⟨H, hg⟩ := pathProfile x hx
  let c := fun i => pathRatio x 2 * pathMass x i
  have hc : SubAdd c := by
    intro i j
    dsimp [c]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (H.hs i j) (H.rp 2)
  have he : ∀ i, c i ≤ tail (pathRatio x) (pathMass x) i := by
    intro i
    cases i with
    | zero => simp [c, tail, pathMass]
    | succ i =>
      exact mul_le_mul_of_nonneg_right ((ratioStrict hx).monotone (by omega)) (H.hp _)
  obtain ⟨ha, hs⟩ := costs x _ _ c H hg.antitone hc (by simp [c, pathMass]) he 1 a s _ _ F
  rw [mul_one, gain, Nat.cast_add, Nat.cast_one] at ha
  have h1 : pathRatio x 1 = 1/x := by simp [pathRatio]
  rw [h1] at ha
  rw [mul_one] at hs
  refine ⟨?_, hs⟩
  rw [div_eq_mul_one_div]
  linarith

/-- The exact finite-path lower bound beyond the first layer. See `lem:costs`. -/
theorem strongRootCosts (x : ℝ) (hx : Real.sqrt 5 ≤ x) (a s : ℝ) (k m : ℕ)
    (F : Forest x 1 (k+1) m a s) : pathDeep x (m+1) ≤ s := by
  obtain ⟨H, hg⟩ := pathProfile x (cutoff.le.trans hx)
  have h := costs x _ _ (fun i => pathDeep x (i+1)) H hg.antitone
    (tailSubadditive x hx).2 (by simp [deepSucc, pathMass])
    (fun i => (deepSucc x i).le) 1 a s _ _ F
  simpa using h.2

end Broom
