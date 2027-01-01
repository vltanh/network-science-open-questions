module

public import Broom.Costs

@[expose] public section
open Finset
noncomputable section

namespace Broom

lemma ratioBounds {x : ℝ} (hx : 2 ≤ x) (j : ℕ) :
    0 ≤ pathRatio x j ∧ pathRatio x j < 1 := by
  induction j with
  | zero => simp [pathRatio]
  | succ j ih =>
    have h : 1 < x - pathRatio x j := by linarith [ih.2]
    rw [pathRatio]
    exact ⟨(one_div_pos.mpr (zero_lt_one.trans h)).le,
      (div_lt_one (zero_lt_one.trans h)).mpr h⟩

lemma ratioDenom {x : ℝ} (hx : 2 ≤ x) (j : ℕ) : 0 < x - pathRatio x j := by
  linarith [(ratioBounds hx j).2]

lemma ratioStep {x : ℝ} (hx : 2 ≤ x) (j : ℕ) :
    pathRatio x (j+1) * (x - pathRatio x j) = 1 := by
  rw [pathRatio, div_mul_cancel₀ _ (ratioDenom hx j).ne']

lemma deepSucc (x : ℝ) (j : ℕ) : pathDeep x (j+1) = pathRatio x (j+1) * pathMass x j := by
  rw [pathDeep, pathMass]
  ring

lemma rayParameter {x : ℝ} (hx : 2 < x) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ x = q + 1/q := by
  let s := Real.sqrt (x^2 - 4)
  have hs : s^2 = x^2-4 := Real.sq_sqrt (by nlinarith)
  have sp : 0 ≤ s := Real.sqrt_nonneg _
  have lo : 0 < (x-s)/2 := by nlinarith
  have hi : (x-s)/2 < 1 := by nlinarith
  refine ⟨(x-s)/2, lo, hi, ?_⟩
  rw [← sub_eq_iff_eq_add', eq_div_iff lo.ne']
  nlinarith

lemma rayX {q : ℝ} (hq : 0 < q) (hu : q < 1) : 2 < q + 1/q := by
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ hq]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hu)]

/-- The rational path formulas in the parameter q. See `lem:paths`. -/
theorem pathClosed (q : ℝ) (hq : 0 < q) (hu : q < 1) (j : ℕ) :
    pathRatio (q + 1/q) j = q*(1-q^(2*j))/(1-q^(2*j+2)) ∧
    pathMass (q + 1/q) j = q*(1-q^j)/((1-q)*(1+q^(j+1))) := by
  have pos : ∀ k : ℕ, 0 < 1 - q^(2*k+2) := fun k =>
    sub_pos.mpr (pow_lt_one₀ hq.le hu (by omega))
  have d : 0 < 1-q := sub_pos.mpr hu
  induction j with
  | zero => simp [pathRatio, pathMass]
  | succ j ih =>
    have pr := pos j
    have pn := pos (j+1)
    have r : pathRatio (q + 1/q) (j+1) =
        q*(1-q^(2*(j+1)))/(1-q^(2*(j+1)+2)) := by
      rw [pathRatio]
      apply (div_eq_iff (ratioDenom (rayX hq hu).le j).ne').mpr
      rw [ih.1]
      field_simp
      ring
    refine ⟨r, ?_⟩
    rw [pathMass, r, ih.2]
    field_simp
    ring

/-- The limiting path formulas at the spectral boundary. See `lem:paths`. -/
theorem pathBoundary (j : ℕ) :
    pathRatio 2 j = (j : ℝ)/(j+1) ∧ pathMass 2 j = (j : ℝ)/2 := by
  induction j with
  | zero => simp [pathRatio, pathMass]
  | succ j ih =>
    have r : pathRatio 2 (j+1) = ((j+1 : ℕ) : ℝ) / (((j+1 : ℕ) : ℝ)+1) := by
      rw [pathRatio]
      apply (div_eq_iff (ratioDenom le_rfl j).ne').mpr
      rw [ih.1]
      push_cast
      field_simp
      ring
    refine ⟨r, ?_⟩
    rw [pathMass, r, ih.2]
    push_cast
    field_simp
    ring


lemma ratioStrict {x : ℝ} (hx : 2 ≤ x) : StrictMono (pathRatio x) := by
  apply strictMono_nat_of_lt_succ
  intro j
  induction j with
  | zero =>
    rw [pathRatio]
    exact one_div_pos.mpr (ratioDenom hx 0)
  | succ j ih =>
    rw [pathRatio, pathRatio]
    exact one_div_lt_one_div_of_lt (ratioDenom hx (j+1)) (by linarith)

lemma massNonneg {x : ℝ} (hx : 2 ≤ x) (j : ℕ) : 0 ≤ pathMass x j := by
  induction j with
  | zero => simp [pathMass]
  | succ j ih =>
    rw [pathMass]
    exact mul_nonneg (ratioBounds hx _).1 (add_nonneg zero_le_one ih)

lemma massStrict {x : ℝ} (hx : 2 ≤ x) : StrictMono (pathMass x) := by
  apply strictMono_nat_of_lt_succ
  intro j
  induction j with
  | zero =>
    simpa [pathMass, pathRatio] using ratioStrict hx (show 0 < 1 by decide)
  | succ j ih =>
    rw [pathMass, pathMass]
    exact mul_lt_mul_of_pos' (ratioStrict hx (Nat.lt_succ_self _))
      (add_lt_add_right ih 1) (by linarith [massNonneg hx j])
      (by rw [pathRatio]; exact one_div_pos.mpr (ratioDenom hx _))

private lemma ratioConcave {x : ℝ} (hx : 2 ≤ x) :
    StrictAnti (fun i => pathRatio x (i+1) - pathRatio x i) := by
  apply strictAnti_nat_of_succ_lt
  intro j
  have id : pathRatio x (j+2) - pathRatio x (j+1) =
      pathRatio x (j+2) * pathRatio x (j+1) * (pathRatio x (j+1) - pathRatio x j) := by
    linarith [congrArg (fun z => pathRatio x (j+2)*z) (ratioStep hx j),
      congrArg (fun z => pathRatio x (j+1)*z) (ratioStep hx (j+1))]
  rw [id]
  have e := mul_lt_mul_of_pos_right (ratioBounds hx (j+2)).2
    (show 0 < pathRatio x (j+1) by rw [pathRatio]; exact one_div_pos.mpr (ratioDenom hx j))
  rw [one_mul] at e
  exact mul_lt_of_lt_one_left (sub_pos.mpr (ratioStrict hx (Nat.lt_succ_self _)))
    (e.trans (ratioBounds hx _).2)

private lemma massConcave {x : ℝ} (hx : 2 ≤ x) :
    Antitone (fun i => pathMass x (i+1) - pathMass x i) := by
  apply antitone_nat_of_succ_le
  intro j
  rcases hx.eq_or_lt with h|h
  · subst x
    simp only [(pathBoundary _).2, Nat.cast_add, Nat.cast_one]
    linarith
  obtain ⟨q, hq, hu, rfl⟩ := rayParameter h
  have d : 0 < 1-q := sub_pos.mpr hu
  have inc : pathMass (q+1/q) (j+2) - pathMass (q+1/q) (j+1) =
      q * (1+q^(j+1)) / (1+q^(j+3)) *
        (pathMass (q+1/q) (j+1) - pathMass (q+1/q) j) := by
    simp only [(pathClosed q hq hu _).2]
    field_simp
    ring
  rw [inc]
  apply mul_le_of_le_one_left (sub_nonneg.mpr ((massStrict hx) (Nat.lt_succ_self j)).le)
  rw [div_le_one (by positivity)]
  have t : 0 < 1-q^(j+2) := sub_pos.mpr (pow_lt_one₀ hq.le hu (by omega))
  linarith [show 0 < (1-q)*(1-q^(j+2)) by positivity,
    show q^(j+3) = q*q^(j+2) by ring,
    show q^(j+2) = q*q^(j+1) by ring]

/-- The path sequences increase with nonincreasing increments. See `lem:paths`. -/
theorem pathIncrements (x : ℝ) (hx : 2 ≤ x) :
    StrictMono (pathRatio x) ∧ StrictMono (pathMass x) ∧
    StrictAnti (fun i => pathRatio x (i+1) - pathRatio x i) ∧
    Antitone (fun i => pathMass x (i+1) - pathMass x i) := by
  exact ⟨ratioStrict hx, massStrict hx, ratioConcave hx, massConcave hx⟩

/-- Strict decrease of the increments forces strict subadditivity for positive inputs.
See `lem:merge`. -/
theorem strictMerge (f : ℕ → ℝ) (hz : f 0 = 0)
    (hd : StrictAnti (fun i => f (i+1) - f i))
    (i j : ℕ) (hi : 0 < i) (hj : 0 < j) : f (i+j) < f i + f j := by
  cases j with
  | zero => omega
  | succ j =>
    have h := hd (show j < i+j by omega)
    dsimp at h
    rw [← Nat.add_assoc]
    linarith [merge f hz hd.antitone i j]

/-- The path recurrences supply the profile and the strict concavity of its gain.
See `lem:paths`. -/
theorem pathProfile (x : ℝ) (hx : 2 ≤ x) :
    Profile x (pathRatio x) (pathMass x) ∧
    StrictAnti (fun i => gain (pathRatio x) (i+1) - gain (pathRatio x) i) := by
  obtain ⟨_, _, hr, hh⟩ := pathIncrements x hx
  have rz : pathRatio x 0 = 0 := rfl
  have hz : pathMass x 0 = 0 := rfl
  refine ⟨⟨rz, hz, fun i => (ratioBounds hx i).1, massNonneg hx,
    merge _ rz hr.antitone, merge _ hz hh, ratioStep hx, fun _ => rfl⟩, ?_⟩
  intro i j hij
  have h := hr (Nat.succ_lt_succ hij)
  dsimp [gain] at *
  linarith

end Broom
