module

public import Broom.DegreeSix

@[expose] public section
open Finset
noncomputable section

namespace Broom

variable {n d : ℕ} {x S : ℝ}

lemma Forest.nonneg {p a s : ℝ} {k m : ℕ} (F : Forest x p k m a s) :
    0 ≤ a ∧ 0 ≤ s := by
  induction F with
  | nil => simp
  | cons _ h _ _ _ i j => exact ⟨add_nonneg h j.1, add_nonneg (add_nonneg i.1 i.2) j.2⟩

lemma RootData.base (R : RootData n d x S) : 1+x ≤ S := by
  linarith [R.forest.nonneg.2]

lemma RootData.weak (R : RootData n d x S) :
    (((d-1 : ℕ) : ℝ) / max 2 x + pathRatio (max 2 x) (n-d) ≤ x) ∧
      pathRatio (max 2 x) 2 * pathMass (max 2 x) (n-d-1) ≤ S-1-x := by
  have hd := R.degree
  have hn := R.size
  have f := R.forest
  have e : Forest (max 2 x) 1 ((d-1)+1) (n-d-1) x (S-1-x) := by
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have t := rootCosts (max 2 x) (le_max_left _ _) _ _ _ _ e
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ n-d)] at t

lemma RootData.spectral (R : RootData n d x S) (hx : 2 ≤ x) :
    ((d-1 : ℕ) : ℝ) / x + pathRatio x (n-d) ≤ x := by
  simpa only [max_eq_right hx] using R.weak.1

lemma RootData.strict (R : RootData n d x S) (hx : 2 ≤ x) (h : d+1 < n) :
    (d : ℝ) < x^2 := by
  have hd := R.degree
  have lower := R.spectral hx
  have lt := ratioStrict hx (show 1 < n-d by omega)
  have h1 : pathRatio x 1 = 1/x := by simp [pathRatio]
  rw [h1] at lt
  have b : ((d-1 : ℕ) : ℝ)/x + 1/x < x := by linarith
  rw [← add_div, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, sub_add_cancel,
    div_lt_iff₀ R.pos, ← sq] at b
  exact b

lemma pathCostMonotone {x : ℝ} (hx : 2 ≤ x) : Monotone (fun j => pathCost j x) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [pathCost, pathCost, deepSucc]
  apply add_le_add_right
  cases i with
  | zero => simp [pathDeep, pathRatio, pathMass]
  | succ i =>
    rw [deepSucc]
    exact mul_le_mul ((ratioStrict hx).monotone (by omega)) ((massStrict hx).monotone (by omega))
      (massNonneg hx _) (ratioBounds hx _).1

lemma RootData.strong (R : RootData n d x S) (hx : Real.sqrt 5 ≤ x) :
    pathCost (n-d) x ≤ S := by
  have hd := R.degree
  have hn := R.size
  have f := R.forest
  rw [max_eq_right (cutoff.le.trans hx)] at f
  have e : Forest x 1 ((d-1)+1) (n-d-1) x (S-1-x) := by
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have t := strongRootCosts x hx _ _ _ _ e
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n-d)] at t
  rw [pathCost]
  linarith

lemma RootData.lengthBound (R : RootData n d x S) (hx : Real.sqrt 5 ≤ x) {j : ℕ}
    (hj : j ≤ n-d) : pathCost j x ≤ S :=
  (pathCostMonotone (cutoff.le.trans hx) hj).trans (R.strong hx)

lemma RootData.cutoffBound (R : RootData n d x S) (hx : 2 ≤ x) {j : ℕ}
    (hj : j ≤ n-d-1) : 1+x+pathRatio x 2*pathMass x j ≤ S := by
  have b := R.weak.2
  rw [max_eq_right hx] at b
  linarith [mul_le_mul_of_nonneg_left ((massStrict hx).monotone hj) (ratioBounds hx 2).1]

lemma RootData.lowerRadius (R : RootData n d x S) (h : d+1 < n) (hx : 2 ≤ x)
    {a : ℝ} (ha : 2 ≤ a) (hb : a < ((d-1 : ℕ) : ℝ)/a + pathRatio a 2) : a < x := by
  by_contra! hxa
  have m := (pathAntitone 2).1 hx ha hxa
  have t := (ratioStrict hx).monotone (show 2 ≤ n-d by omega)
  have b := div_le_div₀ (Nat.cast_nonneg (d-1)) le_rfl R.pos hxa
  linarith [R.spectral hx]

lemma endpointIncreasing {j : ℕ} (hj : 2 ≤ j) :
    StrictMonoOn (pathCost j) (Set.Ici (5/2)) := by
  obtain ⟨μ, h, k, e, _⟩ := degreeSixRoot j hj
  exact (feasibleIncreasing j hj μ (by linarith) e).mono (Set.Ici_subset_Ici.mpr k.le)

/-- At order nine the broom beats the star. See `lem:exclude`. -/
theorem upperAtNine (μ : ℝ) (hm : 2 ≤ μ) (he : μ = 5/μ + pathRatio μ 3) :
    pathCost 3 μ < 1 + Real.sqrt 8 := by
  have up : μ < 999/400 := by
    by_contra! h
    have r := rootOrder (show (2 : ℝ) ≤ 999/400 by norm_num) h 3
    have b : 5/(999/400) + pathRatio (999/400) 3 < 999/400 := by norm_num [pathRatio]
    linarith
  have t := feasibleIncreasing 3 (by decide) μ hm he le_rfl up.le up
  have b : pathCost 3 (999/400) < 957/250 := by
    norm_num [pathCost, pathDeep, pathRatio, pathMass]
  have u : (707/250 : ℝ) < Real.sqrt 8 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

end Broom
