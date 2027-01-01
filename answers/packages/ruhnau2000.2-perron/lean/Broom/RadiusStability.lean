module

public import Broom.RootBounds

@[expose] public section
noncomputable section

namespace Broom

variable {n d : ℕ} {x S q : ℝ}

private lemma massTest (R : RootData n d x S) (hn : 10 ≤ n-d-1)
    {y : ℝ} (hy : max 2 x ≤ y) :
    1 + x + pathRatio y 2 * pathMass y 10 ≤ S := by
  have a : 2 ≤ max 2 x := le_max_left _ _
  have b := a.trans hy
  have r := (pathAntitone 2).1 a b hy
  have m := ((pathAntitone 10).2.1 a b hy).trans ((massStrict a).monotone hn)
  linarith only [mul_le_mul r m (massNonneg b 10) (ratioBounds a 2).1, R.weak.2]

private lemma largeRadius (R : RootData n d x S) (hn : 10 ≤ n-d-1)
    (hs : S ≤ 4 + 1/1000) : 9/4 < x := by
  by_contra! h
  by_cases k : x ≤ 2
  · have b := massTest R hn (max_le le_rfl k)
    norm_num [pathRatio, pathMass] at b
    linarith [R.pos]
  by_cases l : x ≤ 11/5
  · have b := massTest R hn (max_le (by norm_num) l)
    norm_num [pathRatio, pathMass] at b
    linarith
  have b := massTest R hn (max_le (by norm_num) h)
  norm_num [pathRatio, pathMass] at b
  linarith

private lemma truncation (hq : 0 < q) (hu : q ≤ 2/3) (j : ℕ) :
    q^2/(1-q) - pathDeep (q+1/q) j ≤ 4 * (2/3)^j := by
  have up : q < 1 := by linarith
  have p := sub_pos.mpr up
  have b : q/(1-q) - pathMass (q+1/q) j ≤ 4*q^j := by
    rw [(pathClosed q hq up j).2, pow_succ]
    have e : q * (1+q) ≤ 4*(1-q) := by nlinarith
    have a := mul_le_mul_of_nonneg_right e (pow_nonneg hq.le j)
    have u : 0 ≤ (1-q)*q*(q^j)^2 := by positivity
    field_simp
    linarith only [a,u]
  have u : q^2/(1-q) = q/(1-q) - q := by field_simp; ring
  rw [u, pathDeep]
  linarith only [pow_le_pow_left₀ hq.le hu j, b, ratioBelowRay hq up j]

private lemma squareGap (hq : 1/4 ≤ q) (hu : q < 1) :
    (q + 1/q - 5/2)^2 ≤ 16 * ((2*q-1)^2/(q*(1-q))) := by
  have h : 0 < q := by linarith
  have p := sub_pos.mpr hu
  have a : (q + 1/q - 5/2)^2 = (2*q-1)^2*(q-2)^2/(4*q^2) := by
    field_simp
    ring
  rw [a]
  have e : (q-2)^2*(1-q) ≤ 64*q := by
    have t : (q-2)^2 ≤ 4 := by nlinarith
    nlinarith [mul_nonneg h.le (sq_nonneg (q-2))]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg (2*q-1))]

lemma finiteGap (R : RootData n d x S) (hn : 10 ≤ n-d-1)
    (hs : S ≤ 4 + 1/1000) :
    (x - 5/2)^2 ≤ 16 * (S-4 + 4 * (2/3)^(n-d)) := by
  have h := largeRadius R hn hs
  have t : Real.sqrt 5 ≤ x := by
    apply le_trans _ h.le
    rw [Real.sqrt_le_iff]
    norm_num
  have b := R.strong t
  obtain ⟨q,hq,hu,rfl⟩ := rayParameter (show 2 < x by linarith)
  have lo : 1/4 ≤ q := by
    by_contra! lt
    linarith [rayOrder hq lt.le (by norm_num), R.base]
  have up : q ≤ 2/3 := by
    by_contra! lt
    linarith [rayOrder (show (0:ℝ) < 2/3 by norm_num) lt.le hu]
  rw [pathCost] at b
  linarith only [b, truncation hq up (n-d), squareGap lo hu, limitCost q hq hu]

/-- Near the threshold, the spectral parameter approaches 5/2 uniformly over
all the feasible rooted data of sufficiently large order. See `lem:radius`. -/
theorem radiusStability (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ (n d : ℕ) (x S : ℝ), RootData n d x S →
      N ≤ n → S ≤ 4 + δ → |x - 5/2| < ε := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 2/3 by norm_num) (by norm_num)
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.1
    (t.eventually (gt_mem_nhds (show 0 < ε^2/128 by positivity)))
  refine ⟨k+27, min (1/1000) (ε^2/32), by positivity, ?_⟩
  intro n d x S R hn hs
  have u : S ≤ 4 + 1/1000 := hs.trans (by gcongr; exact min_le_left _ _)
  have dx : (d : ℝ) ≤ 16 := by nlinarith [R.square, R.pos, R.base]
  have l : d ≤ 16 := by exact_mod_cast dx
  have f := finiteGap R (by omega) u
  have b : (2/3:ℝ)^(n-d) < ε^2/128 := hk (n-d) (by omega)
  have v : S ≤ 4 + ε^2/32 := hs.trans (by gcongr; exact min_le_right _ _)
  have e : (x-5/2)^2 < ε^2 := by linarith only [f,b,v]
  exact (sq_lt_sq.mp e).trans_eq (abs_of_pos hε)

end Broom
