module

public import PairedConcor.Box

@[expose] public section
open Finset Filter Topology
open scoped Matrix
noncomputable section

namespace PairedConcor

variable {I : Type} [Fintype I] {R : Matrix I I ℝ}

lemma floor_iff {d r : ℝ} (hd : 0 ≤ d) : r ≤ balancedFloor d ↔
    r*(1+d^2) ≤ 2*d ∧ r*(11*d^2+2*d+3) ≤ 7*d^2+10*d-1 := by
  rw [balancedFloor, le_min_iff, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]

lemma floor_le_one (d : ℝ) : balancedFloor d ≤ 1 := by
  apply (min_le_left _ _).trans
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (1-d)]

lemma le_floor {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1)
    (hg : 0 ≤ 11*d^2 + 6*d - 1) : d ≤ balancedFloor d := by
  rw [floor_iff hd]
  have hq := sub_nonneg.mpr hu
  constructor
  · linarith only [mul_nonneg hd (sub_nonneg.mpr (pow_le_one₀ hd hu (n := 2)))]
  · linarith only [mul_nonneg hq hg]

variable [Nonempty I] {s : I → ℝ}

omit [Nonempty I] in
private lemma signed_one (h : Corr R) (hs : Signs s) (hb : ∑ i, s i = 0)
    (hl : ∀ i j, 1 ≤ s i * s j * R i j) (i j : I) :
    1 ≤ s i * s j * pearson R i j := by
  have he : ∀ k l, R k l = s k * s l := by
    intro k l
    have ha := le_antisymm (signed_le hs h k l) (hl k l)
    have hp : (s k * s l) ^ 2 = 1 := by rw [mul_pow, hs k, hs l, one_mul]
    linear_combination (s k * s l) * ha - (R k l) * hp
  have hc : Centered R := fun j => by simp only [he, ← sum_mul, hb, zero_mul]
  rw [hc.same]
  convert signed_lower h hs zero_le_one hl i j using 1
  norm_num

/-- A universal lower bound on all signed entries in a balanced Pearson
step. See `thm:balancedStep`. -/
theorem balanced_step (h : Corr R)
    (hs : Signs s) (hb : ∑ i, s i = 0)
    {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) (hg : 0 ≤ 7*d^2 + 10*d - 1)
    (hl : ∀ i j, d ≤ s i * s j * R i j) :
    Valid R ∧ ∀ i j, balancedFloor d ≤ s i * s j * pearson R i j := by
  have hv := valid_of_signed hb hd hl
  refine ⟨hv, fun i j => ?_⟩
  rcases hu.eq_or_lt with he|hu'
  · subst d
    exact (floor_le_one _).trans (signed_one h hs hb hl i j)
  have hr : 0 ≤ balancedFloor d :=
    le_min (by positivity) (div_nonneg hg (by positivity))
  have ht : ∀ j k, d ≤ aligned s R j k ∧ aligned s R j k ≤ 1 :=
    fun j k => ⟨hl k j, signed_le hs h k j⟩
  obtain ⟨h₁,h₂⟩ := (floor_iff hd.le).mp (le_refl (balancedFloor d))
  have hq := box_bound hs hb hd.le hu' hr (floor_le_one d) h₁ h₂ (ht i) (ht j)
  rw [aligned_mass hs, aligned_mass hs, aligned_cross hs] at hq
  have ham : 2 * (√(mass (center R) i) * √(mass (center R) j)) ≤
      mass (center R) i + mass (center R) j := by
    nlinarith [Real.sq_sqrt (hv i).le, Real.sq_sqrt (hv j).le,
      sq_nonneg (√(mass (center R) i) - √(mass (center R) j))]
  have hden := mul_pos (Real.sqrt_pos.mpr (hv i)) (Real.sqrt_pos.mpr (hv j))
  rw [pearson, cosine, Matrix.of_apply, ← mul_div_assoc, le_div_iff₀ hden]
  linarith only [hq, mul_le_mul_of_nonneg_left ham hr]

private lemma growth {k d : ℝ} (hk : 0 < k) (hd : k ≤ d) (hu : d ≤ 1)
    (hg : 32*k ≤ 11*d^2 + 6*d - 1) : d + k * (1-d) ≤ balancedFloor d := by
  have hd' := hk.le.trans hd
  have hq := sub_nonneg.mpr hu
  have hp : d^2 ≤ 1 := pow_le_one₀ hd' hu
  rw [floor_iff hd']
  constructor
  · have he : k*(1+d^2) ≤ d*(1+d) :=
      mul_le_mul hd (by nlinarith) (by positivity) hd'
    linarith only [mul_le_mul_of_nonneg_left he hq]
  · have he : k*(11*d^2+2*d+3) ≤ 11*d^2+6*d-1 := by
      linarith only [hg, mul_le_mul_of_nonneg_left
        (show 11*d^2+2*d+3 ≤ 32 by linarith) hk.le]
    linarith only [mul_le_mul_of_nonneg_left he hq]

/-- A geometric basin of attraction for balanced sign patterns in
ordinary Pearson iteration. See `thm:basin`. -/
theorem balanced_convergence (h : Corr R)
    (hs : Signs s) (hb : ∑ i, s i = 0)
    {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) (hg : 0 < 11*d^2 + 6*d - 1)
    (hl : ∀ i j, d ≤ s i * s j * R i j) :
    (∀ t : ℕ, Valid (pearson^[t] R)) ∧ Geometric (fun t => pearson^[t] R) (pattern s) := by
  let k := (11*d^2+6*d-1)/32
  have hk : 0 < k := by dsimp [k]; linarith
  have hk' : k < 1 := by dsimp [k]; nlinarith
  have hkd : k ≤ d := by dsimp [k]; nlinarith
  let r := 1-k
  have hr : 0 < r := sub_pos.mpr hk'
  have hr' : r < 1 := sub_lt_self _ hk
  let a := fun t : ℕ => 1 - (1-d)*r^t
  have ha : ∀ t, d ≤ a t := fun t => by
    dsimp [a]
    linarith [mul_le_mul_of_nonneg_left (pow_le_one₀ hr.le hr'.le (n := t)) (sub_nonneg.mpr hu)]
  have hau : ∀ t, a t ≤ 1 := fun t =>
    sub_le_self _ (mul_nonneg (sub_nonneg.mpr hu) (pow_nonneg hr.le _))
  have hga : ∀ t, 32*k ≤ 11*(a t)^2+6*a t-1 := fun t => by
    dsimp [k]
    nlinarith [ha t]
  have horb : ∀ t : ℕ, Corr (pearson^[t] R) ∧
      ∀ i j, a t ≤ s i*s j*(pearson^[t] R) i j := by
    intro t
    induction t with
    | zero => exact ⟨h, by simpa [a] using hl⟩
    | succ t ih =>
      have hga' : 0 ≤ 11*(a t)^2+6*a t-1 := by linarith [hga t]
      have hv : 0 ≤ 7*(a t)^2+10*a t-1 := by
        nlinarith [mul_nonneg (hd.le.trans (ha t)) (sub_nonneg.mpr (hau t))]
      have hb' := balanced_step ih.1 hs hb (hd.trans_le (ha t)) (hau t) hv ih.2
      have hg' := growth hk (hkd.trans (ha t)) (hau t) (hga t)
      have he : a (t+1) = a t + k*(1-a t) := by dsimp [a,r]; rw [pow_succ]; ring
      rw [Function.iterate_succ_apply']
      exact ⟨hb'.1.corr, fun i j => he.trans_le (hg'.trans (hb'.2 i j))⟩
  have he : ∀ (t : ℕ) i j,
      |(pearson^[t] R) i j - pattern s i j| ≤ (1-d)*r^t := by
    intro t i j
    have hs' : |s i * s j| = 1 := by
      have hp : (s i*s j)^2 = 1 := by rw [mul_pow, hs i, hs j, one_mul]
      nlinarith [sq_abs (s i*s j), abs_nonneg (s i*s j)]
    have hl' := (horb t).2 i j
    have hu' := signed_le hs (horb t).1 i j
    rw [← one_mul |(pearson^[t] R) i j - pattern s i j|, ← hs', ← abs_mul, mul_sub,
      pattern, Matrix.of_apply, ← sq, mul_pow, hs i, hs j, one_mul, abs_of_nonpos (by linarith)]
    dsimp [a] at hl'
    rw [hs']
    linarith
  refine ⟨fun t => valid_of_signed hb (hd.trans_le (ha t)) (horb t).2,
    ?_, 1-d, r, sub_nonneg.mpr hu, hr, hr', he⟩
  intro i j
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun t => he t i j)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul (1-d))

end PairedConcor
