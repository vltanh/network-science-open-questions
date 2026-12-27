module

public import PairedConcor.Limit

@[expose] public section
open Finset Filter Topology
open scoped Matrix
noncomputable section

namespace PairedConcor

variable {I : Type} [Fintype I] {R : Matrix I I ℝ}

variable {s : I → ℝ}

omit [Fintype I] in
lemma signed_sq (hs : Signs s) (R : Matrix I I ℝ) (i j : I) :
    (s i * s j * R i j) ^ 2 = R i j ^ 2 := by
  simp only [mul_pow, hs i, hs j, one_mul]

lemma signed_le (hs : Signs s) (h : Corr R) (i j : I) : s i * s j * R i j ≤ 1 := by
  nlinarith [signed_sq hs R i j, h.sq_le i j]

private lemma signed_scalar {u v δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ u) (hv : δ ≤ v)
    (hu' : u ≤ 1) (hv' : v ≤ 1) :
    δ * (u ^ 2 + v ^ 2) ≤ (1 + δ ^ 2) * (u * v) := by
  have h1 : 0 ≤ u - δ * v := by nlinarith
  have h2 : 0 ≤ v - δ * u := by nlinarith
  nlinarith [mul_nonneg h1 h2]

/-- A lower bound on the signed entries improves under normalized squaring.
See `lem:angle`. -/
theorem signed_lower (h : Corr R) (hs : Signs s)
    {δ : ℝ} (hd : 0 ≤ δ) (hl : ∀ i j, δ ≤ s i * s j * R i j) (i j : I) :
    2 * δ / (1 + δ ^ 2) ≤ s i * s j * cosine R i j := by
  have pc : δ * (mass R i + mass R j) ≤ (1 + δ ^ 2) * (s i * s j * cross R i j) := by
    rw [mass_eq, mass_eq, ← sum_add_distrib, cross]
    simp only [mul_sum]
    apply sum_le_sum
    intro k _
    have hu := signed_scalar hd (hl k i) (hl k j) (signed_le hs h k i) (signed_le hs h k j)
    rw [signed_sq hs, signed_sq hs] at hu
    have he : s k * s i * R k i * (s k * s j * R k j) = s i * s j * (R k i * R k j) := by
      linear_combination (s i * s j * R k i * R k j) * hs k
    rwa [he] at hu
  have hb : 0 < √(mass R i) * √(mass R j) :=
    mul_pos (Real.sqrt_pos.mpr (h.pos i)) (Real.sqrt_pos.mpr (h.pos j))
  have hm : 2 * (√(mass R i) * √(mass R j)) ≤ mass R i + mass R j := by
    nlinarith [Real.sq_sqrt (h.pos i).le, Real.sq_sqrt (h.pos j).le,
      sq_nonneg (√(mass R i) - √(mass R j))]
  rw [cosine, Matrix.of_apply, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hb]
  linarith [mul_le_mul_of_nonneg_left hm hd]

/-- On a signed positive region, the maximal error squares at each step.
See `cor:rate`. -/
theorem signed_rate (h : Corr R) (hs : Signs s) {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    (hl : ∀ i j, 1 - e ≤ s i * s j * R i j) (t : ℕ) (i j : I) :
    1 - e ^ (2 ^ t : ℕ) ≤ s i * s j * (cosine^[t] R) i j := by
  induction t generalizing i j with
  | zero => simpa using hl i j
  | succ t ih =>
    let a := e ^ (2 ^ t : ℕ)
    have ha : a ≤ 1 := pow_le_one₀ he he'
    rw [Function.iterate_succ_apply', pow_succ, pow_mul]
    apply le_trans _ (signed_lower (h.iter t) hs (sub_nonneg.mpr ha) ih i j)
    change 1 - a ^ 2 ≤ 2 * (1 - a) / (1 + (1 - a) ^ 2)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg (1-a))]

variable [Nonempty I]

private lemma positive_limit (h : Corr R) (hs : Signs s) {S : Matrix I I ℝ}
    (hl : Geometric (fun t => cosine^[t] R) S) (hpos : ∀ i j, 0 < s i * s j * R i j) :
    S = pattern s := by
  obtain ⟨⟨a,b⟩,_,hb⟩ := exists_min_image univ
    (fun p : I × I => s p.1 * s p.2 * R p.1 p.2) univ_nonempty
  let e := 1 - s a * s b * R a b
  have he : 0 ≤ e := sub_nonneg.mpr (signed_le hs h a b)
  have he' : e < 1 := sub_lt_self _ (hpos a b)
  have hmin : ∀ i j, 1 - e ≤ s i * s j * R i j := by
    intro i j
    dsimp only [e]
    rw [sub_sub_cancel]
    exact hb (i,j) (mem_univ _)
  have hpow : Tendsto (fun t : ℕ => e ^ (2 ^ t : ℕ)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one he he').comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
  ext i j
  have hi := (hl.1 i j).const_mul (s i * s j)
  have hs1 : 1 ≤ s i * s j * S i j := by
    have hle := le_of_tendsto_of_tendsto'
      (tendsto_const_nhds.sub hpow) hi (fun t => signed_rate h hs he he'.le hmin t i j)
    simpa using hle
  have hs2 := le_of_tendsto hi
    (Eventually.of_forall fun t => signed_le hs (h.iter t) i j)
  have heq := le_antisymm hs2 hs1
  have hp : (s i * s j) ^ 2 = 1 := by rw [mul_pow, hs i, hs j, one_mul]
  change S i j = s i * s j
  linear_combination (s i * s j) * heq - (S i j) * hp

/-- Convergence to a particular sign pattern is equivalent to a finite
strict sign test. See `thm:test`. -/
theorem cosine_sign (h : Corr R) (hs : Signs s) :
    Geometric (fun t => cosine^[t] R) (pattern s) ↔
      ∃ t : ℕ, ∀ i j, 0 < s i * s j * (cosine^[t] R) i j := by
  constructor
  · intro hl
    apply Eventually.exists (f := atTop)
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hp : 0 < s i * s j * pattern s i j := by
      change 0 < s i * s j * (s i * s j)
      rw [← sq, mul_pow, hs i, hs j, one_mul]
      exact zero_lt_one
    exact ((hl.1 i j).const_mul (s i * s j)).eventually_const_lt hp
  · rintro ⟨k,hk⟩
    obtain ⟨S,_,_,hl⟩ := cosine_convergence h
    obtain ⟨U,_,_,hu⟩ := cosine_convergence (h.iter k)
    have he : S = U := by
      ext i j
      have he' : Tendsto (fun t => cosine^[t+k] R i j) atTop (𝓝 (S i j)) :=
        (hl.1 i j).comp (tendsto_add_atTop_nat k)
      simp only [Function.iterate_add_apply] at he'
      exact tendsto_nhds_unique he' (hu.1 i j)
    exact (he.trans (positive_limit (h.iter k) hs hu hk)) ▸ hl

end PairedConcor
