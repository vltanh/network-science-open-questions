module

public import StarClock.Root

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarClock

variable {V : Type} [Fintype V]

private lemma bounds (k l D c t a : ℝ) (hk : 1 ≤ k) (hl : 1 ≤ l) (hd : l < D)
    (hc : 0 < c) (hs : D+l ≤ c*(k+l)) (ht : 1 < t) (ha : 0 < a)
    (he : (k+l)*t^2-(k+1)*(D+l)*t+(k+1)*D = a*(1-l)) :
    let δ := 1-root k l D
    1/((k+1)*c) < δ ∧ δ ≤ 1/t ∧ (δ = 1/t ↔ l = 1) := by
  obtain ⟨_,hu,hb,_,hgap⟩ := rootFacts k l D (by linarith) hl hd
  let b := root k l D
  let δ := 1-b
  have hδ : 0 < δ := sub_pos.mpr hb
  have ht' : 0 < t := by linarith
  have hk' : 0 < k := by linarith
  have hd' : 0 < D := by linarith
  have hp : 0 < k+l := by linarith
  have hlow : 1/((k+1)*c) < δ := by
    apply (div_lt_iff₀ (by positivity)).2
    apply lt_of_mul_lt_mul_right _ hp.le
    have hlt : D+l-D*δ < c*(k+l) := lt_of_lt_of_le (sub_lt_self _ (by positivity)) hs
    rw [one_mul,show δ*((k+1)*c)*(k+l) = (k+1)*δ*(c*(k+l)) by ring]
    exact lt_of_eq_of_lt hgap.symm (mul_lt_mul_of_pos_left hlt (by positivity))
  let m := (k+1)*(D*(t-1)+t*(D*b-(D-l)))
  have hm : 0 < m := mul_pos (by positivity)
    (add_pos_of_pos_of_nonneg (mul_pos hd' (sub_pos.mpr ht)) (mul_nonneg ht'.le hu))
  have hstep : (t*δ-1)*m = a*(1-l) := by
    change (k+1)*δ*(D+l-D*δ) = k+l at hgap
    dsimp only [m,δ] at hgap ⊢
    linarith only [he,congrArg (fun z : ℝ => z * t^2) hgap]
  refine ⟨hlow,(le_div_iff₀ ht').2 ?_,?_⟩
  · change δ * t ≤ 1
    by_contra! hg
    have hh := mul_pos (by linarith : 0 < t*δ-1) hm
    rw [hstep] at hh
    exact hh.not_ge (mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith))
  · change δ = 1/t ↔ l = 1
    rw [eq_div_iff ht'.ne']
    constructor
    · intro h
      have hz : a*(1-l) = 0 := by rw [← hstep,mul_comm t,h]; ring
      linarith [(mul_eq_zero.mp hz).resolve_left ha.ne']
    · intro h
      have hz : (t*δ-1)*m = 0 := hstep.trans (by rw [h]; ring)
      linarith [(mul_eq_zero.mp hz).resolve_right hm.ne']

/-- Degree selection has a gap asymptotic to the reciprocal of twice the particle count. See `thm:degree`. -/
theorem degreeGap (k l : ℝ) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    let δ := 1-root k l (l+2*k)
    1/(2*(k+1)) < δ ∧ δ ≤ 1/(2*k+1) ∧ (δ = 1/(2*k+1) ↔ l = 1) := by
  have h := bounds k l (l+2*k) 2 (2*k+1) k hk hl (by linarith) (by norm_num)
    (by linarith) (by linarith) (by linarith) (by ring)
  rwa [mul_comm (k+1) 2] at h

/-- Uniform particle selection has a gap asymptotic to the inverse square particle count. See `thm:particle`. -/
theorem particleGap (k l : ℝ) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    let δ := 1-root k l ((k+1)*(k+l))
    1/((k+1)*(k+2)) < δ ∧ δ ≤ 1/(k+1)^2 ∧ (δ = 1/(k+1)^2 ↔ l = 1) := by
  have hk' : 0 < k := by linarith
  exact bounds k l ((k+1)*(k+l)) (k+2) ((k+1)^2) ((k+1)^2*k) hk hl (by nlinarith)
    (by linarith) (by linarith) (by nlinarith) (by positivity) (by ring)

end StarClock
