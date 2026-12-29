module

public import StarClock.Contrast

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarClock

variable {V : Type} [Fintype V]

/-- The larger root is positive, lies below one and satisfies the gap equation. See `lem:root`. -/
theorem rootFacts (k l D : ℝ) (hk : 0 < k) (hl : 1 ≤ l) (hD : l < D) :
    let b := root k l D
    0 < b ∧ 0 ≤ D*b-(D-l) ∧ b < 1 ∧
      (k+1)*b*(D*b-(D-l)) = k*(l-1) ∧
      (k+1)*(1-b)*(D+l-D*(1-b)) = k+l := by
  let u := 4*D*k*(l-1)/(k+1)
  let t := Real.sqrt ((D-l)^2 + u)
  let b := root k l D
  have hd : 0 < D := by linarith
  have hr : 0 < k+1 := by linarith
  have hu : 0 ≤ u := div_nonneg (mul_nonneg (by positivity) (by linarith)) hr.le
  have ht : t^2 = (D-l)^2 + u := Real.sq_sqrt (by positivity)
  have hl' : D-l ≤ t := by nlinarith [show 0 ≤ t from Real.sqrt_nonneg _]
  have hb : 2*D*b = D-l+t := mul_div_cancel₀ _ (by positivity : 2*D ≠ 0)
  have hp : 0 < b := pos_of_mul_pos_right (by rw [hb]; linarith : 0 < 2*D*b) (by positivity)
  have ha : 0 ≤ D*b-(D-l) := by linarith
  have hx : 4*D*b*(D*b-(D-l)) = u := by
    rw [show 4*D*b*(D*b-(D-l)) = (2*D*b-(D-l))^2-(D-l)^2 by ring,hb]
    rw [add_sub_cancel_left,ht,add_sub_cancel_left]
  have he : (k+1)*b*(D*b-(D-l)) = k*(l-1) := by
    apply mul_left_cancel₀ (by positivity : 4*D ≠ 0)
    rw [show 4*D*((k+1)*b*(D*b-(D-l))) = 4*D*b*(D*b-(D-l))*(k+1) by ring,hx]
    unfold u
    rw [div_mul_cancel₀ _ hr.ne']
    ring
  have h1 : b < 1 := by
    by_contra! h
    have h₂ : l ≤ D*b-(D-l) := by nlinarith
    have h₃ : (k+1)*1*l ≤ (k+1)*b*(D*b-(D-l)) := by gcongr
    linarith
  refine ⟨hp,ha,h1,he,?_⟩
  change (k+1)*(1-b)*(D+l-D*(1-b)) = k+l
  linarith only [he]

/-- The spectral gap is one minus the positive root. See `thm:exact`. -/
theorem exactSecond (V : Type) [Fintype V] [DecidableEq V] (k l : ℕ) (D : ℝ)
    (hn : Fintype.card V = k+l) (hk : 0 < k) (hl : 0 < l) (hD : (l:ℝ) < D) :
    Second V k l D (root k l D) := by
  obtain ⟨hp,ha,h1,he,_⟩ := rootFacts k l D (by exact_mod_cast hk) (by exact_mod_cast hl) hD
  refine ⟨h1,attain V k l D _ hn hk hl hp he,?_⟩
  intro β hm hβ
  by_contra! h
  have hd : 0 < D := lt_of_le_of_lt (by positivity) hD
  have hu := sub_lt_sub_left (mul_lt_mul_of_pos_left h hd) (D-l)
  have hlt : D*root k l D - (D-l) < D*β - (D-l) := by linarith
  have hv := lt_of_le_of_lt ha hlt
  apply hβ
  apply exclude k l D β hn hl hD (hp.trans h) hv _ hm
  rw [← he]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.le (by positivity)) ha)
    (mul_lt_mul_of_pos_left hlt (by have := hp.trans h; positivity))

end StarClock
