module

public import TreeSpheres.Passage

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TreeSpheres



/-- Exponential upper bound for passage survival. See `lem:exponential`. -/
theorem exponential (r p q b R : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : 1 ≤ b)
    (hR : R*b = r*b + (1-r)*(p+q*b^2)) (n k : ℕ) :
    survive r p q n k ≤ b^k * R^n := by
  have hb' : 0 < b := by linarith
  have hp' : 0 ≤ (1-r)*p := mul_nonneg (by linarith) hp
  have hq' : 0 ≤ (1-r)*q := mul_nonneg (by linarith) hq
  have hR' : 0 ≤ R := by
    by_contra! hn
    have hn' := mul_neg_of_neg_of_pos hn hb'
    nlinarith [mul_nonneg hr hb'.le, mul_nonneg hq' (sq_nonneg b)]
  induction n generalizing k with
  | zero =>
    simpa [survive] using one_le_pow₀ hb (n := k)
  | succ n ih =>
    cases k with
    | zero =>
      rw [survive, pow_zero, one_mul]
      apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (ih 0) hr)
        (mul_le_mul_of_nonneg_left (ih 1) hq'))
      apply le_of_mul_le_mul_right _ hb'
      linear_combination -R^n*hR + mul_nonneg hp' (pow_nonneg hR' n)
    | succ k =>
      rw [survive]
      apply le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (ih (k+1)) hr)
        (mul_le_mul_of_nonneg_left (ih k) hp')) (mul_le_mul_of_nonneg_left (ih (k+2)) hq'))
      apply le_of_eq
      linear_combination -b^k*R^n*hR

/-- Uniform geometric tail bound for a block. See `lem:geometric`. -/
theorem geometric (R : ℝ) (hR : 0 ≤ R) (hR' : R < 1) (d k : ℕ) :
    (∑ j ∈ range k, R^(2*(d+j))) ≤ R^(2*d)/(1-R^2) := by
  have ha : 0 < 1-R^2 := by nlinarith
  rw [le_div_iff₀ ha]
  have he : (∑ j ∈ range k, R^(2*(d+j))) * (1-R^2) = R^(2*d)-R^(2*(d+k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, add_mul, ih, show 2*(d+(k+1)) = 2*(d+k)+2 by omega,
          pow_add R (2*(d+k)) 2]
      ring
  rw [he]
  exact sub_le_self _ (pow_nonneg hR _)

/-- Uniform discrepancy bound for a conditioned event. See `lem:event`. -/
theorem eventGap (Z u v : ℝ) (hZ : 0 < Z) (hu : 0 ≤ u) (hu' : u ≤ Z)
    (hv : 0 ≤ v) (hv' : v ≤ 1-Z) :
    |u/Z-(u+v)| ≤ 1-Z := by
  have h : 0 ≤ 1-Z := hv.trans hv'
  have ha : 0 ≤ u/Z := div_nonneg hu hZ.le
  have hb : u/Z ≤ 1 := (div_le_one hZ).mpr hu'
  have hc : u/Z-(u+v) = u/Z*(1-Z)-v := by field_simp; ring
  rw [hc, abs_le]
  constructor
  · linarith [mul_nonneg ha h]
  · linarith [mul_le_mul_of_nonneg_right hb h]

/-- A good observable event gives a matching lower bound. See `thm:variation`. -/
theorem variation (Z ε : ℝ) (hZ : 0 < Z) (events : Set (ℝ × ℝ))
    (h : ∀ z ∈ events, 0 ≤ z.1 ∧ z.1 ≤ Z ∧ 0 ≤ z.2 ∧ z.2 ≤ 1-Z)
    (w : ∃ u, (u,0) ∈ events ∧ 1-ε ≤ u) :
    (1-Z)*(1-ε) ≤ discrepancy Z events ∧ discrepancy Z events ≤ 1-Z := by
  obtain ⟨u, hu, he⟩ := w
  obtain ⟨hu₀, _, _, hz⟩ := h _ hu
  let F := fun z : ℝ × ℝ => |z.1/Z-(z.1+z.2)|
  have ub : ∀ x ∈ F '' events, x ≤ 1-Z := by
    rintro x ⟨z,hz,rfl⟩
    obtain ⟨a,b,c,d⟩ := h z hz
    exact eventGap Z _ _ hZ a b c d
  have hm : F (u,0) ∈ F '' events := ⟨_, hu, rfl⟩
  change (1-Z)*(1-ε) ≤ sSup (F '' events) ∧ sSup (F '' events) ≤ 1-Z
  refine ⟨le_trans ?_ (le_csSup ⟨_,ub⟩ hm), csSup_le ⟨_,hm⟩ ub⟩
  change 0 ≤ 1-Z at hz
  change 0 ≤ u at hu₀
  change (1-Z)*(1-ε) ≤ |u/Z-(u+0)|
  apply le_trans _ (le_abs_self _)
  rw [show u/Z-(u+0) = (1-Z)*(u/Z) by field_simp; ring]
  apply mul_le_mul_of_nonneg_left _ hz
  apply he.trans
  rw [le_div_iff₀ hZ]
  nlinarith

end TreeSpheres
