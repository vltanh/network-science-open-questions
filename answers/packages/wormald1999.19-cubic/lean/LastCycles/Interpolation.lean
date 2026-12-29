module

public import LastCycles.LateFirst

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

open Filter Topology

variable {n d l r : ℕ} {K X Y : ℝ}

lemma slope_power (hY : 0 ≤ Y) (hXY : Y ≤ X) (hX : X ≤ K) (r : ℕ) :
    X^r - Y^r ≤ (r:ℝ)*K^(r-1)*(X-Y) := by
  have hx := hY.trans hXY
  have hk := hx.trans hX
  have hdiff := sub_nonneg.mpr hXY
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show X^(r+1)-Y^(r+1) = (X^r-Y^r)*X + Y^r*(X-Y) by
      simp only [pow_succ]; ring]
    refine (add_le_add (mul_le_mul (ih) hX hx (by positivity))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hY (hXY.trans hX) r) hdiff)).trans ?_
    cases r
    · simp
    simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ]
    exact le_of_eq (by ring)

def smooth (r : ℕ) (K X : ℝ) :=
  (r:ℝ)*K^(r-1)*X + (-1)*X^r + K⁻¹*X^(r+1)

lemma smooth_shift (hK : 0 < K) (X : ℝ) (r : ℕ) :
    smooth r K X = (r:ℝ)*K^(r-1)*X + K⁻¹ * (X^r * (X-K)) := by
  rw [smooth,pow_succ]
  field_simp
  ring

lemma smooth_increasing (hK : 0 < K) (hY : 0 ≤ Y) (hXY : Y ≤ X) (r : ℕ) :
    smooth r K Y ≤ smooth r K X := by
  have hh := mul_le_mul_of_nonneg_left hXY (show 0 ≤ (r:ℝ)*K^(r-1) by positivity)
  rcases le_total X K with hX|hX
  · unfold smooth
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY hXY _) (by positivity))
    linarith [slope_power hY hXY hX r]
  rw [smooth_shift hK,smooth_shift hK]
  apply add_le_add hh
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hy : Y ≤ K
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hy))
      (mul_nonneg (pow_nonneg (hY.trans hXY) _) (sub_nonneg.mpr hX))
  exact mul_le_mul (pow_le_pow_left₀ hY hXY r) (sub_le_sub_right hXY K)
    (sub_nonneg.mpr (le_of_not_ge hy)) (pow_nonneg (hY.trans hXY) r)

lemma interpolate (hK : 0 < K) (d l r n : ℕ) (S : ℝ) :
    finalMoment d l r n - earlyMoment d l r n S ≤
      (r:ℝ)*K^(r-1)*(finalMoment d l 1 n - earlyMoment d l 1 n S)
        + K⁻¹ * finalMoment d l (r+1) n := by
  have h : increasing (fun G : Graph (Fin n) => smooth r K (cycles l G)) :=
    fun G _ e => smooth_increasing hK (cycles_nonneg _ _) (cycles_mono l e) r
  have hm := runTo_upper h d (d*n/2) emptyGraph S 0
  unfold smooth at hm
  simp only [runTo_plus,runTo_scale,run_plus,run_scale] at hm
  have he := mul_nonneg (inv_nonneg.mpr hK.le) (early_nonneg d l (r+1) n S)
  simp only [earlyMoment,finalMoment,pow_one] at he ⊢
  linarith

/-- Transfer of moments from fixed exposure to the terminal graph. See `cor:transfer`. -/
theorem lateMoments (d l r : ℕ) (hd : 2 ≤ d) (hl : 3 ≤ l) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ S : ℕ in Filter.atTop, ∀ᶠ n : ℕ in Filter.atTop,
      |finalMoment d l r n - earlyMoment d l r n S| ≤ ε := by
  intro ε hε
  obtain ⟨C,hC,hb⟩ := boundedMoments d l (r+1) hd hl
  obtain ⟨B,hB,he⟩ := lateMean d l hd hl
  let K := C / (ε/2)
  have hK : 0 < K := by unfold K; positivity
  have hk : K⁻¹*C = ε/2 := by unfold K; field_simp
  let A := (r:ℝ)*K^(r-1)
  have hA : 0 ≤ A := by unfold A; positivity
  have hh := ((powerTail_zero (show 0 < l-1 by omega)).const_mul B).const_mul A
  rw [mul_zero,mul_zero] at hh
  filter_upwards [hh.eventually (ge_mem_nhds (show 0 < ε/2 by positivity))] with S hS
  filter_upwards [he S] with n hn
  rw [abs_of_nonneg (sub_nonneg.mpr (early_le _ _ _ _ _))]
  refine (interpolate hK d l r n S).trans ((add_le_add
    (mul_le_mul_of_nonneg_left hn.2 hA)
    (mul_le_mul_of_nonneg_left (hb n) (inv_nonneg.mpr hK.le))).trans ?_)
  rw [hk,show B / (1+(S:ℝ))^(l-1) = B * powerTail (l-1) S by rw [powerTail]; ring]
  linarith

end LastCycles
