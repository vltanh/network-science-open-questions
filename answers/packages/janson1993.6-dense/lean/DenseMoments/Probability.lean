module

public import DenseMoments.Precision

@[expose] public section
open Finset Function Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace DenseMoments


/-- A lower bound on a central set controls global variation. See `lem:mass`. -/
theorem localMass {I : Type} [Fintype I] (p q : I → ℝ) (s : Finset I)
    (e f : ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hu : ∑ i, p i = 1) (hv : ∑ i, q i = 1)
    (he : 0 ≤ e) (hs : ∀ i ∈ s, (1-e)*q i ≤ p i)
    (hf : 1-f ≤ ∑ i ∈ s, q i) :
    ∑ i, |p i-q i| ≤ 2*(e+f) := by
  have hs' : ∑ i ∈ s, q i ≤ 1 := by
    rw [← hv]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hq i)
  have hm : (1-e) * (∑ i ∈ s, q i) ≤ ∑ i, min (p i) (q i) := by
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (f := fun i => min (p i) (q i)) (fun i _ _ => le_min (hp i) (hq i)))
    exact sum_le_sum fun i hi => le_min (hs i hi) (by nlinarith [hq i])
  have hid (i : I) : |p i-q i| = p i+q i-2*min (p i) (q i) := by
    rcases le_total (p i) (q i) with hi | hi
    · rw [min_eq_left hi, abs_of_nonpos (sub_nonpos.mpr hi)]
      ring
    · rw [min_eq_right hi, abs_of_nonneg (sub_nonneg.mpr hi)]
      ring
  simp_rw [hid]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hu, hv]
  nlinarith

/-- One-sided local comparison and target concentration give a moving-space limit. See `thm:variation`. -/
theorem totalVariation {I : ℕ → Type} [∀ n, Fintype (I n)]
    (p q : ∀ n, I n → ℝ) (s : ℕ → ∀ n, Finset (I n))
    (hp : ∀ n i, 0 ≤ p n i) (hq : ∀ n i, 0 ≤ q n i)
    (hu : ∀ n, ∑ i, p n i = 1) (hv : ∀ n, ∑ i, q n i = 1)
    (hl : ∀ k, ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ i ∈ s k n, (1-e)*q n i ≤ p n i)
    (ht : ∀ e : ℝ, 0 < e → ∃ k, ∀ᶠ n in atTop, 1-e ≤ ∑ i ∈ s k n, q n i) :
    Tendsto (fun n => ∑ i, |p n i - q n i|) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨k, hk⟩ := ht (e/5) (by positivity)
  filter_upwards [hk, hl k (e/5) (by positivity)] with n hq' he'
  have h := localMass (p n) (q n) (s k n) (e/5) (e/5)
    (hp n) (hq n) (hu n) (hv n) (by positivity) he' hq'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sum_nonneg fun i _ => abs_nonneg _)]
  linarith

/-- A product of local lower estimates suffices for the joint approximation. See `thm:product`. -/
theorem productLaw {I : ℕ → Type} [∀ n, Fintype (I n)]
    (p q a b c : ∀ n, I n → ℝ) (s : ℕ → ∀ n, Finset (I n))
    (hp : ∀ n i, 0 ≤ p n i) (hq : ∀ n i, 0 ≤ q n i)
    (hu : ∀ n, ∑ i, p n i = 1) (hv : ∀ n, ∑ i, q n i = 1)
    (hl : ∀ k, ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ i ∈ s k n,
      q n i * a n i * b n i * c n i ≤ p n i ∧
      1-e ≤ a n i ∧ 1-e ≤ b n i ∧ 1-e ≤ c n i)
    (ht : ∀ e : ℝ, 0 < e → ∃ k, ∀ᶠ n in atTop, 1-e ≤ ∑ i ∈ s k n, q n i) :
    Tendsto (fun n => ∑ i, |p n i - q n i|) atTop (𝓝 0) := by
  refine totalVariation p q s hp hq hu hv ?_ ht
  intro k e he
  let d := min (e/3) 1
  have hd : 0 < d := lt_min (by positivity) zero_lt_one
  have hd1 : d ≤ 1 := min_le_right _ _
  have hd2 : 3*d ≤ e := by linarith [show d ≤ e/3 from min_le_left _ _]
  have he' : 1-e ≤ (1-d)^3 := by
    nlinarith [mul_nonneg (sq_nonneg d) (show 0 ≤ 3-d by linarith)]
  filter_upwards [hl k d hd] with n hn
  intro i hi
  obtain ⟨h,h₁,h₂,h₃⟩ := hn i hi
  have hnd := sub_nonneg.mpr hd1
  have hq' := hq n i
  have ha := hnd.trans h₁
  have hb := hnd.trans h₂
  apply le_trans _ h
  calc
    _ ≤ (1-d)^3 * q n i := mul_le_mul_of_nonneg_right he' hq'
    _ = q n i * (1-d) * (1-d) * (1-d) := by ring
    _ ≤ _ := by gcongr

end DenseMoments
