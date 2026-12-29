module

public import LastCycles.EdgePrice

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {d n m l r t I y j : ℕ} {x h S : ℝ}
open Filter Topology

def edgeScale (d l : ℕ) := (d:ℝ)+2 + (l+2:ℝ)^l

def edgeError (d l : ℕ) := edgePrice d l * edgeScale d l * 2^l + 2 * cap d l + 1

lemma edge_error_pos (d l : ℕ) : 0 < edgeError d l := by
  have := edge_price_nonneg d l
  have := cap_nonneg d l
  unfold edgeError edgeScale
  positivity

lemma edge_numerator (hl : 1 ≤ l) (hu : (y:ℝ) ≤ log n + d * log (log n))
    (hi : 1 + (I:ℝ) ≤ (l+2:ℝ) * log (log n))
    (hy : j = min y ⌊S⌋₊) (hn : 1 ≤ log (log n)) :
    (y:ℝ)-j + (1+(I:ℝ))^l ≤ edgeScale d l * (log (log n)^l + max 0 (log n - S)) := by
  let D := log (log n)
  let H := max 0 (log n - S)
  have hp : 0 ≤ H := le_max_left _ _
  have hh : (y:ℝ)-j ≤ d * D + 1 + H := by
    rw [hy,Nat.cast_min]
    rcases le_total (y:ℝ) (⌊S⌋₊:ℝ) with h|h
    · rw [min_eq_left h,sub_self]
      have : 0 ≤ D := zero_le_one.trans hn
      positivity
    rw [min_eq_right h]
    have ht : log n - S ≤ H := le_max_right _ _
    unfold D
    linarith [Nat.lt_floor_add_one S]
  have hb : 1 ≤ D^l := one_le_pow₀ hn
  have he : D ≤ D^l := le_self_pow₀ hn (by omega)
  have hs := pow_le_pow_left₀ (by positivity) hi l
  rw [mul_pow] at hs
  change (y:ℝ)-j + (1+(I:ℝ))^l ≤ edgeScale d l * (D^l + H)
  change _ ≤ (l+2:ℝ)^l * D^l at hs
  unfold edgeScale
  nlinarith [mul_nonneg (Nat.cast_nonneg d (α:=ℝ)) hp,
    mul_nonneg (pow_nonneg (by positivity : (0:ℝ) ≤ l+2) l) hp]

lemma edge_estimate (hl : 1 ≤ l)
    (hi : (l:ℝ) * log (log n) ≤ I)
    (hu : 1 + (I:ℝ) ≤ (l+2:ℝ) * log (log n))
    (h₁ : ⌊log n/2⌋₊ ≤ y) (h₂ : (y:ℝ) ≤ log n + d * log (log n))
    (hj : j = min y ⌊S⌋₊) (hs : log n / 2 ≤ S)
    (hn : 0 < log n) (hm : 1 ≤ log (log n)) :
    edgePrice d l * ((y:ℝ)-j + (1+(I:ℝ))^l) / (1+(j:ℝ))^l + priceRisk d l 1 I ≤
    edgeError d l * (log (log n)^l + max 0 (log n - S)) / log n^l := by
  let W := log (log n)^l + max 0 (log n - S)
  have hw : 1 ≤ W := (one_le_pow₀ hm).trans
    (le_add_of_nonneg_right (le_max_left _ _))
  have hj' : ⌊log n/2⌋₊ ≤ j := by
    rw [hj]; exact le_min h₁ (Nat.floor_mono hs)
  have hh : log n / 2 ≤ 1+(j:ℝ) := by
    linarith [Nat.lt_floor_add_one (log n/2),Nat.cast_le (α:=ℝ) |>.mpr hj']
  have he := edge_numerator hl h₂ hu hj hm
  have hb := edge_price_nonneg d l
  have ha := cap_nonneg d l
  have hsc : 0 ≤ edgeScale d l := by unfold edgeScale; positivity
  have hm' := mul_le_mul_of_nonneg_left he hb
  have h₃ := div_le_div_of_nonneg_right hm' (pow_nonneg (show 0 ≤ 1+(j:ℝ) by positivity) l)
  have hw' : 0 ≤ W := zero_le_one.trans hw
  have hh' := h₃.trans (div_le_div_of_nonneg_left
    (mul_nonneg hb (mul_nonneg hsc hw')) (by positivity)
    (pow_le_pow_left₀ (by positivity) hh l))
  refine (add_le_add hh' (risk_small hi hn d)).trans ?_
  rw [div_pow,div_div_eq_mul_div,← add_div,div_le_div_iff_of_pos_right (by positivity)]
  unfold edgeError
  change edgePrice d l * (edgeScale d l * W) * 2^l + _ ≤ _ * W
  nlinarith

/-- Mean bound uniform through exposures near the logarithm of the order. See `thm:boundary`. -/
theorem boundaryMean (d l : ℕ) (hd : 2 ≤ d) (hl : 3 ≤ l) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ S : ℝ, Real.log n / 2 ≤ S →
      0 ≤ finalMoment d l 1 n - earlyMoment d l 1 n S ∧
        finalMoment d l 1 n - earlyMoment d l 1 n S ≤
          C * (Real.log (Real.log n)^l + max 0 (Real.log n - S)) / Real.log n^l := by
  refine ⟨edgeError d l,edge_error_pos d l,?_⟩
  have hd' : 1 ≤ d := by omega
  filter_upwards [(safety_window l).fit hd',safety_bounds l,crossing_floor hd' l,
    barrier_upper hd' l,log_nat_large.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp log_nat_large).eventually_ge_atTop 1,
    eventually_gt_atTop (0:ℕ)] with n h ht hf hb hn hm hn'
  intro S hs
  obtain ⟨y,h₁,hy,he⟩ := level_exists hd' (lt_of_lt_of_le (by positivity) h.1) hf
  refine ⟨sub_nonneg.mpr (early_le _ _ _ _ _),?_⟩
  let j := min y ⌊S⌋₊
  have hj : (j:ℝ) ≤ S := (Nat.cast_le.mpr (min_le_right _ _)).trans
    (Nat.floor_le ((by positivity : 0 ≤ log n / 2).trans hs))
  exact (edge_raw hd' hl h.1 (Nat.sub_add_cancel h.2) hn' hy he (min_le_left _ _) hj).trans
    (edge_estimate (by omega) ht.1 ht.2 h₁ (hb _ hy) rfl hs hn hm)

end LastCycles
