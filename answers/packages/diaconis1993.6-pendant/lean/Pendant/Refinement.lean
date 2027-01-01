module

public import Pendant.Moment

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant

variable {V : Type} [Fintype V]

lemma quadratic_center (d g : V → ℝ) (c a : ℝ) (hc : ∑ i, d i * (g i - c) = 0) :
    (∑ i, d i * (g i - a)^2) =
      (∑ i, d i * (g i - c)^2) + (∑ i, d i) * (c-a)^2 := by
  calc
    _ = (∑ i, d i * (g i - c)^2) + (∑ i, d i) * (c-a)^2 +
        (∑ i, d i * (g i - c)) * (2*(c-a)) := by
      rw [sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [hc, zero_mul, add_zero]

lemma reciprocal_lower (d : V → ℝ) (n b s u : ℝ)
    (hn : (Fintype.card V : ℝ) = n) (hp : 0 < n) (hb : 0 < b)
    (hd : ∀ i, 0 < d i) (hvol : ∑ i, d i = n*b) (hs : 0 < s)
    (hu : s * (∑ i, (d i)⁻¹) = n*u^2) : s/b ≤ u^2 := by
  have hsq := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (r := fun _ : V => (1:ℝ)) (f := d) (g := fun i => (d i)⁻¹)
    (fun i _ => (hd i).le) (fun i _ => inv_nonneg.mpr (hd i).le)
    (fun i _ => by rw [mul_inv_cancel₀ (hd i).ne',one_pow])
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one, hn, hvol] at hsq
  apply (div_le_iff₀ hb).mpr
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith only [mul_le_mul_of_nonneg_left hsq hs.le,
    congrArg (fun t : ℝ => n*b*t) hu]

private lemma scalar_refinement (x b s w q r E h a c : ℝ)
    (hx : 0 < x) (hb : 0 < b) (hw : 0 ≤ w) (hq : q ≤ 1) (hbs : b*q ≤ s)
    (hr : 2 ≤ r) (hh : 0 ≤ h) (hE : h ≤ E)
    (hA : x*a^2 ≤ r*E - q*h) (hC : x*(c-a)^2 ≤ w^2*h) :
    s*h + b*x*c^2 ≤ (s + b*(Real.sqrt (r-q)+w)^2)*E := by
  have he := hh.trans hE
  have hq' : 0 ≤ r-q := by linarith
  have hsq : (r*E-q*h)*h ≤ (r-q)*E^2 := by
    have hpoly : 0 ≤ r*E-q*(E+h) := by
      linarith only [hE, mul_le_mul_of_nonneg_right hr he,
        mul_le_mul_of_nonneg_right hq (add_nonneg he hh)]
    linarith only [mul_nonneg (sub_nonneg.mpr hE) hpoly]
  have hcross : x*a*(c-a) ≤ Real.sqrt (r-q)*w*E := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ = (x*a^2)*(x*(c-a)^2) := by ring
      _ ≤ (r*E - q*h)*(w^2*h) :=
        mul_le_mul hA hC (by positivity) (le_trans (by positivity) hA)
      _ = w^2*((r*E-q*h)*h) := by ring
      _ ≤ w^2*((r-q)*E^2) := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hq']; ring
  have hcoef : 0 ≤ s - b*q + b*w^2 :=
    add_nonneg (sub_nonneg.mpr hbs) (by positivity)
  rw [add_sq, Real.sq_sqrt hq']
  linarith only [mul_le_mul_of_nonneg_left hA hb.le, mul_le_mul_of_nonneg_left hC hb.le,
    mul_le_mul_of_nonneg_left hcross hb.le, mul_le_mul_of_nonneg_left hE hcoef]

/-- The lost arithmetic mean is bounded in terms of the maximum degree.
See `lem:refined-moment`. -/
theorem refinedMoment {V : Type} [Fintype V] (d g : V → ℝ) (n b s M a c u γ r E : ℝ)
    (hn : (Fintype.card V : ℝ) = n) (hp : 0 < n) (hb : 0 < b)
    (hd : ∀ i, 0 < d i) (hM : ∀ i, d i ≤ M) (hvol : ∑ i, d i = n*b)
    (ha : ∑ i, g i = n*a) (hc : ∑ i, d i * (g i - c) = 0)
    (hs : 0 < s) (hsM : s ≤ M) (hγ : 0 < γ) (hr : 2 ≤ r)
    (hu : s * (∑ i, (d i)⁻¹) = n*u^2)
    (hL : s*γ*(∑ i, g i^2) ≤ r*E)
    (hP : γ*(∑ i, d i*(g i-c)^2) ≤ E) :
    s*γ*(∑ i, d i*g i^2) ≤
      (s + b * (Real.sqrt (r - s/M) + Real.sqrt (u^2 - s/b))^2)*E := by
  let Z := ∑ i, d i*(g i-c)^2
  have hZ : 0 ≤ Z := sum_nonneg fun i _ => mul_nonneg (hd i).le (sq_nonneg _)
  have hm := hs.trans_le hsM
  have hq : s/M ≤ 1 := (div_le_one hm).mpr hsM
  have hbs : b*(s/M) ≤ s := by
    have h := sum_le_sum (s := univ) (fun i _ => hM i)
    rw [hvol, sum_const, card_univ, nsmul_eq_mul, hn] at h
    exact (mul_le_mul_of_nonneg_right (le_of_mul_le_mul_left h hp)
      (div_pos hs hm).le).trans_eq (mul_div_cancel₀ s hm.ne')
  have hspread := sub_nonneg.mpr (reciprocal_lower d n b s u hn hp hb hd hvol hs hu)
  have hshift : (∑ i, d i*(g i-a)^2) = Z + n*b*(c-a)^2 := by
    rw [quadratic_center d g c a hc, hvol]
  have hplain : (∑ i, (g i-a)^2) = (∑ i, g i^2) - n*a^2 := by
    have hz : ∑ i, (1:ℝ) * (g i-a) = 0 := by
      simp only [one_mul, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hn, ha, sub_self]
    have h := quadratic_center (fun _ => (1:ℝ)) g a 0 hz
    simp only [sub_zero, one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one, hn] at h
    linarith only [h]
  have hA : n*s*γ*a^2 ≤ r*E - s/M*(γ*Z) := by
    have hz : Z ≤ M * (∑ i, (g i-a)^2) := by
      have h : (∑ i, d i*(g i-a)^2) ≤ M * (∑ i, (g i-a)^2) := by
        rw [mul_sum]
        exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hM i) (sq_nonneg _)
      rw [hshift] at h
      exact le_trans (le_add_of_nonneg_right (by positivity)) h
    rw [hplain] at hz
    apply le_of_mul_le_mul_left _ hm
    rw [mul_sub, ← mul_assoc M (s / M), mul_div_cancel₀ s hm.ne']
    linarith only [mul_le_mul_of_nonneg_left hz (mul_pos hs hγ).le,
      mul_le_mul_of_nonneg_left hL hm.le]
  have hC : n*s*γ*(c-a)^2 ≤ (Real.sqrt (u^2 - s/b))^2*(γ*Z) := by
    rw [Real.sq_sqrt hspread]
    have hz := recenter d g n b a c hn hp hb hd hvol ha hc
    rw [hshift] at hz
    change n * (Z + n*b*(c-a)^2) ≤ b*(∑ i, (d i)⁻¹)*Z at hz
    apply le_of_mul_le_mul_left _ hb
    rw [← mul_assoc b _ (γ*Z), mul_sub, mul_div_cancel₀ s hb.ne']
    apply le_of_mul_le_mul_left _ hp
    linarith only [mul_le_mul_of_nonneg_left hz (mul_pos hs hγ).le,
      congrArg (fun t : ℝ => b*t*γ*Z) hu]
  have hz := quadratic_center d g c 0 hc
  simp only [sub_zero,hvol] at hz
  rw [hz]
  change s*γ*(Z+n*b*c^2) ≤ _
  have h := scalar_refinement (n*s*γ) b s (Real.sqrt (u^2-s/b)) (s/M) r E (γ*Z) a c
    (by positivity) hb (Real.sqrt_nonneg _) hq hbs hr (mul_nonneg hγ.le hZ) hP hA hC
  linarith only [h]

end Pendant
