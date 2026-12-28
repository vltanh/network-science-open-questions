module

public import MarkovRiffle.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace MarkovRiffle

lemma scale_half {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (h : R ≤ 2 * r) :
    scale R ≤ 7 / 4 * scale r := by
  unfold scale
  have h' : Real.sqrt R ≤ 3 / 2 * Real.sqrt r := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt hR, mul_pow, Real.sq_sqrt hr.le]
    linarith
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  linarith [mul_le_mul h h' (by positivity) (by positivity),
    show 0 ≤ r * Real.sqrt r by positivity]

/-- Pulling back a physical radius controls the new normalized shortage. See `lem:density`. -/
theorem density (r R N M U v : ℝ) (hr : 0 < r) (hR : 0 ≤ R) (ht : R ≤ 2 * r)
    (hv : 0 ≤ v) (hu : 0 ≤ U) (hold : R - 16 * N ≤ v * scale R)
    (hsize : r ≤ R / 2 + 3 * U * scale r ∨ r ≤ 8 * N)
    (hcount : N / 2 - U * scale r ≤ M) :
    (r - 16 * M) / scale r ≤ 7 / 8 * v + 19 * U := by
  have hs : 0 < scale r := by unfold scale; positivity
  apply (div_le_iff₀ hs).mpr
  have u := mul_le_mul_of_nonneg_left (scale_half hr hR ht) hv
  rcases hsize with h | h
  · linarith
  · linarith [mul_nonneg hv hs.le, mul_nonneg hu hs.le]

lemma local_mean {ι : Type} (f : ι → ℝ) (x G : ℝ) (A : Finset ι)
    (hA : 1 ≤ (#A : ℝ)) (hc : ∑ j ∈ A, (x - f j) ^ 2 ≤ G) :
    x ^ 2 - 2 * G ≤ 2 * (∑ j ∈ A, f j) ^ 2 / (#A : ℝ) ^ 2 := by
  have hG := (sum_nonneg fun j (_ : j ∈ A) => sq_nonneg (x - f j)).trans hc
  have ht : 0 < (#A : ℝ) := by linarith
  have h := sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) (fun j => x - f j)
  simp only [one_mul, one_pow, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at h
  have hn : (#A : ℝ) * G ≤ (#A : ℝ) ^ 2 * G :=
    mul_le_mul_of_nonneg_right (by nlinarith) hG
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [h.trans ((mul_le_mul_of_nonneg_left hc ht.le).trans hn),
    sq_nonneg ((#A : ℝ) * x - 2 * ∑ j ∈ A, f j)]

/-- A family of nearby intervals controls a site by rank costs and local differences. See `lem:windows`. -/
theorem windows {ι : Type} (f : ι → ℝ) (x G : ℝ) (L : ℕ) (hL : 0 < L)
    (A : Fin L → Finset ι) (hsize : ∀ i, L ≤ #(A i) ∧ #(A i) ≤ 2 * L)
    (hcost : ∀ i, ∑ j ∈ A i, (x - f j) ^ 2 ≤ G) :
    Real.sqrt L * (x ^ 2 - 2 * G) ≤
      4 * ∑ i, weight #(A i) * (∑ j ∈ A i, f j) ^ 2 := by
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have per (i : Fin L) : x ^ 2 - 2 * G ≤
      4 * Real.sqrt L * (weight #(A i) * (∑ j ∈ A i, f j) ^ 2) := by
    have hlo : (1:ℝ) ≤ #(A i) := by exact_mod_cast (Nat.succ_le_of_lt (hL.trans_le (hsize i).1))
    have hup : (#(A i) : ℝ) ≤ 2 * L := by exact_mod_cast (hsize i).2
    have hA : 0 < (#(A i) : ℝ) := by linarith
    have hrt : Real.sqrt (#(A i)) ≤ 2 * Real.sqrt L := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [Real.sq_sqrt hA.le, mul_pow, Real.sq_sqrt hL'.le]
      linarith
    apply (local_mean f x G (A i) hlo (hcost i)).trans
    unfold weight
    field_simp
    linarith [mul_le_mul_of_nonneg_right hrt (sq_nonneg (∑ j ∈ A i, f j))]
  have total := sum_le_sum (s := univ) fun i _ => per i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at total
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hL')
  rw [← mul_assoc, Real.mul_self_sqrt hL'.le]
  linarith

end MarkovRiffle
