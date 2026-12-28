module

public import TreeDegrees.Defs

@[expose] public section
open Finset Polynomial Matrix
open scoped Classical
noncomputable section

namespace TreeDegrees

def Good (F : ℝ[X]) : Prop := 0 < F.eval 1 ∧ ∀ k, 0 ≤ F.coeff k

lemma good_one : Good 1 := by
  refine ⟨by simp, fun k => ?_⟩
  simp only [coeff_one]
  split <;> norm_num

lemma Good.extend {F : ℝ[X]} (h : Good F) {d : ℝ} (hd : 0 ≤ d) :
    Good ((X + C d) * F) := by
  constructor
  · rw [eval_mul, eval_add, eval_X, eval_C]
    exact mul_pos (by linarith) h.1
  · intro k
    rw [add_mul, coeff_add, coeff_C_mul]
    apply add_nonneg _ (mul_nonneg hd (h.2 k))
    cases k with
    | zero => simp
    | succ k => exact (coeff_X_mul F k).symm ▸ h.2 k

lemma Good.extendMany {F : ℝ[X]} (hF : Good F) {a : ℕ}
    (S : Finset (Neighbors a)) (μ : Neighbors a → ℝ) (hp : ∀ i ∈ S, 0 ≤ μ i) :
    Good ((∏ i ∈ S, (X + C (μ i))) * F) := by
  induction S using Finset.induction_on with
  | empty => simpa using hF
  | @insert i S hi ih =>
    rw [prod_insert hi, mul_assoc]
    exact (ih fun j hj => hp j (mem_insert_of_mem hj)).extend (hp i (mem_insert_self _ _))

lemma extend_le {F : ℝ[X]} {d : ℝ} (hF : Good F) (hd : 0 ≤ d) (k : ℕ) :
    cdf ((X + C d) * F) k ≤ cdf F k := by
  unfold cdf
  rw [div_le_div_iff₀ (hF.extend hd).1 hF.1]
  have hx : (∑ i ∈ range (k + 1), (X * F).coeff i) ≤ ∑ i ∈ range (k + 1), F.coeff i := by
    rw [sum_range_succ', coeff_X_mul_zero, add_zero, sum_range_succ (F.coeff)]
    simp only [coeff_X_mul]
    exact le_add_of_nonneg_right (hF.2 k)
  rw [add_mul]
  simp only [coeff_add, coeff_C_mul, sum_add_distrib, ← mul_sum, eval_add, eval_mul,
    eval_X, eval_C]
  linarith [mul_le_mul_of_nonneg_right hx hF.1.le]

lemma cdfBlend {F P : ℝ[X]} {q : ℝ} {k : ℕ} (hF : Good F) (hP : Good P)
    (hq : 0 ≤ q) (h : cdf P k ≤ cdf F k) : cdf P k ≤ cdf (P + C q * F) k := by
  have he : 0 < (P + C q * F).eval 1 := by
    rw [eval_add, eval_mul, eval_C]
    exact add_pos_of_pos_of_nonneg hP.1 (mul_nonneg hq hF.1.le)
  unfold cdf at h ⊢
  rw [div_le_div_iff₀ hP.1 hF.1] at h
  rw [div_le_div_iff₀ hP.1 he]
  simp only [eval_add, eval_mul, eval_C, coeff_add, coeff_C_mul,
    sum_add_distrib, ← mul_sum]
  linarith [mul_le_mul_of_nonneg_left h hq]

lemma raiseOne {F : ℝ[X]} (hF : Good F) {u d : ℝ}
    (hu : 0 ≤ u) (hle : u ≤ d) (k : ℕ) :
    cdf ((X + C u) * F) k ≤ cdf ((X + C d) * F) k := by
  have hh := cdfBlend hF (hF.extend hu) (sub_nonneg.mpr hle) (extend_le hF hu k)
  rw [show (X + C u) * F + C (d - u) * F = (X + C d) * F by rw [map_sub]; ring] at hh
  exact hh

lemma balancePair {F : ℝ[X]} (hF : Good F) {u v d : ℝ}
    (hu : 0 ≤ u) (hl : u ≤ d) (hh : d ≤ v) (k : ℕ) :
    cdf ((X + C u) * ((X + C v) * F)) k ≤
    cdf ((X + C d) * ((X + C (u + v - d)) * F)) k := by
  let q := (d - u) * (v - d)
  have hq : 0 ≤ q := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)
  have hv := hu.trans (hl.trans hh)
  have h := (extend_le (hF.extend hv) hu k).trans (extend_le hF hv k)
  have he : (X + C d) * ((X + C (u + v - d)) * F) =
      (X + C u) * ((X + C v) * F) + C q * F := by
    unfold q
    rw [map_sub, map_add, map_mul, map_sub, map_sub]
    ring
  rw [he]
  exact cdfBlend hF ((hF.extend hv).extend hu) hq h

end TreeDegrees
