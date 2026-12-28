module

public import PriceSample.Signs

@[expose] public section
open Set Function Topology Filter
open scoped Classical
noncomputable section

namespace PriceSample


variable {d M : ℕ} {p b c : ℝ} {x : ℕ → ℝ}

private lemma error_order (hp' : p < 1)
    (hd : (d : ℝ) ≤ c) (hc : 0 < c) (hx : Profile c x)
    {i k : ℕ} (h : i < k) (neg : errorTerm d p b x i < 0) :
    errorTerm d p b x k ≤ 0 := by
  have y := mul_neg_of_pos_of_neg (show (0:ℝ) < i+2+c by positivity) neg
  rw [hx.error] at y
  have z := neg_of_mul_neg_left y (hx _).1.le
  have e : 0 < p*(b-c)*(i+2+c) := lt_of_le_of_lt
    (mul_nonneg (mul_nonneg (sub_pos.mpr hp').le hc.le) (sub_nonneg.mpr hd)) (sub_neg.mp z)
  have f := pos_of_mul_pos_left e (show (0:ℝ) ≤ i+2+c by positivity)
  have g : p*(b-c)*(i+2+c) ≤ p*(b-c)*(k+2+c) :=
    mul_le_mul_of_nonneg_left (by gcongr) f.le
  apply nonpos_of_mul_nonpos_right _ (show (0:ℝ) < k+2+c by positivity)
  rw [hx.error]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [g,z]) (hx _).1.le

private lemma cut_error (hp' : p < 1) (hx : Profile c x)
    {k : ℕ} (hk : k+1 < M) (d : ℕ) (b : ℝ) :
    errorTerm d p b (cut M x) k ≤ errorTerm d p b x k := by
  simp only [errorTerm, cut, ite_eq_left hk, ite_eq_left (show k < M by omega)]
  gcongr
  split
  · exact le_rfl
  · exact (hx _).1.le

/-- Once successive fitted parameters fail to decrease, the next step strictly increases. See `thm:turn`. -/
theorem turn {d : ℕ} {p c : ℝ} {x : ℕ → ℝ} (hp : 0 < p) (hp' : p < 1)
    (hd : (d : ℝ) ≤ c) (hc : 0 < c) (hx : Profile c x) {M j : ℕ} (hj : j+4 ≤ M)
    (h : fit (sample d p (cut M x)) j ≤ fit (sample d p (cut M x)) (j+1)) :
    fit (sample d p (cut M x)) (j+1) < fit (sample d p (cut M x)) (j+2) := by
  let f := cut M x
  let m := M-j-1
  have hm : 0 < m := by unfold m; omega
  have hM : M = j+m+1 := by unfold m; omega
  have hb := cut_bound (Profile.bound hc hx) M
  have fpos (r : ℕ) (hr : r < M) : 0 < f r := by
    rw [show f r = x r from ite_eq_left hr]
    exact (hx _).1
  let b := fit (sample d p f) (j+1)
  let g (i : ℕ) := weight (1-p) (j+1+d) i * errorTerm d p b f (j+i)
  have hq := sub_pos.mpr hp'
  have dec (i k : ℕ) (ik : i < k) (km : k < m) (hi : g i < 0) : g k ≤ 0 := by
    have hn := neg_of_mul_neg_right hi (weight_pos hq _ _).le
    have neg : errorTerm d p b x (j+i) < 0 := by
      simpa only [errorTerm, f, cut, ite_eq_left (show j+i < M by omega),
        ite_eq_left (show j+i+1 < M by omega), ite_eq_left (show j+i+2 < M by omega)] using hn
    exact mul_nonpos_of_nonneg_of_nonpos (weight_pos hq _ _).le
      ((cut_error hp' hx (show j+k+1 < M by omega) d b).trans
        (error_order hp' hd hc hx (by omega) neg))
  have he : 0 < g m := by
    refine mul_pos (weight_pos hq _ _) ?_
    simp only [errorTerm, f, cut, ite_eq_left (show j+m < M by omega),
      ite_eq_right (show ¬ j+m+1 < M by omega), ite_eq_right (show ¬ j+m+2 < M by omega),
      mul_zero, sub_zero, add_zero]
    exact mul_pos (by positivity) (hx _).1
  have zero (i : ℕ) (hi : m < i) : g i = 0 := by
    simp only [g, errorTerm, f, cut, ite_eq_right (show ¬ j+i < M by omega),
      ite_eq_right (show ¬ j+i+1 < M by omega), ite_eq_right (show ¬ j+i+2 < M by omega),
      mul_zero, sub_zero, add_zero]
  have z : score d p b f (j+1) = 0 := by
    rw [score_eq hp hp' hb (fpos _ (by omega))]
    exact mul_eq_zero_of_right _ (sub_self _)
  have hfirst := moment_first d hp hp' b f hb j
  rw [z,mul_zero] at hfirst
  have ha : score d p b f j ≤ 0 := by
    have hf := fpos (j+1) (by omega)
    rw [score_eq hp hp' hb hf]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hp (raw_pos hp hp' hb hf d)).le
      (sub_nonpos.mpr h)
  have hs := second_pos hm dec he zero (residual d hp hp' b f hb j) ha hfirst
    (moment_second d hp hp' b f hb j)
  have h' := pos_of_mul_pos_right hs (mul_nonneg hq.le (by positivity))
  have h'' := pos_of_mul_pos_right h' (mul_nonneg hq.le (by positivity))
  have hf := fpos (j+2+1) (by omega)
  rw [score_eq hp hp' hb hf] at h''
  exact sub_pos.mp (pos_of_mul_pos_right h'' (mul_pos hp (raw_pos hp hp' hb hf d)).le)

end PriceSample
