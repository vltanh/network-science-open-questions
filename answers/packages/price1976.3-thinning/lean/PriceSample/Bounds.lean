module

public import PriceSample.Shift

@[expose] public section
open Set Function Topology Filter
open scoped Classical
noncomputable section

namespace PriceSample


/-- The finite cutoff gives a strictly positive discrepancy at every pair. See `thm:above`. -/
theorem finiteAbove {d : ℕ} {p c : ℝ} {x : ℕ → ℝ}
    (hp : 0 < p) (hu : p < 1) (hd : (d : ℝ) ≤ c) (hc : 0 < c)
    (hx : Profile c x) {M j : ℕ} (hj : j+2 ≤ M) :
    c < fit (sample d p (cut M x)) j := by
  have hq := sub_pos.mpr hu
  let m := M-j-2
  have hM : M = j+m+2 := by unfold m; omega
  let w := weight (1-p) (j+1+d)
  let g (i : ℕ) := w i * errorTerm d p c x (j+i)
  let f := cut M x
  let z (i : ℕ) := w i * errorTerm d p c f (j+i)
  have hpos (i : ℕ) : 0 ≤ g i := by
    refine mul_nonneg (weight_pos hq _ _).le ?_
    apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < (j+i:ℕ)+2+c by positivity)
    rw [hx.error, sub_self, mul_zero, zero_mul, sub_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hq.le hc.le) (sub_nonneg.mpr hd)) (hx _).1.le
  have hu' : 0 ≤ ∑ i ∈ Finset.range m, z i := by
    refine Finset.sum_nonneg fun i hi => ?_
    rw [Finset.mem_range] at hi
    simpa only [z, f, cut, g,errorTerm, ite_eq_left (show j+i < M by omega),
      ite_eq_left (show j+i+1 < M by omega), ite_eq_left (show j+i+2 < M by omega)] using hpos i
  have hz : ∀ i ∉ Finset.range (m+2), z i = 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [z, errorTerm,f,cut, ite_eq_right (show ¬ j+i < M by omega),
      ite_eq_right (show ¬ j+i+1 < M by omega), ite_eq_right (show ¬ j+i+2 < M by omega),
      mul_zero,sub_zero,add_zero]
  have end_eq : z m + z (m+1) =
      g m + w (m+1)*((M:ℝ)*x (j+m+1) - (m+1)*x (j+m+2)) := by
    simp only [z, g, errorTerm, f, cut, show j+(m+1) = j+m+1 by omega,
      ite_eq_left (show j+m < M by omega), ite_eq_left (show j+m+1 < M by omega),
      ite_eq_right (show ¬ j+m+2 < M by omega), ite_eq_right (show ¬ j+m+1+2 < M by omega)]
    have hs : ((m:ℝ)+1)*w (m+1) = (1-p)*((j+1+d:ℕ)+m+1)*w m := step _ _ _
    rw [hM]
    push_cast at hs ⊢
    linear_combination x (j+m+2)*hs
  have hZ : (m+1:ℝ)*x (j+m+2) < (M:ℝ)*x (j+m+1) := by
    have e := (hx (j+m+1)).2
    rw [hM]
    push_cast at e ⊢
    have k : 0 < (j+1+c)*x (j+m+2) := mul_pos (by positivity) (hx _).1
    linarith only [e,k]
  have h' : 0 < score d p c f j := by
    have t : HasSum z (score d p c f j) := residual d hp hu c f
      (cut_bound (Profile.bound hc hx) _) j
    rw [← t.tsum_eq,tsum_eq_sum hz, Finset.sum_range_succ, Finset.sum_range_succ,
      add_assoc, end_eq]
    exact add_pos_of_nonneg_of_pos hu' (add_pos_of_nonneg_of_pos (hpos m)
      (mul_pos (weight_pos hq _ _) (sub_pos.mpr hZ)))
  have hy : 0 < f (j+1) := by
    rw [show f (j+1) = x (j+1) from ite_eq_left (by omega)]
    exact (hx _).1
  have hb := cut_bound (Profile.bound hc hx) M
  rw [score_eq hp hu hb hy] at h'
  exact sub_pos.mp (pos_of_mul_pos_right h' (mul_pos hp (raw_pos hp hu hb hy d)).le)

/-- Weighting by the observed count singles out a retained occurrence. See `lem:marked`. -/
theorem marked (n j : ℕ) (p : ℝ) :
    (j+1 : ℝ) * (((n+1).choose (j+1) : ℝ)*p^(j+1)*(1-p)^(n-j)) =
      p*(n+1)*((n.choose j : ℝ)*p^j*(1-p)^(n-j)) := by
  have h : (n+1:ℝ)*(n.choose j : ℝ) = (((n+1).choose (j+1):ℕ):ℝ)*(j+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n j
  rw [pow_succ]
  linear_combination -p*p^j*(1-p)^(n-j)*h

end PriceSample
