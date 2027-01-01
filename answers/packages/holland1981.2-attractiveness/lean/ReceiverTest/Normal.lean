module

public import ReceiverTest.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace ReceiverTest

open Filter Topology

private theorem between (P : ℝ → ℝ) (c a x : ℝ) (hc : 0 < c) (ha : 0 ≤ a)
    (hs : ∀ x, P (-x) = 1 - P x)
    (hp : ∀ x, HasDerivAt P (c * Real.exp (-(x^2)/2)) x) :
    0 ≤ P x - P (x-a) ∧ P x - P (x-a) ≤ 2*P (a/2)-1 := by
  have mono := strictMono_of_hasDerivAt_pos hp (fun _ => by positivity)
  refine ⟨sub_nonneg.mpr (mono.monotone (by linarith)), ?_⟩
  let f (t : ℝ) := P t - P (t-a)
  have h (t : ℝ) : HasDerivAt f
      (c*Real.exp (-(t^2)/2) - c*Real.exp (-((t-a)^2)/2)) t := by
    simpa [f, Function.comp_def, Pi.sub_def] using
      (hp t).sub ((hp (t-a)).comp t ((hasDerivAt_id' t).sub_const a))
  have left (t : ℝ) (ht : t ≤ a/2) : f t ≤ 2*P (a/2)-1 := by
    have mf : MonotoneOn f (Set.Iic (a/2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Iic _) ?_ ?_ ?_
      · exact fun t _ => (h t).continuousAt.continuousWithinAt
      · exact fun t _ => (h t).differentiableAt.differentiableWithinAt
      · intro t hle
        have hi : t ≤ a/2 := interior_subset hle
        rw [(h t).deriv]
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hi ha])) hc.le)
    have inc := mf ht (Set.mem_Iic.mpr le_rfl) ht
    unfold f at *
    rw [show a/2-a = -(a/2) by ring, hs] at inc
    linarith
  rcases le_total x (a/2) with h1|h2
  · exact left x h1
  · have h3 := left (a-x) (by linarith)
    unfold f at h3
    rw [show a-x-a = -x by ring, show a-x = -(x-a) by ring, hs, hs] at h3
    linarith

/-- The largest difference of translated normal distribution functions occurs
at the midpoint. The approximation errors enter additively. See `thm:distance`. -/
theorem normalDistance (P F G : ℝ → ℝ) (c a ε η : ℝ)
    (hc : 0 < c) (ha : 0 ≤ a) (hs : ∀ x, P (-x) = 1 - P x)
    (hp : ∀ x, HasDerivAt P (c * Real.exp (-(x^2)/2)) x)
    (hf : cdfError F (fun x => P (x-a)) ε) (hg : cdfError G P η) :
    cdfError F G (2*P (a/2)-1 + ε + η) ∧
    2*P (a/2)-1 - ε - η ≤ |F (a/2) - G (a/2)| := by
  constructor
  · intro x
    obtain ⟨h1,h2⟩ := between P c a x hc ha hs hp
    have h3 := abs_le.mp (hf x)
    have h4 := abs_le.mp (hg x)
    rw [abs_le]
    constructor <;> linarith
  · have h := abs_le.mp (hf (a/2))
    dsimp at h
    rw [show a/2-a = -(a/2) by ring, hs] at h
    linarith [(abs_le.mp (hg (a/2))).1, neg_le_abs (F (a/2)-G (a/2))]

/-- Under uniform normal approximations the Kolmogorov distance tends to zero
if and only if the nonnegative shift does. See `thm:threshold`. -/
theorem normalThreshold (P : ℝ → ℝ) (F G : ℕ → ℝ → ℝ) (c : ℝ)
    (a ε η : ℕ → ℝ) (hc : 0 < c) (ha : ∀ n, 0 ≤ a n)
    (hs : ∀ x, P (-x) = 1 - P x)
    (hp : ∀ x, HasDerivAt P (c * Real.exp (-(x^2)/2)) x)
    (hf : ∀ n, cdfError (F n) (fun x => P (x-a n)) (ε n))
    (hg : ∀ n, cdfError (G n) P (η n))
    (he : Filter.Tendsto ε Filter.atTop (nhds 0))
    (hn : Filter.Tendsto η Filter.atTop (nhds 0)) :
    (∀ δ > 0, ∀ᶠ n in Filter.atTop, cdfError (F n) (G n) δ) ↔
      Filter.Tendsto a Filter.atTop (nhds 0) := by
  have mono := strictMono_of_hasDerivAt_pos hp (fun _ => by positivity)
  have p0 : 2*P 0 = 1 := by have h := hs 0; rw [neg_zero] at h; linarith
  have pair (n : ℕ) := normalDistance P (F n) (G n) c (a n) (ε n) (η n)
    hc (ha n) hs hp (hf n) (hg n)
  constructor
  · intro h
    rw [Metric.tendsto_nhds]
    intro δ hδ
    let b := (2*P (δ/2)-1)/3
    have hb : 0 < b := by unfold b; linarith [mono (show 0 < δ/2 by positivity)]
    filter_upwards [h b hb, he.eventually (gt_mem_nhds hb), hn.eventually (gt_mem_nhds hb)]
      with n hc' h1 h2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha n)]
    have : P (a n/2) < P (δ/2) := by
      have up := (pair n).2.trans (hc' (a n/2))
      change ε n < b at h1
      change η n < b at h2
      unfold b at *
      linarith
    linarith [mono.lt_iff_lt.mp this]
  · intro h δ hδ
    have pt : Tendsto (fun n => P (a n/2)) atTop (𝓝 (P 0)) := by
      apply (hp 0).continuousAt.tendsto.comp
      simpa using h.div_const 2
    have bd : Tendsto (fun n => 2*P (a n/2)-1 + ε n + η n) atTop (𝓝 0) := by
      simpa [p0] using (((pt.const_mul 2).sub_const 1).add he).add hn
    filter_upwards [bd.eventually (gt_mem_nhds hδ)] with n hn' x
    exact ((pair n).1 x).trans (le_of_lt hn')

end ReceiverTest
