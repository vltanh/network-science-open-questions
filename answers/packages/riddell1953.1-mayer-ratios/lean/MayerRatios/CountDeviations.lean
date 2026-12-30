module

public import MayerRatios.CountClosed

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Counts

variable {Q : ℕ → ℕ → ℝ} {a t : ℕ → ℝ} {γ b y : ℝ}

lemma open_bound (hw : ∀ j, Weights (Q j)) (ha : Tendsto a atTop atTop)
    (ht : Tendsto t atTop atTop) (hp : Profiles Q a t γ) {G : Set ℝ} (hG : IsOpen G)
    (hG' : y ∈ G) (hy : 0 < y) (hb : cost y < b) :
    ∀ᶠ j in atTop, Real.exp (-a j * b) ≤ event (Q j) (a j) (t j) G := by
  obtain ⟨d,hd,hd'⟩ := exists_between hb
  obtain ⟨r,hr,hr'⟩ := exists_between hd'
  let c := 3/y
  let m := -3 * Real.log c
  have hc : 0 < c := by unfold c; positivity
  let U := {x : ℝ | x/c ∈ G ∧ (1-c)*(x/c)-m < d}
  have hu : IsOpen U := (hG.preimage (continuous_id.div_const c)).inter
    (isOpen_lt (((continuous_id.div_const c).const_mul (1-c)).sub continuous_const)
      continuous_const)
  have hu' : 3 ∈ U := by
    have he : 3/c = y := by unfold c; field_simp
    change 3/c ∈ G ∧ (1-c)*(3/c)-m < d
    rw [he]
    exact ⟨hG',(parameter hy).trans_lt hd⟩
  have htilt := hp.limit ht hc
  have ht' := htilt.eventually (eventually_gt_nhds (show m - (r-d) < m by linarith))
  have hs := concentrates hw ha (ht.const_mul_atTop hc) (hp.rescale hc) hu hu'
  filter_upwards [ht',hs,ha.eventually (eventually_gt_atTop 0),
    (ha.atTop_mul_const (sub_pos.mpr hr')).eventually (eventually_ge_atTop 1)] with j hj hs' hj' hn
  have hprob : Real.exp (-a j * r) * event (Q j) (a j) (c*t j) U ≤
      event (Q j) (a j) (t j) G := by
    apply untilt (hw j) hj'
    intro x hx
    change c*x/c ∈ G ∧ (1-c)*(c*x/c)-m < d at hx
    rw [mul_div_cancel_left₀ _ hc.ne'] at hx
    exact ⟨hx.1,by linarith only [hx.2,hj]⟩
  refine le_trans (le_trans ?_ (mul_le_mul_of_nonneg_left hs' (Real.exp_pos _).le)) hprob
  rw [mul_one_div,le_div_iff₀ (by norm_num),mul_comm,← le_div_iff₀ (Real.exp_pos _),← Real.exp_sub]
  linarith only [hn,Real.add_one_le_exp (-a j*r - -a j*b)]

end Counts

open Counts

/-- Exponential tilting of fixed-count integrals gives the deficit large deviation
principle whenever the pressure asymptotic holds at each positive multiple of t. -/
theorem countDeviations {Q : ℕ → ℕ → ℝ} (hq : ∀ j n, 0 ≤ Q j n)
    (hzero : ∀ j, 0 < Q j 0)
    (hsum : ∀ j, ∀ s : ℝ, Summable fun n => Q j n * Real.exp s ^ n)
    {a t : ℕ → ℝ} (ha : Tendsto a atTop atTop) (ht : Tendsto t atTop atTop)
    {γ : ℝ} (hp : ∀ c : ℝ, 0 < c →
      Tendsto (fun j => Real.log (Counts.grand (Q j) (c*t j)) / a j
        - c*t j + 3 * Real.log (c*t j) + 3) atTop (𝓝 γ)) :
    Counts.largeDeviations Q a t := by
  have hw (j) : Weights (Q j) := ⟨hq j,hzero j,hsum j⟩
  refine ⟨?_,fun _ hG _ hy hy' _ hb => open_bound hw ha ht hp hG hy hy' hb⟩
  intro F hF b hb
  rcases le_total 0 b with h|h
  · obtain ⟨b',hb',hu⟩ := closed_bound hw ha ht hp hF h hb
    filter_upwards [hu,ha.eventually (eventually_gt_atTop 0)] with j hj hj'
    exact hj.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hb'.le (neg_nonpos.mpr hj'.le)))
  filter_upwards [ha.eventually (eventually_gt_atTop 0)] with j hj
  exact ((hw j).bound _ _ F).trans (Real.one_le_exp_iff.mpr
    (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hj.le) h))

end
end MayerRatios
