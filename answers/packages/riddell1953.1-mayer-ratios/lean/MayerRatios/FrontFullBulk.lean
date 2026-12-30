module

public import MayerRatios.FrontFullLimit
public import MayerRatios.Bulk

@[expose] public section

namespace MayerRatios.Front.Full

open Filter Topology Finset MeasureTheory Metric
open scoped Classical
noncomputable section

variable {d : ℕ} {f : Space d → ℝ} {r h : ℝ}

/-- No geometric majorant with a larger radius can dominate every bulk coefficient. -/
lemma large_coefficient (hd : 0 < d) (hf : Repulsive f) (hr : radius f < r) (K : ℝ) :
    ∃ k : ℕ, K / r^k < |mayer f k| := by
  by_contra! hn
  obtain ⟨a,ha,ha'⟩ := exists_between hr
  have hp := (activityLaw hd hf).1.trans ha
  have hr' := hp.trans ha'
  have he : ‖(a:ℂ)‖ = a := by rw [Complex.norm_real,Real.norm_of_nonneg hp.le]
  have hs := summable_geometric_of_lt_one (show 0 ≤ a/r by positivity)
    ((div_lt_one hr').mpr ha')
  refine (activityLaw hd hf).2.2.2 (a:ℂ) (ha.trans_eq he.symm)
    (Summable.of_norm_bounded (hs.mul_left K) (fun k => ?_))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow,he,div_pow,
    ← mul_div_assoc,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (hn k) (pow_nonneg hp.le k)

lemma patch_pos (hd : 0 < d) (hh : 0 < h) {n : ℕ} {A : Set (Space d)}
    (hA : MeasurableSet A) {x : Space d} (hx : x ∈ centres A (side h n) h) :
    0 < volume.real (A ∩ closedBall x (side h n)) := by
  have h₁ := (patch_volume (side_pos hh n).le hA hx).1
  linarith only [h₁,side_large hd hh n,hh]

/-- A fixed Taylor coefficient exceeds the proposed bound uniformly on sufficiently full patches. -/
lemma witness (hd : 0 < d) (hf : Repulsive f) (hr : radius f < r) (hh : 0 < h) (K : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∃ k : ℕ, ∀ A : Set (Space d), MeasurableSet A → ∀ x ∈ centres A L h,
      0 < volume.real (A ∩ closedBall x L) ∧
      K / r^k < |clusterCoeff f (A ∩ closedBall x L) k| / volume.real (A ∩ closedBall x L) := by
  obtain ⟨k,hk⟩ := large_coefficient hd hf hr K
  suffices he : ∃ n : ℕ, ∀ A : Set (Space d), MeasurableSet A →
      ∀ x ∈ centres A (side h n) h,
        K / r^k < |clusterCoeff f (A ∩ closedBall x (side h n)) k| /
          volume.real (A ∩ closedBall x (side h n)) by
    obtain ⟨n,hn⟩ := he
    exact ⟨side h n,side_pos hh n,k,fun A hA x hx => ⟨patch_pos hd hh hA hx,hn A hA x hx⟩⟩
  by_contra! hbad
  choose A ha x hx hu using hbad
  have hb (n) := (ha n).inter (measurableSet_closedBall (x := x n) (ε := side h n))
  have hv (n) := patch_pos hd hh (ha n) (hx n)
  have ht := Shore.folnerCoeff hf hb hv (patches hd hh ha hx) k
  rw [graphMayer_eq_mayer hf] at ht
  obtain ⟨n,hn⟩ := (ht.abs.eventually (eventually_gt_nhds hk)).exists
  exact (hu n).not_gt (by simpa only [abs_div,abs_of_pos (hv n)] using hn)

end
end MayerRatios.Front.Full
