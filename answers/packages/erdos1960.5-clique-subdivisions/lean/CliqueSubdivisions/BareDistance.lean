module

public import CliqueSubdivisions.BareDistanceRegular

@[expose] public section

namespace CliqueSubdivisions.Bare

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- On a regular core the search budget lies below the distance scale. -/
theorem distance_scale {z : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/16)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop) :
    ∀ᶠ n in atTop,
      let J := ⌊(1-8*δ)*reach n (z n)⌋₊
      let B := roots n (z n) δ
      ∀ S : EdgeSet n, Regular (z n) (δ/100) S →
        32 ≤ coreSize S ∧ 160*coreCost S ≤ coreSize S ∧ ¬ hubs (B+1) 1 S ∧
        B ≤ supply (host S) 3 ∧ 2*J+1 < volume S ∧
        shortBound B B J (2*(coreSize S:ℝ)+coreSurplus S)
          ((coreCost S:ℝ)-coreSurplus S) ≤ (surplusScale n (z n))^(-δ/3) := by
  filter_upwards [hz, hs.eventually_le_const (show (0:ℝ)<1/10000 by norm_num),
    hg.eventually (distance_eventually hδ)] with n h₀ h₁ h₂
  intro J B S h
  have hg : 256 ≤ surplusScale n (z n) := h₂.1
  obtain ⟨hh,hc⟩ := distance_size hδ' h₀ h₁ hg h
  exact ⟨hh,hc,distance_rank hδ hg h,distance_capacity hδ' hg h,
    distance_profile hδ hδ' h₀ h₁ hg h₂.2.1 h₂.2.2 h⟩

/-- Probability of a regular core with a short route between selected high vertices. -/
theorem distance_bound {z : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/16)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop) :
    ∀ᶠ n in atTop,
      let J := ⌊(1-8*δ)*reach n (z n)⌋₊
      let B := roots n (z n) δ
      ∀ w : EdgeSet n → ℝ, (∀ S, 0 ≤ w S) → (∑ S, w S) = 1 →
        (∀ S T, S.card = T.card → w S = w T) →
        prob w (fun S => Regular (z n) (δ/100) S ∧ close B J S) ≤
          16 * (surplusScale n (z n))^(-δ/3) := by
  filter_upwards [distance_scale hδ hδ' hz hs hg,hg.eventually (eventually_gt_atTop 0)] with n he h₀
  intro J B w hw hw₁ hc
  have hg' : 0 < surplusScale n (z n) := h₀
  refine (prob_mono hw ?_).trans
    (close_bound B B J n ((surplusScale n (z n))^(-δ/3)) (by positivity) w hw hw₁ hc)
  rintro S ⟨hr,hc'⟩
  obtain ⟨ha,hb,hc,_,hd,he'⟩ := he S hr
  exact ⟨ha,hb,hc,hd,he',hc'⟩

end

end CliqueSubdivisions.Bare
