module

public import MayerRatios.SwitchCount
public import MayerRatios.SwitchInverse
public import MayerRatios.BarrierPositive

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier Threshold

variable {s t : ℂ}

variable {P : ℂ → ℂ} {κ : Fluid} {z : ℂ}
open Metric Set

lemma interface (ha : AnalyticOnNhd ℂ P upper)
    (he : ∀ z ∈ upper, κ.H z (P z) = 0)
    (h₀ : ∃ z ∈ upper, κ.Leads z (P z))
    (h₁ : ∃ z ∈ upper, ∃ w, κ.H z w = 0 ∧ (P z).re < w.re) :
    ∃ z ∈ upper, ¬κ.Leads z (P z) ∧
      z ∈ closure {w | w ∈ upper ∧ κ.Leads w (P w)} := by
  let A := {w | w ∈ upper ∧ κ.Leads w (P w)}
  have ha' : IsOpen A :=
    isOpen_iff_mem_nhds.mpr fun _ hw => leader_local upperOpen ha he hw.1 hw.2
  have hu : IsPreconnected upper :=
    (convex_halfSpace_gt Complex.imLm.isLinear (0:ℝ)).isPreconnected
  obtain ⟨x,hx,hl⟩ := h₀
  by_contra! h
  have hs : upper ⊆ A ∪ (closure A)ᶜ := by
    intro t ht
    by_cases hd : κ.Leads t (P t)
    · exact Or.inl ⟨ht,hd⟩
    exact Or.inr (h t ht hd)
  have hdis : Disjoint A (closure A)ᶜ := disjoint_left.mpr
    (fun _ h₁ h₂ => h₂ (subset_closure h₁))
  obtain ⟨t,ht,w,hw,hm⟩ := h₁
  have ht' := (hu.subset_left_of_subset_union ha' isClosed_closure.isOpen_compl
    hdis hs ⟨x,hx,hx,hl⟩ ht).2
  exact hm.not_ge (ht'.2.2 w hw (fun hh => hm.ne (congrArg Complex.re hh.symm))).le

lemma composed_disk {r : ℝ} (hr : 0 < r) (hs : s ∈ ball z (r/6))
    (ht : t ∈ ball z (r/6)) (w : ℂ) (hw : ‖w‖ ≤ 2) :
    s+(t-s)*w ∈ ball z r := by
  rw [mem_ball_iff_norm] at hs ht ⊢
  rw [add_sub_right_comm]
  have h : ‖t-s‖ < r/3 :=
    (norm_sub_le_norm_sub_add_norm_sub t z s).trans_lt (by rw [norm_sub_rev z s]; linarith)
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [norm_mul]
  linarith [mul_le_mul_of_nonneg_left hw (norm_nonneg (t-s))]

lemma seed {κ : Fluid} {r : ℝ} {P : ℂ → ℂ} (hr : 0 < r)
    (ha : AnalyticOnNhd ℂ P (cut r)) (he : ∀ z ∈ cut r, κ.H z (P z) = 0)
    (hx : ∀ x : ℝ, 0 < x → (P x).im = 0 ∧ 0 < (P x).re) :
    ∃ z ∈ upper, κ.Leads z (P z) := by
  have h : ((1:ℝ):ℂ) ∈ cut r := Or.inr (by rw [Complex.ofReal_re]; linarith)
  have hv := leader_local (open_cut _) ha he h (lead_real one_pos (hx 1 one_pos).1 (he _ h))
  have ht : Tendsto (post 1) (𝓝[>] 0) (𝓝 ((1:ℝ):ℂ)) := by
    simpa only [post_zero] using ((continuous_post 1).tendsto 0).mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  obtain ⟨u,⟨_,hu⟩,hp⟩ := ((ht.eventually hv).and self_mem_nhdsWithin).exists
  exact ⟨_,by change 0 < (post 1 u).im; rwa [post_im],hu⟩

end
end MayerRatios.Switch
