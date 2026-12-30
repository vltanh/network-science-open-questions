module

public import MayerRatios.SwitchDom
public import MayerRatios.SwitchCount
public import MayerRatios.SwitchLoss

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier Threshold

variable {y b p : ℝ} {s t : ℂ}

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

lemma dominated_near {U : Set ℂ} (hp : 0 < p) (hp' : p ≤ 1)
    (ha : AnalyticOnNhd ℂ P upper)
    (he : ∀ z ∈ upper, H 1 p z (P z) = 0)
    (hz : z ∈ upper) (hd : ¬(square one_pos le_rfl hp hp').Leads z (P z))
    (ho : IsOpen U) (hs : U ⊆ upper) (hu : z ∈ U) :
    ∃ t ∈ U, ∃ v, (square one_pos le_rfl hp hp').Leads t v ∧ (P t).re < v.re := by
  let κ := square one_pos le_rfl hp hp'
  have hP : ∀ z ∈ upper, κ.H z (P z) = 0 := he
  have hcrit := regular_branch upperOpen ha hP hz
  have hder : deriv (κ.H z) (P z) ≠ 0 := by
    rw [derivH (hP z hz)]
    exact div_ne_zero hcrit (H_ne (hP z hz))
  have hv : ∃ t, H 1 p z t = 0 ∧ t ≠ P z ∧ (P z).re ≤ t.re := by
    by_contra! hn
    exact hd ⟨he z hz,hder,hn⟩
  obtain ⟨t,ht,ht',h⟩ := hv
  obtain ⟨V,hV,hvo,hvz⟩ := _root_.mem_nhds_iff.mp
    (localInverse ho (ha.mono hs) (fun x hx => hP x (hs hx)) hu)
  obtain ⟨s',hs',t',ht'',he'⟩ := separate hp hp' (shared (he z hz) ht) ht'.symm hvo hvz
  obtain ⟨hn,ha',h'⟩ := hV hs'
  refine choose_leader (κ := κ) ho (ha.mono hs) ha' (s := t') ((pair_iff hn).mp ht'') ?_
  rw [h']
  linarith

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

/-- A change of dominance produces nearby simple dominant roots of different branches. -/
theorem neighbours (hp : 0 < p) (hp' : p ≤ 1) {P : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ P upper) (he : ∀ z ∈ upper, H 1 p z (P z) = 0)
    (h₀ : ∃ z ∈ upper, (square one_pos le_rfl hp hp').Leads z (P z))
    (h₁ : ∃ z ∈ upper, ∃ w, H 1 p z w = 0 ∧ (P z).re < w.re) :
    ∃ s ∈ upper, ∃ t ∈ upper, (∀ w : ℂ, ‖w‖ ≤ 2 → s+(t-s)*w ∈ upper) ∧
      (square one_pos le_rfl hp hp').Leads s (P s) ∧
      ∃ v, (square one_pos le_rfl hp hp').Leads t v ∧ (P t).re < v.re := by
  let κ := square one_pos le_rfl hp hp'
  obtain ⟨z,hz,h₁',hcl⟩ := interface (κ := κ) ha he h₀ h₁
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (upperOpen.mem_nhds hz)
  have h : 0 < r/6 := by positivity
  obtain ⟨s,hs,he'⟩ := Metric.mem_closure_iff.mp hcl (r/6) h
  have hs' : s ∈ ball z (r/6) := by rw [mem_ball,dist_comm]; exact he'
  have hsub' : ball z (r/6) ⊆ upper := (ball_subset_ball (by linarith)).trans hsub
  obtain ⟨t,ht,hv⟩ := dominated_near hp hp' ha he hz h₁' isOpen_ball hsub' (mem_ball_self h)
  exact ⟨s,hs.1,t,hsub' ht,fun w hw => hsub (composed_disk hr hs' ht w hw),hs.2,hv⟩

end
end MayerRatios.Switch
