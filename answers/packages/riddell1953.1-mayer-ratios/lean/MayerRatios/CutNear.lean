module

public import MayerRatios.CutLead
public import MayerRatios.SwitchNear
public import MayerRatios.SwitchCount
public import MayerRatios.SwitchLoss

@[expose] public section

namespace MayerRatios.Cut

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier Threshold Switch

variable {y b p : ℝ} {s t : ℂ}

variable {P : ℂ → ℂ} {κ : Fluid} {z : ℂ}
open Metric Set

lemma dominated_near {U : Set ℂ}
    (ha : AnalyticOnNhd ℂ P upper)
    (he : ∀ z ∈ upper, κ.H z (P z) = 0)
    (hz : z ∈ upper) (hd : ¬κ.Leads z (P z))
    (ho : IsOpen U) (hs : U ⊆ upper) (hu : z ∈ U) :
    ∃ t ∈ U, ∃ v, κ.Leads t v ∧ (P t).re < v.re := by
  have hcrit := regular_branch upperOpen ha he hz
  have hder : deriv (κ.H z) (P z) ≠ 0 := by
    rw [derivH (he z hz)]
    exact div_ne_zero hcrit (H_ne (he z hz))
  have hv : ∃ t, κ.H z t = 0 ∧ t ≠ P z ∧ (P z).re ≤ t.re := by
    by_contra! hn
    exact hd ⟨he z hz,hder,hn⟩
  obtain ⟨t,ht,ht',h⟩ := hv
  obtain ⟨V,hV,hvo,hvz⟩ := _root_.mem_nhds_iff.mp
    (localInverse ho (ha.mono hs) (fun x hx => he x (hs hx)) hu)
  obtain ⟨s',hs',t',ht'',he'⟩ := Cut.separate κ (Cut.shared (he z hz) ht) ht'.symm hvo hvz
  obtain ⟨hn,ha',h'⟩ := hV hs'
  refine choose_leader (κ := κ) ho (ha.mono hs) ha' (s := t') ((Cut.same_iff hn).mp ht'') ?_
  rw [h']
  linarith

/-- A change of dominance produces nearby simple dominant roots of different branches. -/
theorem pairOfLeaders {P : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ P upper) (he : ∀ z ∈ upper, κ.H z (P z) = 0)
    (h₀ : ∃ z ∈ upper, κ.Leads z (P z))
    (h₁ : ∃ z ∈ upper, ∃ w, κ.H z w = 0 ∧ (P z).re < w.re) :
    ∃ s ∈ upper, ∃ t ∈ upper, (∀ w : ℂ, ‖w‖ ≤ 2 → s+(t-s)*w ∈ upper) ∧
      κ.Leads s (P s) ∧
      ∃ v, κ.Leads t v ∧ (P t).re < v.re := by
  obtain ⟨z,hz,h₁',hcl⟩ := interface (κ := κ) ha he h₀ h₁
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (upperOpen.mem_nhds hz)
  have h : 0 < r/6 := by positivity
  obtain ⟨s,hs,he'⟩ := Metric.mem_closure_iff.mp hcl (r/6) h
  have hs' : s ∈ ball z (r/6) := by rw [mem_ball,dist_comm]; exact he'
  have hsub' : ball z (r/6) ⊆ upper := (ball_subset_ball (by linarith)).trans hsub
  obtain ⟨t,ht,hv⟩ := dominated_near ha he hz h₁' isOpen_ball hsub' (mem_ball_self h)
  exact ⟨s,hs.1,t,hsub' ht,fun w hw => hsub (composed_disk hr hs' ht w hw),hs.2,hv⟩

end
end MayerRatios.Cut
