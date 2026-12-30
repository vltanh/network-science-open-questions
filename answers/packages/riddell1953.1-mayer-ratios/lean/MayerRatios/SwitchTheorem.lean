module

public import MayerRatios.SwitchNear
public import MayerRatios.SwitchLoss
public import MayerRatios.LowBarrier

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Switch Barrier Threshold

lemma Switch.seed {κ : Fluid} {r : ℝ} {P : ℂ → ℂ} (hr : 0 < r)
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

/-- At full width there is a sharp transition in the limiting location of partition zeros. -/
theorem barrierTransition :
    let K := sInf {r : ℝ | ∃ y b : ℝ, 0 < y ∧ y < Real.pi ∧
      (0 < -Real.cos y ∧ 0 < b ∧ ∃ v : ℝ, Real.pi < v ∧ 1+2*b*Real.cos v = 0 ∧
        Real.sinc y*v = 2*b*(-Real.cos y)*Real.sin v) ∧
      r = b*Real.exp ((-Real.cos y+b)/Real.sinc y)/(1+2*b*(-Real.cos y))}
    0 < K ∧ ∀ p : ℝ, 0 < p → p ≤ 1 →
      ((1-p)/p ≤ K → ∀ A : Set ℂ, IsCompact A →
        (∀ z ∈ A, z.im ≠ 0 ∨ -radius (barrier 1 p) < z.re) →
        ∀ᶠ L : ℝ in atTop, ∀ z ∈ A, gasSum (barrier 1 p) (Set.Icc 0 (fun _ => L)) z ≠ 0) ∧
      (K < (1-p)/p → ∃ A : Set ℂ, IsCompact A ∧ (∀ z ∈ A, 0 < z.im) ∧
        ∃ η : ℝ, 0 < η ∧ ∀ᶠ L : ℝ in atTop,
          zerosAtLeast (gasSum (barrier 1 p) (Set.Icc 0 (fun _ => L))) A (η*L)) := by
  refine ⟨Switch.critical,?_⟩
  intro p hp hp'
  let κ := square one_pos le_rfl hp hp'
  obtain ⟨hf,hl⟩ := law_laplace κ
  have hr := (activityLaw (by decide) hf).1
  obtain ⟨P,ha,he,hi,hx⟩ := barrier_branch one_pos le_rfl hp hp'
  constructor
  · intro hk A hA h
    apply withoutZeros (κ := κ) (P := P) hf hl _ A hA (fun ⦃z⦄ hz => h z hz)
    refine lead_cut hr ha he (fun z hz t => branch_no_tie one_pos le_rfl hp hp'
      hr ha he hi hx ?_ hz)
    intro z s t hz hs ht h₁ h₂ h₃ h₄
    by_contra hn
    exact (dominates hp hp' hk h₁ h₂ h₃ (by
      rwa [show g p s = z from activity_eq (κ := κ) hs]) (shared hs ht) hn).ne h₄
  intro hk
  have h₀ := Switch.seed (κ := κ) hr ha he hx
  have h₁ := loss hp hp' hk ha he hx
  have hU : ∀ z ∈ upper, κ.H z (P z) = 0 := fun z hz => he z (upper_cut _ hz)
  have hA := ha.mono (upper_cut _)
  obtain ⟨s,hs,t,ht,hd,h₀',v,h₁',hb⟩ := neighbours hp hp' hA hU h₀ h₁
  obtain ⟨A,hA',hU',h⟩ := localCount hA hU hs ht hd h₀' h₁' hb
  exact ⟨A,hA',fun _ hz => hU' hz,h⟩

end
end MayerRatios
