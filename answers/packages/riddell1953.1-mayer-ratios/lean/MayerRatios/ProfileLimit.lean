module

public import MayerRatios.ProfileLimitPropagate
public import MayerRatios.ProfileLimitBranch

@[expose] public section

namespace MayerRatios.Profile.Domain

open Filter Topology MeasureTheory Metric
open scoped Classical
noncomputable section

variable {F : ℕ → ℂ → ℂ} {D : Set ℂ} {R : ℝ}

private def good (F : ℕ → ℂ → ℂ) := {x : ℂ | ∃ s ∈ 𝓝 x, small F s}

private lemma good_open (F : ℕ → ℂ → ℂ) : IsOpen (good F) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨s,hs,h⟩
  filter_upwards [eventually_eventually_nhds.mpr hs] with w hw
  exact ⟨s,hw,h⟩

private lemma extend (ho : IsOpen D) (hc : IsPreconnected D)
    (hf : ∀ n, DifferentiableOn ℂ (F n) D)
    (hb : ∀ K ⊆ D, IsCompact K → ∃ M : ℝ, 0 < M ∧ ∀ n, ∀ z ∈ K, (F n z).re ≤ M)
    (hi : (D ∩ good F).Nonempty) : D ⊆ good F := by
  apply hc.subset_of_closure_inter_subset (good_open _) hi
  rintro z ⟨hz,hz'⟩
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz')
  obtain ⟨M,hM,hm⟩ := hb (closedBall z r) hs (isCompact_closedBall _ _)
  obtain ⟨x,⟨s,hs',hh⟩,hx⟩ := mem_closure_iff.mp hz (r/8) (by positivity)
  obtain ⟨δ,hδ,hsub⟩ := nhds_basis_closedBall.mem_iff.mp hs'
  have hk : ball x (2*(r/4)) ⊆ closedBall z r :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall' (by rw [dist_comm]; linarith))
  have hd : small F (closedBall x δ) := by
    intro ε hε
    filter_upwards [hh ε hε] with n hn
    exact fun w hw => hn w (hsub hw)
  have he := propagate hδ (show 0 < r/4 by positivity) hM
    (fun n => (hf n).mono (hk.trans hs)) (fun n w hw => hm n w (hk hw)) hd
  exact ⟨_,closedBall_mem_nhds_of_mem (mem_ball.mpr (by linarith)),he⟩

/-- A common upper bound on real parts propagates compact convergence from the inner disk. -/
lemma compact_convergence {p : ℕ → ℂ → ℂ} {P : ℂ → ℂ} (hR : 0 < R)
    (hp : ∀ n, DifferentiableOn ℂ (p n) (lens R)) (hP : DifferentiableOn ℂ P (lens R))
    (hb : ∀ n, ∀ z ∈ lens R, (p n z).re ≤ ‖z‖)
    (hi : TendstoUniformlyOn p P atTop (ball 0 R)) :
    ∀ K ⊆ lens R, IsCompact K → TendstoUniformlyOn p P atTop K := by
  let F := fun n z => p n z - P z
  have hf (n) : DifferentiableOn ℂ (F n) (lens R) := (hp n).sub hP
  have hm (K : Set ℂ) (hs : K ⊆ lens R) (hc : IsCompact K) :
      ∃ M : ℝ, 0 < M ∧ ∀ n, ∀ z ∈ K, (F n z).re ≤ M := by
    have ht : ContinuousOn (fun z : ℂ => ‖z‖ - (P z).re) K :=
      continuous_norm.continuousOn.sub
        (Complex.continuous_re.comp_continuousOn (hP.continuousOn.mono hs))
    obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn ht
    refine ⟨max M 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
    intro n z hz
    unfold F
    rw [Complex.sub_re]
    calc
      _ ≤ ‖z‖ - (P z).re := sub_le_sub_right (hb n z (hs hz)) _
      _ ≤ ‖‖z‖ - (P z).re‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ _ := (hM z hz).trans (le_max_left _ _)
  have hs : small F (ball 0 R) := by
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hi ε hε] with n hn
    intro z hz
    rw [show ‖F n z‖ = dist (P z) (p n z) by rw [dist_comm,dist_eq_norm]]
    exact hn z hz
  have hg := extend (opened hR) (simple hR).isPathConnected.isConnected.isPreconnected hf hm
    ⟨0,origin hR,_,ball_mem_nhds 0 hR,hs⟩
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact (opened hR)).mp
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr ?_
  intro ε hε z hz
  obtain ⟨s,hz',he⟩ := hg hz
  refine ⟨s,mem_nhdsWithin_of_mem_nhds hz',?_⟩
  filter_upwards [he ε hε] with n hn
  intro w hw
  rw [dist_comm,dist_eq_norm]
  exact hn w hw

end
end MayerRatios.Profile.Domain

namespace MayerRatios.Profile

open Filter Topology MeasureTheory Metric Domain

/-- Normalized holomorphic logarithms converge throughout the common zero-free region. -/
theorem limitDomain {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {A : ℕ → Set (Space d)} (ha : ∀ n, MeasurableSet (A n)) (hv : ∀ n, 0 < volume.real (A n))
    (h : folner A)
    (hn : ∀ n (z : ℂ), ‖z‖ < radius f * (1 + (1+z.re/‖z‖)/2^35) →
      gasSum f (A n) z ≠ 0) :
    let Ω := {z : ℂ | ‖z‖ < radius f * (1 + (1+z.re/‖z‖)/2^35)}
    ∃ (P : ℂ → ℂ) (p : ℕ → ℂ → ℂ), DifferentiableOn ℂ P Ω ∧
      (∀ z : ℂ, ‖z‖ < radius f → P z = ∑' n, (graphMayer f n : ℂ) * z^n) ∧
      (∀ j, DifferentiableOn ℂ (p j) Ω ∧ p j 0 = 0 ∧ ∀ z ∈ Ω,
        gasSum f (A j) z = Complex.exp ((volume.real (A j) : ℂ) * p j z)) ∧
      ∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn p P atTop K := by
  intro Ω
  have hR := (activityLaw hd hf).1
  obtain ⟨P,hseries,hdiff⟩ := pressureContinuation hd hf
  have hP : DifferentiableOn ℂ P (lens (radius f)) :=
    fun z hz => (hdiff z hz).differentiableWithinAt
  have he (z : ℂ) (hz : ‖z‖ < radius f) :
      P z = ∑' n, (graphMayer f n : ℂ) * z^n := by
    rw [graphMayer_eq_mayer hf]
    exact (hseries z hz).tsum_eq.symm
  choose p hp hp₀ hlog hb hc using
    fun n => Domain.normalized hd hf (ha n) (hv n) (hn n)
  refine ⟨P,p,hP,he,fun n => ⟨hp n,hp₀ n,hlog n⟩,
    compact_convergence hR hp hP hb ?_⟩
  have hu := Shore.folnerDisk hd hf ha hv h
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n hn'
  intro z hz
  have hz' := mem_ball_zero_iff.mp hz
  rw [hc n z hz,he z hz']
  exact hn' z hz'.le

end MayerRatios.Profile
