module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

@[expose] public section

namespace MayerRatios.Profile.Domain

open Filter Topology MeasureTheory Metric
open scoped Classical
noncomputable section

variable {D : Set ℂ} {F : ℕ → ℂ → ℂ} {x : ℂ} {r R M : ℝ}

/-- Apply the maximum principle to the quotient by a power on a closed annulus. -/
private lemma annulus {f : ℂ → ℂ} (hr : 0 < r) (hR : 0 < R) (k : ℕ)
    (hf : DifferentiableOn ℂ f (closedBall x R)) (C : ℝ)
    (hi : ∀ z ∈ sphere x r, ‖f z‖ ≤ C * r^k)
    (ho : ∀ z ∈ sphere x R, ‖f z‖ ≤ C * R^k)
    {z : ℂ} (hz : z ∈ closedBall x R \ ball x r) : ‖f z‖ ≤ C * ‖z-x‖^k := by
  let A := closedBall x R \ ball x r
  have hc : IsClosed A := isClosed_closedBall.sdiff isOpen_ball
  have hb : Bornology.IsBounded A := isBounded_closedBall.subset Set.sdiff_subset
  have hn (w : ℂ) (hw : w ∈ A) : 0 < ‖w-x‖ :=
    hr.trans_le (le_of_not_gt fun h => hw.2 (mem_ball_iff_norm.mpr h))
  have hd : DiffContOnCl ℂ (fun w => f w / (w-x)^k) A := by
    apply DifferentiableOn.diffContOnCl
    rw [hc.closure_eq]
    exact (hf.mono Set.sdiff_subset).fun_div (by fun_prop)
      (fun w hw => pow_ne_zero _ (norm_pos_iff.mp (hn w hw)))
  have hfr (w : ℂ) (hw : w ∈ frontier A) : ‖f w / (w-x)^k‖ ≤ C := by
    rw [norm_div,norm_pow]
    rcases frontier_inter_subset (closedBall x R) (ball x r)ᶜ hw with h|h
    · have hh := frontier_closedBall_subset_sphere h.1
      rw [mem_sphere_iff_norm.mp hh,div_le_iff₀ (pow_pos hR k)]
      exact ho w hh
    have hh := frontier_ball_subset_sphere (show w ∈ frontier (ball x r) by
      rw [← frontier_compl]; exact h.2)
    rw [mem_sphere_iff_norm.mp hh,div_le_iff₀ (pow_pos hr k)]
    exact hi w hh
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le hb hd hfr (subset_closure hz)
  rwa [norm_div,norm_pow,div_le_iff₀ (pow_pos (hn z hz) k)] at h

def small (F : ℕ → ℂ → ℂ) (D : Set ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z ∈ D, ‖F n z‖ < ε

/-- Convergence on a small disk propagates to a fixed fraction of any disk with
uniform bounds on its boundary. -/
private lemma enlarge (hr : 0 < r) (hR : 0 < R) (hM : 0 < M)
    (hf : ∀ n, DifferentiableOn ℂ (F n) (closedBall x R))
    (hb : ∀ᶠ n in atTop, ∀ z ∈ sphere x R, ‖F n z‖ ≤ M)
    (hs : small F (closedBall x r)) : small F (closedBall x (R/2)) := by
  intro ε hε
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hM) (by norm_num : (1:ℝ)/2 < 1)
  let C := M / R^k
  have hC : 0 < C := by unfold C; positivity
  have hh : C * (R/2)^k < ε := by
    refine lt_of_eq_of_lt ?_ ((lt_div_iff₀' hM).mp hk)
    unfold C
    rw [div_pow,div_pow,one_pow]
    field_simp
  filter_upwards [hb,hs ε hε,hs (C*r^k) (by positivity)] with n hn h₁ h₂
  intro z hz
  by_cases hi : z ∈ ball x r
  · exact h₁ z (ball_subset_closedBall hi)
  have ho (w : ℂ) (hw : w ∈ sphere x R) : ‖F n w‖ ≤ C * R^k := by
    rw [show C * R^k = M from div_mul_cancel₀ M (pow_pos hR k).ne']
    exact hn w hw
  have h := annulus hr hR k (hf n) C
    (fun w hw => (h₂ w (sphere_subset_closedBall hw)).le) ho
    (z := z) ⟨closedBall_subset_closedBall (half_lt_self hR).le hz,hi⟩
  exact (h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_iff_norm.mp hz) k) hC.le)).trans_lt hh

/-- A bound on real parts suffices when the value at the centre is controlled. -/
private lemma boundary {g : ℂ → ℂ} (hR : 0 < R) (hM : 0 < M)
    (hg : DifferentiableOn ℂ g (ball x (2*R)))
    (hm : ∀ z ∈ ball x (2*R), (g z).re ≤ M)
    (hx : ‖g x‖ < 1) (z : ℂ) (hz : z ∈ sphere x R) : ‖g z‖ ≤ 2*M + 3 := by
  let T := fun w : ℂ => w+x
  have ht : Set.MapsTo T (ball 0 (2*R)) (ball x (2*R)) := by
    intro w hw
    rwa [mem_ball_iff_norm,show T w - x = w from add_sub_cancel_right w x,
      ← mem_ball_zero_iff]
  have hd : DifferentiableOn ℂ (g ∘ T) (ball 0 (2*R)) :=
    hg.comp (by unfold T; fun_prop) ht
  have hn := mem_sphere_iff_norm.mp hz
  have hp : z-x ∈ ball (0:ℂ) (2*R) := mem_ball_zero_iff.mpr (by linarith)
  have h := Complex.borelCaratheodory hM hd (fun _ hw => hm _ (ht hw)) (by positivity) hp
  simp only [Function.comp_apply,T,sub_add_cancel,zero_add,hn] at h
  refine h.trans ?_
  rw [show 2*R-R = R by ring]
  field_simp
  linarith

lemma propagate (hr : 0 < r) (hR : 0 < R) (hM : 0 < M)
    (hf : ∀ n, DifferentiableOn ℂ (F n) (ball x (2*R)))
    (hm : ∀ n, ∀ z ∈ ball x (2*R), (F n z).re ≤ M)
    (hs : small F (closedBall x r)) : small F (closedBall x (R/2)) := by
  refine enlarge hr hR (show 0 < 2*M + 3 by positivity)
    (fun n => (hf n).mono (closedBall_subset_ball (by linarith))) ?_ hs
  filter_upwards [hs 1 zero_lt_one] with n hn
  exact boundary hR hM (hf n) (hm n) (hn x (mem_closedBall_self hr.le))

end
end MayerRatios.Profile.Domain
