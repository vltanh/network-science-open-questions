module

public import Entrance.SmallSteps

@[expose] public section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Wiener

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {B : Ω → ℝ → ℝ} {T : Ω → ℕ → ℝ} {c : ℕ → ℝ} {u v z a : ℝ}

open Driver

theorem bridge_bound {x y d K e z : ℝ} (he : e = 1 ∨ e = -1)
    (hs : e*x ≤ 0) (hx : |x| ≤ (K+1)*d) (hy : d < e*y)
    (hb : |y| ≤ K*d) (hz : |z| ≤ d) : |x+y-z| ≤ (K+1)*d := by
  rw [abs_le] at hx hb hz ⊢
  rcases he with rfl | rfl <;> constructor <;> linarith

theorem follow_add (h : DriverLaw μ B T c) [IsProbabilityMeasure μ] {ω : Ω}
    {f : ℝ → ℝ} {d e K : ℝ} (hv : 0 ≤ v) (hd : 0 < d)
    (he : e = 1 ∨ e = -1) (hf : Continuous f)
    (hf' : ∀ w ∈ Set.Icc v (v+d), |f w - f v| ≤ Real.sqrt d)
    (hp : past B v ω ∈ follow f v ((K+1)*Real.sqrt d) ((2*K+2)*Real.sqrt d))
    (hs : e*(past B v ω v - f v) ≤ 0)
    (hw : shifted B v ω ∈ step d K e) :
    past B (v+d) ω ∈ follow f (v+d) ((K+1)*Real.sqrt d) ((2*K+2)*Real.sqrt d) := by
  obtain ⟨hpv,hpa⟩ := (follow_iff h hf hv _ _).mp hp
  obtain ⟨hwe,hwa⟩ := step_bound hd ((shifted_law h hv).continuousB ω) hw
  have hin (w : ℝ) (hvw : v ≤ w) (hwd : w ≤ v + d) :
      |B ω w - B ω v| ≤ K * Real.sqrt d := by
    have := hwa (w-v) ⟨by linarith, by linarith⟩
    simpa only [shifted, max_eq_right (sub_nonneg.mpr hvw), add_sub_cancel] using this
  simp only [past, min_self, max_eq_right hv] at hs
  simp only [shifted, max_eq_right hd.le] at hwe
  refine (follow_iff h hf (add_nonneg hv hd.le) _ _).mpr ⟨?_,?_⟩
  · have hh := bridge_bound he hs hpv hwe (hin (v+d) (by linarith) le_rfl)
      (hf' (v+d) ⟨by linarith,le_rfl⟩)
    convert hh using 2
    ring
  · rintro w ⟨hw₀,hwd⟩
    rcases le_total w v with h'|h'
    · exact hpa w ⟨hw₀,h'⟩
    · have ha := hin w h' hwd
      have hb := hf' w ⟨h',hwd⟩
      rw [abs_le] at ha hb hpv ⊢
      constructor <;> linarith

/-- At a mesh point the endpoint error has a prescribed sign on a positive
part of the event. The next increment can reduce that error independently. -/
theorem track [IsProbabilityMeasure μ] (h : DriverLaw μ B T c)
    {d K : ℝ} (hd : 0 < d) (hK : 1 ≤ K) (hb : 4*normalTail K < normalTail 1)
    {f : ℝ → ℝ} (hf : Continuous f) (h₀ : f 0 = 0)
    (hf' : ∀ v w : ℝ, 0 ≤ v → v ≤ w → w ≤ 1 → w ≤ v+d → |f w - f v| ≤ Real.sqrt d)
    (j : ℕ) (hj : (j:ℝ)*d ≤ 1) :
    0 < μ.real (past B (j*d) ⁻¹' follow f (j*d) ((K+1)*Real.sqrt d) ((2*K+2)*Real.sqrt d)) := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    have ha : (past B 0 ⁻¹' follow f 0 ((K+1)*Real.sqrt d) ((2*K+2)*Real.sqrt d)) =ᵐ[μ]
        Set.univ := by
      filter_upwards [h.brownian.eval_zero_ae_eq_zero] with ω hω
      change B ω 0 = 0 at hω
      simp only [Set.mem_preimage, follow_iff h hf le_rfl, Set.Icc_self, Set.mem_singleton_iff,
        Set.mem_univ, iff_true, forall_eq, hω, h₀, sub_self, abs_zero]
      have hk : 0 < K := by linarith
      constructor <;> positivity
    rw [measureReal_congr ha, probReal_univ]
    exact one_pos
  | succ j ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hj ⊢
    have hv : 0 ≤ (j:ℝ)*d := by positivity
    obtain ⟨e,S,he,hm,hS,hsub,hsgn⟩ := direction (ih (by linarith))
    have hp := mul_pos (step_pos (shifted_law h hv) hd hK hb he) hS
    rw [← independent_measure (split_path h hv) (step_meas ..) hm] at hp
    apply hp.trans_le (measureReal_mono _)
    rintro ω ⟨hw,hp⟩
    exact follow_add h hv hd he hf (fun w hw => hf' _ _ hv hw.1 (hw.2.trans hj) hw.2)
      (hsub hp) (hsgn _ hp) hw

theorem approx_step {d : ℝ} (hd : 0 < d) (hu : (|a|+1)*Real.sqrt d ≤ 1)
    (hw : 0 ≤ v) (hw' : v ≤ u) (hw'' : u ≤ 1) (h : u ≤ v+d) :
    |(-a*u+u^2/2)-(-a*v+v^2/2)| ≤ Real.sqrt d := by
  have h₁ : |-a+(u+v)/2| ≤ |a|+1 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ (u+v)/2)]
    linarith
  have h₂ := mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg d)
  rw [mul_assoc, Real.mul_self_sqrt hd.le, one_mul] at h₂
  rw [show -a*u+u^2/2-(-a*v+v^2/2) = (-a+(u+v)/2)*(u-v) by ring,
    abs_mul, abs_of_nonneg (sub_nonneg.mpr hw')]
  exact le_trans (mul_le_mul h₁ (by linarith : u-v ≤ d) (sub_nonneg.mpr hw')
      (by positivity)) h₂

theorem support [IsProbabilityMeasure μ] (h : DriverLaw μ B T c)
    (t r ε : ℝ) (hε : 0 < ε) : 0 < μ.real (tube B t r ε) := by
  obtain ⟨K,hK,hb⟩ := choose_band
  have hd : Tendsto (fun n : ℕ => Real.sqrt (1/((n:ℝ)+1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.sqrt
  obtain ⟨n,hn,hn'⟩ := (((hd.const_mul (|t+r|+1)).eventually
    (gt_mem_nhds (by simp : (|t+r|+1)*0 < 1))).and ((hd.const_mul (2*K+2)).eventually
    (gt_mem_nhds (by simpa using hε : (2*K+2)*0 < ε)))).exists
  let d := 1/((n:ℝ)+1)
  have hpos : 0 < d := by unfold d; positivity
  have hn₁ : ((n+1 : ℕ):ℝ)*d = 1 := by
    simp only [Nat.cast_succ, d]
    field_simp
  let f := fun w : ℝ => -(t+r)*w+w^2/2
  have hf : Continuous f := by unfold f; fun_prop
  have hq := track h hpos hK hb hf (by simp [f])
    (fun _ _ hw hw' hw'' hz => approx_step hpos (le_of_lt hn) hw hw' hw'' hz)
    (n+1) hn₁.le
  rw [hn₁] at hq
  apply hq.trans_le (measureReal_mono _)
  intro ω hω w hw
  have h' := ((follow_iff h hf zero_le_one _ _).mp hω).2 w hw
  rw [show basePath B t ω w - r*w = -(B ω w - f w) by unfold basePath f; ring, abs_neg]
  exact h'.trans_lt hn'

end Wiener
end Entrance
