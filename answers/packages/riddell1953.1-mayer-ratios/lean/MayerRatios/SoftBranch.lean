module

public import MayerRatios.SoftPressure
public import MayerRatios.GlueRay

@[expose] public section

namespace MayerRatios.Soft

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Slit Jacobi

variable {f : Space 1 → ℝ} {p : ℝ → ℝ} {s : ℂ} {r M b q : ℝ}

/-- Physical pressure as a function of activity. -/
def pressure (f : Space 1 → ℝ) (x : ℝ) := physicalPressure f (Real.log x)

def strip (R : ℝ) := {z : ℂ | 0 < z.im ∨ z.re ∈ Set.Ioo 0 R}

def axis (R : ℝ) := Complex.ofReal '' Set.Icc 0 R

/-- The inverse map along a bounded segment of the positive axis. -/
structure RealInverse (f : Space 1 → ℝ) (A : ℂ → ℂ) (R : ℝ) : Prop where
  law : Law f
  analytic : AnalyticOnNhd ℂ A (axis R)
  slope : ∀ x ∈ Set.Icc (0:ℝ) R, 0 < (deriv A x).re
  real : ∀ x ∈ Set.Icc (0:ℝ) R, (A x).im = 0
  physical : ∀ x ∈ Set.Ioo (0:ℝ) R, pressure f x ∈ Set.Ioo (0:ℝ) R ∧ A (pressure f x) = x

namespace RealInverse

variable {A : ℂ → ℂ} {R x : ℝ}

lemma of_control (hf : Law f) {δ : ℝ} (hc : Control b M δ f) (hM : R < M)
    (ha : AnalyticOnNhd ℂ A (axis R))
    (hd : ∀ x ∈ Set.Icc (0:ℝ) R, 0 < (deriv A x).re)
    (hi : ∀ x ∈ Set.Icc (0:ℝ) R, (A x).im = 0)
    (hu : ∀ s ∈ axis R, ∀ z : ℂ, ‖z‖ ≤ R → s = z * kernel f s z → A s = z) :
    RealInverse f A R := by
  refine ⟨hf,ha,hd,hi,?_⟩
  intro x hx
  obtain ⟨hp,he⟩ := identity hf hc hx.1 (hx.2.trans hM)
  have hx' : pressure f x < R := (((thermodynamic (by decide) hf.toRepulsive).2.1
    (Real.log x)).2.trans_eq (Real.exp_log hx.1)).trans_lt hx.2
  refine ⟨⟨hp,hx'⟩,hu _ ⟨_,⟨hp.le,hx'.le⟩,rfl⟩ _ ?_ he⟩
  rw [Complex.norm_real,Real.norm_of_nonneg hx.1.le]
  exact hx.2.le

lemma strict (h : RealInverse f A R) :
    StrictMonoOn (fun x : ℝ => (A x).re) (Set.Icc (0:ℝ) R) := by
  have hd (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) R) :=
    (h.analytic _ ⟨x,hx,rfl⟩).differentiableAt.hasDerivAt.real_of_complex
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  intro x hx
  rw [(hd x (interior_subset hx)).deriv]
  exact h.slope x (interior_subset hx)

lemma germ (h : RealInverse f A R) (x : ℝ) (hx : x ∈ Set.Ioo 0 R) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H x ∧ ∀ᶠ y : ℝ in 𝓝 x, H y = (pressure f y : ℂ) := by
  obtain ⟨hp,he⟩ := h.physical x hx
  have hp' := Set.Ioo_subset_Icc_self hp
  have hn : deriv A ↑(pressure f x) ≠ 0 := by
    intro he'
    have h₁ := h.slope _ hp'
    simp [he'] at h₁
  have ha := h.analytic _ ⟨_,hp',rfl⟩
  have hc : Continuous (physicalPressure f) := continuousOn_univ.mp
    ((thermodynamic (by decide) h.law.toRepulsive).2.2.continuousOn isOpen_univ)
  have ht : ContinuousAt (fun y : ℝ => (pressure f y : ℂ)) x :=
    Complex.continuous_ofReal.continuousAt.comp (hc.continuousAt.comp (Real.continuousAt_log hx.1.ne'))
  have hl := ha.hasStrictDerivAt.eventually_left_inverse hn
  refine ⟨_,he ▸ ha.analyticAt_localInverse hn,?_⟩
  filter_upwards [ht.tendsto.eventually hl,Ioo_mem_nhds hx.1 hx.2] with y hy hy'
  rwa [(h.physical _ hy').2] at hy

lemma anchor (h : RealInverse f A R) {F : ℂ → ℂ}
    (hF : ∀ x ∈ Set.Ioo (0:ℝ) R, F x = (pressure f x:ℂ))
    (hx : x ∈ Set.Icc 0 R) (hz : A x ∈ strip R) : F (A x) = x := by
  let z := (A x).re
  have hi := h.real x hx
  have h₁ : z ∈ Set.Ioo 0 R := hz.resolve_left (by rw [hi]; exact lt_irrefl _)
  have he : A x = (z:ℂ) := Complex.ext rfl hi
  obtain ⟨hp,he'⟩ := h.physical z h₁
  have hu : pressure f z = x :=
    h.strict.injOn (Set.Ioo_subset_Icc_self hp) hx (congrArg Complex.re (he'.trans he.symm))
  rw [he,hF _ h₁,hu]

end RealInverse

end
end MayerRatios.Soft
