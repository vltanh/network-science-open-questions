module

public import SparseColours.ProfileDefs
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Passing from mesh estimates to derivatives of a pointwise limit. -/

@[expose] public section
open Filter Topology Set
noncomputable section

namespace SparseColours.Profiles

/-- The location of a grid point is recorded by z. The increment estimate
applies as the second argument approaches the first at an arbitrary rate. -/
structure Estimates (f : ℕ → ℕ → ℝ → ℝ) (z : ℕ → ℝ → ℝ) (M : ℕ → ℝ) : Prop where
  location (x : ℝ) :
    Tendsto (fun p : ℕ × ℝ => z p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 x)
  bounded (k : ℕ) (x : ℝ) :
    ∀ᶠ j in atTop, |f j k x| ≤ M k
  increment (k : ℕ) (x : ℝ) :
    ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 x,
      |f p.1 k p.2 - f p.1 k x| ≤ M (k+1) * |z p.1 p.2 - z p.1 x|
  remainder (k : ℕ) (x y : ℝ) :
    ∀ᶠ j in atTop,
      |f j k y - f j k x - (z j y - z j x) * f j (k+1) x| ≤
        M (k+2) * (z j y - z j x)^2

private lemma derivative_of_remainder {g : ℝ → ℝ} {x d B : ℝ}
    (h : ∀ y : ℝ, |g y - g x - (y-x) * d| ≤ B * (y-x)^2) :
    HasDerivAt g d x := by
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_dist_tendsto_zero]
  have hy : Tendsto id (𝓝[≠] x) (𝓝 x) := tendsto_id'.mpr nhdsWithin_le_nhds
  have hz : Tendsto (fun y => B * |y-x|) (𝓝[≠] x) (𝓝 0) := by
    simpa using (hy.sub_const x).abs.const_mul B
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hz
  filter_upwards [self_mem_nhdsWithin] with y hyx
  have hne := sub_ne_zero.mpr (show y ≠ x from hyx)
  rw [Real.dist_eq, slope_def_field, div_sub' hne, abs_div,
    div_le_iff₀ (abs_pos.mpr hne), mul_assoc, ← sq, sq_abs]
  exact h y

namespace Estimates

variable {f : ℕ → ℕ → ℝ → ℝ} {z : ℕ → ℝ → ℝ} {M : ℕ → ℝ} {k : ℕ} {g : ℝ → ℝ}
    (h : Estimates f z M)

include h

lemma location_at (x : ℝ) : Tendsto (fun j => z j x) atTop (𝓝 x) :=
  (h.location x).comp (tendsto_id.prodMk tendsto_const_nhds)

lemma close (k : ℕ) (x : ℝ) :
    Tendsto (fun p : ℕ × ℝ => dist (f p.1 k x) (f p.1 k p.2))
      (atTop ×ˢ 𝓝 x) (𝓝 0) := by
  have hz := ((h.location x).sub ((h.location_at x).comp tendsto_fst)).abs.const_mul (M (k+1))
  rw [sub_self, abs_zero, mul_zero] at hz
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hz
  filter_upwards [h.increment k x] with p hp
  rw [dist_comm, Real.dist_eq]
  exact hp

lemma locally_uniform (hg : ∀ x : ℝ, Tendsto (fun j => f j k x) atTop (𝓝 (g x)))
    (hc : Continuous g) : TendstoLocallyUniformly (fun j => f j k) g atTop := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro x
  have hl := ((hg x).comp tendsto_fst).congr_dist (h.close k x)
  exact (((hc.tendsto x).comp tendsto_snd).prodMk_nhds hl).mono_right (nhds_le_uniformity _)

/-- Every subsequential limit of the next difference is a derivative. -/
private lemma identify (hg : ∀ x : ℝ, Tendsto (fun j => f j k x) atTop (𝓝 (g x)))
    {τ : ℕ → ℕ} {x d : ℝ} (hτ : Tendsto τ atTop atTop)
    (hd : Tendsto (fun j => f (τ j) (k+1) x) atTop (𝓝 d)) : HasDerivAt g d x := by
  refine derivative_of_remainder (B := M (k+2)) fun y => ?_
  have hz := ((h.location_at y).sub (h.location_at x)).comp hτ
  have hf := ((hg y).sub (hg x)).comp hτ
  exact le_of_tendsto_of_tendsto (hf.sub (hz.mul hd)).abs ((hz.pow 2).const_mul _)
    (hτ.eventually (h.remainder k x y))

private lemma cluster (hg : ∀ x : ℝ, Tendsto (fun j => f j k x) atTop (𝓝 (g x)))
    (x : ℝ) {τ : ℕ → ℕ} (hτ : Tendsto τ atTop atTop) :
    ∃ (d : ℝ) (σ : ℕ → ℕ), HasDerivAt g d x ∧
      Tendsto (fun j => f (τ (σ j)) (k+1) x) atTop (𝓝 d) := by
  have hb : ∀ᶠ j in atTop, f (τ j) (k+1) x ∈ Icc (-M (k+1)) (M (k+1)) :=
    (hτ.eventually (h.bounded (k+1) x)).mono fun _ h' => abs_le.mp h'
  obtain ⟨d,_,σ,hσ,hd⟩ := isCompact_Icc.tendsto_subseq' hb.frequently
  exact ⟨d, σ, h.identify hg (hτ.comp hσ.tendsto_atTop) hd, hd⟩

lemma next (hg : ∀ x : ℝ, Tendsto (fun j => f j k x) atTop (𝓝 (g x))) :
    Differentiable ℝ g ∧ ∀ x : ℝ, Tendsto (fun j => f j (k+1) x) atTop (𝓝 (deriv g x)) := by
  constructor
  · intro x
    obtain ⟨_,_,hd,_⟩ := h.cluster hg x tendsto_id
    exact hd.differentiableAt
  · intro x
    refine tendsto_of_subseq_tendsto fun τ hτ => ?_
    obtain ⟨_,σ,hd,hs⟩ := h.cluster hg x hτ
    exact ⟨σ, by rw [hd.deriv]; exact hs⟩

lemma pointwise (hg : ∀ x : ℝ, Tendsto (fun j => f j 0 x) atTop (𝓝 (g x)))
    (k : ℕ) (x : ℝ) : Tendsto (fun j => f j k x) atTop (𝓝 (iteratedDeriv k g x)) := by
  induction k generalizing x with
  | zero => simpa using hg x
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact (h.next ih).2 x

lemma differentiable (hg : ∀ x : ℝ, Tendsto (fun j => f j 0 x) atTop (𝓝 (g x)))
    (k : ℕ) : Differentiable ℝ (iteratedDeriv k g) :=
  (h.next (h.pointwise hg k)).1

lemma limit_bounds (hg : ∀ x : ℝ, Tendsto (fun j => f j 0 x) atTop (𝓝 (g x))) (k : ℕ) :
    TendstoLocallyUniformly (fun j => f j k) (iteratedDeriv k g) atTop ∧
      ∀ x : ℝ, |iteratedDeriv k g x| ≤ M k :=
  ⟨h.locally_uniform (h.pointwise hg k) (h.differentiable hg k).continuous,
    fun x => le_of_tendsto (h.pointwise hg k x).abs (h.bounded k x)⟩

end Estimates

end SparseColours.Profiles
