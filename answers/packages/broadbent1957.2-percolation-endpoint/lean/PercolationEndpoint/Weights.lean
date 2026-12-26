module

public import PercolationEndpoint.Exits
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Sequences

@[expose] public section

open Finset Filter Topology

namespace PercolationEndpoint

variable {C V I : Type*} [Fintype C] [Nonempty C]
    {color : V → C} {w : V → I → ℝ} {dest : V → I → V}
    {a : ℕ → V → I → ℝ} {f : ℕ → C → ℝ}

lemma normalized_weights (hf : ∀ n c, 0 < f n c)
    (ha : ∀ n, Majorizes color (a n) dest (f n))
    (hw : ∀ x i, Tendsto (fun n ↦ a n x i) atTop (𝓝 (w x i))) :
    ∃ h : C → ℝ, (∀ c, h c ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ c, h c = 1 ∧ Majorizes color w dest h := by
  classical
  let d := fun n ↦ ∑ c, f n c
  have hd : ∀ n, 0 < d n :=
    fun n ↦ sum_pos (fun c _ ↦ hf n c) univ_nonempty
  let g := fun n c ↦ f n c / d n
  have hg : ∀ n c, g n c ∈ Set.Icc (0 : ℝ) 1 := by
    intro n c
    have hle : f n c ≤ d n :=
      single_le_sum (f := f n) (fun i _ ↦ (hf n i).le) (mem_univ c)
    exact ⟨div_nonneg (hf n c).le (hd n).le, (div_le_one (hd n)).mpr hle⟩
  have hs : ∀ n, ∑ c, g n c = 1 := by
    intro n
    simp only [g, div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ (hd n).ne'
  have hm : ∀ n, Majorizes color (a n) dest (g n) := by
    intro n x s
    simp only [g, div_eq_mul_inv, ← mul_assoc, ← sum_mul]
    exact mul_le_mul_of_nonneg_right (ha n x s) (inv_nonneg.mpr (hd n).le)
  have compact : IsCompact {h : C → ℝ | ∀ c, h c ∈ Set.Icc (0 : ℝ) 1} :=
    isCompact_pi_infinite fun _ ↦ isCompact_Icc
  obtain ⟨h, hh, φ, mono, lim⟩ := compact.tendsto_subseq (x := g) hg
  have pointwise : ∀ c, Tendsto (fun n ↦ g (φ n) c) atTop (𝓝 (h c)) :=
    tendsto_pi_nhds.mp lim
  refine ⟨h, hh, ?_, ?_⟩
  · have limsum := tendsto_finsetSum univ fun c _ ↦ pointwise c
    simp only [hs] at limsum
    exact tendsto_nhds_unique limsum tendsto_const_nhds
  · intro x s
    have limsum := tendsto_finsetSum s fun i _ ↦
      ((hw x i).comp mono.tendsto_atTop).mul (pointwise (color (dest x i)))
    exact le_of_tendsto_of_tendsto limsum (pointwise (color x))
      (Eventually.of_forall fun n ↦ hm (φ n) x s)

/-- On recurrent types a positive subcritical majorant yields one at the endpoint. -/
theorem endpoint_weights (hc : Communicates color w dest)
    (hf : ∀ n c, 0 < f n c)
    (ha : ∀ n, Majorizes color (a n) dest (f n))
    (hw : ∀ x i, Tendsto (fun n ↦ a n x i) atTop (𝓝 (w x i))) :
    ∃ h : C → ℝ, ∃ b : ℝ, 0 < b ∧ (∀ c, b ≤ h c ∧ h c ≤ 1) ∧
       Majorizes color w dest h := by
  classical
  obtain ⟨h, hh, hone, hm⟩ := normalized_weights hf ha hw
  have hs : ∃ c, 0 < h c := by
    by_contra! hl
    have := sum_nonpos (s := univ) (f := h) fun c _ ↦ hl c
    linarith
  have hp : ∀ c, 0 < h c := by
    apply hc (fun c ↦ 0 < h c) hs
    intro x i hi hdest
    have hxi := hm x {i}
    rw [sum_singleton] at hxi
    exact lt_of_lt_of_le (mul_pos hi hdest) hxi
  obtain ⟨i, _, hmin⟩ := exists_min_image univ h univ_nonempty
  exact ⟨h, h i, hp i, fun c ↦ ⟨hmin c (mem_univ c), (hh c).2⟩, hm⟩

/-- The finite-type extinction principle with only subcritical estimates as input. -/
theorem recurrent_extinction (hc : Communicates color w dest)
    (hf : ∀ n c, 0 < f n c) (ha : ∀ n, Majorizes color (a n) dest (f n))
    (hw : ∀ x i, Tendsto (fun n ↦ a n x i) atTop (𝓝 (w x i)))
    {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (hw' : ∀ x i, w x i ∈ Set.Icc (0 : ℝ) p)
    {u : V → ℕ → ℝ} (hu : ∀ x k, u x k ∈ Set.Icc (0 : ℝ) 1)
    (hun : ∀ x k (z : ℝ),
      (∀ s : Finset I, 1 - miss s (fun i ↦ w x i * u (dest x i) k) ≤ z) →
        u x (k+1) ≤ z)
    (x : V) (v : ℝ) (hv : 0 ≤ v) (bound : ∀ k, v ≤ u x k) :
    v = 0 := by
  obtain ⟨h, b, hb, hh, hm⟩ := endpoint_weights hc hf ha hw
  have H : ExitBound p b (h ∘ color) w dest u :=
    ⟨hb, hp, fun y ↦ (hh (color y)).1, hw', hm, hu, hun⟩
  exact no_infinite_exits H x v hv bound

end PercolationEndpoint
