module

public import DimerLimit.Site

@[expose] public section

open Finset

namespace DimerLimit

section
open Real Filter Topology

variable {V W : Type*} [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W]
    {G : Edges V} {H : Edges W} {b : Finset V → ℝ} {c : Finset W → ℝ}
    {v : V} {w : W} {a r : ℕ} {B T μ δ ε : ℝ}

variable [Nonempty V] [Nonempty W]

theorem site_compare (g : Pairs G) (d : Degree G a) (h : Box G b B)
    (g' : Pairs H) (d' : Degree H a) (h' : Box H c B) (t : μ ≤ T)
    (p : Coupled G b H c r δ) (u : decay (loadMax a B T) r ≤ δ) :
    |perSite G b T - perSite H c T| ≤ δ * (T - μ) + loadMax a B μ := by
  have l := norm_image_sub_le_of_norm_deriv_le_segment' (a := μ) (b := T) (C := δ)
    (f := fun x => perSite G b x - perSite H c x)
    (f' := fun x => slopeAt G b x - slopeAt H c x)
    (fun x _ => ((site_deriv g b x).sub (site_deriv g' c x)).hasDerivWithinAt)
    (fun _ hx => slope_diff g d h g' d' h' hx.2.le p u) T ⟨t,le_rfl⟩
  rw [Real.norm_eq_abs,abs_le] at l
  have s := site_small g d h μ
  have s' := site_small g' d' h' μ
  rw [abs_le]
  constructor <;> linarith

theorem load_low (a : ℕ) (B : ℝ) :
    Tendsto (loadMax a B) atBot (𝓝 0) := by
  have h : Tendsto (fun μ : ℝ => B+μ) atBot atBot := tendsto_const_nhds.add_atBot tendsto_id
  unfold loadMax
  simpa only [Function.comp_def,mul_zero] using!
    (tendsto_exp_atBot.comp h).const_mul ((2:ℝ)^a)

end

open Filter Topology

variable {I : Type*} [Fintype I] {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nonempty (V n)]
    {G : ∀ n, Edges (V n)} {c : ∀ n, Finset (V n) → I}
    {b : ∀ n, Finset (V n) → ℝ} {a : ℕ} {j : ℕ → ℕ} {B : ℝ}
    {P : ℝ → ℝ}

/-- Convergence of local weighted walk trees implies pressure convergence. -/
theorem local_pressure (g : ∀ n, Pairs (G n)) (d : ∀ n, Degree (G n) a)
    (h : ∀ n, Box (G n) (b n) B) (lc : LocalCauchy G b) :
    ∃ P : ℝ → ℝ, ∀ μ, Tendsto (fun n => perSite (G n) (b n) μ) atTop (𝓝 (P μ)) := by
  refine Classical.axiomOfChoice (β := fun _ : ℝ => ℝ)
    (r := fun μ p => Tendsto (fun n => perSite (G n) (b n) μ) atTop (𝓝 p)) ?_
  intro T
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hp
  obtain ⟨z,lo⟩ := eventually_atBot.mp ((load_low a B).eventually
    (gt_mem_nhds (show 0 < ε/2 by linarith)))
  let μ := min z (T-1)
  have gap : 0 < T - μ := by linarith [show μ ≤ T-1 from min_le_right _ _]
  let δ := ε / 2 / (T - μ)
  have pos : 0 < δ := by unfold δ; positivity
  obtain ⟨r,hr⟩ := ((decay_limit (load_pos a B T)).eventually (gt_mem_nhds pos)).exists
  obtain ⟨N,u⟩ := lc r δ pos
  refine ⟨N,?_⟩
  intro m hm n hn
  rw [Real.dist_eq]
  have k := site_compare (g m) (d m) (h m) (g n) (d n) (h n) (sub_nonneg.mp gap.le)
    (u m hm n hn) hr.le
  apply k.trans_lt
  have e : δ * (T - μ) = ε / 2 := div_mul_cancel₀ _ gap.ne'
  linarith [lo μ (min_le_left _ _)]

theorem local_limit (g : ∀ n, Pairs (G n)) (d : ∀ n, Degree (G n) a)
    (o : ∀ n, OrbitClasses (G n) (c n)) (f : ∀ n, ConstantOn (G n) (c n) (b n))
    (h : ∀ n, Box (G n) (b n) B) (pb : 0 ≤ B) (t : ∀ n, Saturated (G n) (j n))
    (lc : LocalCauchy G b) :
    ∃ (P : ℝ → ℝ) (r : ℝ),
      (∀ μ, Tendsto (fun n => perSite (G n) (b n) μ) atTop (𝓝 (P μ))) ∧
      Tendsto (fun n => j n / sizeOfGraph (V n)) atTop (𝓝 r) ∧
      BddBelow (Set.range (fun μ => P μ - r*μ)) ∧
      Tendsto (fun n => entropy (G n) (b n) (j n)) atTop (𝓝 (endpoint P r)) ∧
      Tendsto (fun μ => P μ - r*μ) atTop (𝓝 (endpoint P r)) := by
  obtain ⟨P,conv⟩ := local_pressure g d h lc
  obtain ⟨r,v⟩ := thermodynamic_limit g d o f h pb t conv
  exact ⟨P,r,conv,v⟩

end DimerLimit
