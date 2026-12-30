module

public import MayerRatios.SwitchDirection
public import MayerRatios.SwitchBranch
public import MayerRatios.SwitchPersistent

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier

variable {y b : ℝ} {w : ℂ}

lemma contW (y : ℝ) : Continuous (fun p : ℝ × ℂ => W y p.1 p.2) := by
  unfold W
  fun_prop

lemma holW (y b : ℝ) : Differentiable ℂ (W y b) := by
  unfold W
  fun_prop

lemma atZero (hy : 0 < y) (hp : y < Real.pi) (hb : admissible y b) :
    W y b 0 ≠ 0 := by
  have hc : 0 < 1+c y := by
    have h := Real.sin_pos_of_pos_of_lt_pi hy hp
    unfold c
    nlinarith [Real.sin_sq_add_cos_sq y]
  have h : W y b 0 = (((1+c y)*(1+2*b) : ℝ) : ℂ) := by
    simp [W]
    ring
  rw [h]
  have := hb.1
  exact Complex.ofReal_ne_zero.mpr (by positivity)

/-- A root in the right half-plane persists for nearby parameters. -/
theorem forwardOpen (hy : 0 < y) (hp : y < Real.pi) (hb : admissible y b)
    (he : ahead y b) : ∀ᶠ r in 𝓝 b, ahead y r := by
  obtain ⟨w,hw,hv⟩ := he
  have h := persistent (contW y) (holW y) (atZero hy hp hb) hw
    (isOpen_lt continuous_const Complex.continuous_re) hv
  filter_upwards [h] with r hr
  obtain ⟨t,ht,he⟩ := hr
  exact ⟨t,he,ht⟩

lemma prograde (hy : 0 < y) (hp : y < Real.pi) (hb : admissible y b)
    (hw : w.re = 0) (hv : |w.im| ≠ y) (he : W y b w = 0) :
    (∀ᶠ r in 𝓝[>] b, ahead y r) ∧
    ∀ᶠ u : ℝ × ℂ in 𝓝 (b,w), W y u.1 u.2 = 0 → 0 < u.2.re → enters y b ∧ b < u.1 := by
  obtain ⟨hc,hd,hs⟩ := moving hy hp hb hw hv he
  obtain ⟨f,hf,hf',hf₁,hf₂⟩ := localBranch he hd
  have hr := right_sign hf' (by rw [hf,hw]) hs
  constructor
  · filter_upwards [self_mem_nhdsWithin,hr.filter_mono nhdsWithin_le_nhds,
      hf₁.filter_mono nhdsWithin_le_nhds] with r h h' h''
    exact ⟨f r,h'',h'.mpr h⟩
  filter_upwards [hf₂,continuous_fst.continuousAt.tendsto.eventually hr] with u hu hu'
  intro h h'
  exact ⟨hc,hu'.mp (by rwa [hu h])⟩

/-- A crossing creates a root in the open right half-plane immediately to its right. -/
theorem atCrossing (hy : 0 < y) (hp : y < Real.pi) (he : enters y b) :
    ∀ᶠ r in 𝓝[>] b, ahead y r := by
  obtain ⟨w,hw,hv,he'⟩ := arrival hy hp he
  exact (prograde hy hp ⟨he.2.1.le,add_pos one_pos
    (mul_pos (mul_pos zero_lt_two he.2.1) he.1)⟩ hw hv he').1

lemma local_right (hy : 0 < y) (hp : y < Real.pi) (hb : admissible y b)
    (he : ¬ ahead y b) (w : ℂ) :
    ∀ᶠ u : ℝ × ℂ in 𝓝 (b,w), W y u.1 u.2 = 0 → 0 < u.2.re → enters y b ∧ b < u.1 := by
  by_cases hw : W y b w = 0
  · have h := le_of_not_gt (show ¬ 0 < w.re from fun h => he ⟨w,hw,h⟩)
    rcases h.eq_or_lt with h|h
    · by_cases hv : |w.im| = y
      · obtain ⟨hs,hd⟩ := stationary hy hp hb h hv
        obtain ⟨f,_,_,_,hu⟩ := localBranch hw hd
        have hm : Tendsto (fun p : ℝ × ℂ => (p.1,w)) (𝓝 (b,w)) (𝓝 (b,w)) :=
          continuous_fst.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds
        filter_upwards [hu,hm.eventually hu] with u ht h'
        intro h₁ h₂
        have hu' : u.2 = w := (ht h₁).symm.trans (h' (hs u.1))
        exact (h₂.ne' (hu'.symm ▸ h)).elim
      exact (prograde hy hp hb h hv hw).2
    filter_upwards [((Complex.continuous_re.comp continuous_snd).tendsto (b,w)).eventually
        (eventually_lt_nhds h)] with u hu
    exact fun _ hp => (hp.not_ge (le_of_lt hu)).elim
  filter_upwards [((contW y).tendsto (b,w)).eventually (eventually_ne_nhds hw)] with u hu
  exact fun h => (hu h).elim

def M (y b : ℝ) : ℝ := (|c y+b| + |1+2*b*c y| + |b|)/Real.sinc y

lemma radiusW (hy : 0 < y) (hp : y < Real.pi) (hw : W y b w = 0) (hs : 0 < w.re) :
    ‖w‖ ≤ M y b := by
  have ha : 0 < Real.sinc y := Real.sinc_pos (by rwa [abs_of_pos hy])
  have he : ‖Complex.exp (-w)‖ ≤ 1 := by simpa [Complex.norm_exp] using hs.le
  have he' : ‖Complex.exp (-2*w)‖ ≤ 1 := by
    rw [Complex.norm_exp,Real.exp_le_one_iff]
    simp
    linarith
  have hm : (Real.sinc y : ℂ) * w =
      - ((((c y+b):ℝ):ℂ) + (((1+2*b*c y):ℝ):ℂ)*Complex.exp (-w) +
        (b:ℂ)*Complex.exp (-2*w)) := by
    push_cast
    unfold W at hw
    linear_combination hw
  rw [M,le_div_iff₀ ha,mul_comm,← Real.norm_of_nonneg ha.le,← Complex.norm_real,
    ← norm_mul,hm,norm_neg]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [Complex.norm_real,Real.norm_eq_abs]
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) he
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) he'

/-- At a parameter without a root on the right, a local loss of this property is
possible only at a crossing and only for increasing parameters. -/
theorem backwardClosed (hy : 0 < y) (hp : y < Real.pi) (hb : admissible y b)
    (he : ¬ ahead y b) : ∀ᶠ r in 𝓝 b, ahead y r → enters y b ∧ b < r := by
  have hc : Continuous (M y) := by
    unfold M
    fun_prop
  let R := M y b + 1
  have hn : ∀ᶠ r in 𝓝 b, M y r < R := (hc.tendsto b).eventually_lt_const (lt_add_one _)
  have hx : ∀ᶠ r in 𝓝 b, ∀ t ∈ Metric.closedBall (0:ℂ) R,
      W y r t = 0 → 0 < t.re → enters y b ∧ b < r := by
    refine Dominance.compact_transfer (isCompact_closedBall _ _) fun t _ => ?_
    rw [← nhds_prod_eq]
    exact local_right hy hp hb he t
  filter_upwards [hn,hx] with r hr hu
  rintro ⟨t,ht,h⟩
  exact hu t (mem_closedBall_zero_iff.mpr ((radiusW hy hp ht h).trans hr.le)) ht h

end
end MayerRatios.Switch
