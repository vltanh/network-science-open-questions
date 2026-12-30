module

public import MayerRatios.FrontExteriorAnalytic

@[expose] public section

namespace MayerRatios.Front.Exterior

open Filter Topology Finset MeasureTheory Metric
open scoped Classical
noncomputable section

open Shore
variable {d : ℕ} {f a b : Space d → ℝ} {L : ℝ}

/-- Mark the exterior particles by their activity relative to the sampling intensity. -/
def marked (f a : Space d → ℝ) (L : ℝ) (Y : Scene d) (z : ℂ) :=
  (z / (L:ℂ))^Y.1 * grand f (damp f Y a) z

def average (f a b : Space d → ℝ) (L : ℝ) (z : ℂ) :=
  ∫ Y, marked f a L Y z ∂ensemble f b L

lemma size_meas : Measurable (fun Y : Scene d => Y.1) :=
  Process.measurable_sections fun _ => measurable_const

lemma marked_meas (hf : Repulsive f) (ha : Field a) (L : ℝ) (z : ℂ) :
    Measurable (fun Y => marked f a L Y z) := by
  refine (measurable_const.pow size_meas).mul ?_
  unfold grand
  apply Measurable.tsum
  intro n
  exact (Complex.continuous_ofReal.measurable.comp
    (Fields.coeff_meas hf (damp_meas hf ha.meas) n)).mul measurable_const

lemma marked_bound (hf : Repulsive f) (ha : Field a) (hL : 0 < L)
    (Y : Scene d) (z : ℂ) (hz : ‖z‖ ≤ L) :
    ‖marked f a L Y z‖ ≤ Real.exp ((∫ x, a x)*L) := by
  rw [marked,norm_mul,norm_pow,norm_div,Complex.norm_real,Real.norm_of_nonneg hL.le]
  have hp := pow_le_one₀ (n := Y.1) (div_nonneg (norm_nonneg z) hL.le)
    ((div_le_one hL).mpr hz)
  have hd := dampField hf ha Y
  exact (mul_le_of_le_one_left (norm_nonneg _) hp).trans
    (((grand_entire hf hd).2 z).trans (Real.exp_le_exp.mpr
      (mul_le_mul (integral_mono hd.int ha.int (damp_le hf ha Y)) hz
        (norm_nonneg _) (integral_nonneg ha.nonneg))))

lemma average_analytic (hf : Repulsive f) (ha : Field a) (hb : Field b) (hL : 0 < L) :
    AnalyticOnNhd ℂ (average f a b L) (ball 0 L) := by
  have := ensembleFinite hf hb hL.le
  refine analytic_average (ensemble f b L) (marked_meas hf ha L) ?_ (marked_bound hf ha hL)
  intro Y
  exact ((differentiable_id.div_const _).pow _).mul (grand_entire hf (dampField hf ha Y)).1

lemma marked_part (hf : Repulsive f) (ha : Field a) (hb : Field b)
    (hL : 0 < L) {x : ℝ} (hx : 0 ≤ x) (hxl : x ≤ L) :
    (∫ Y, (x/L)^Y.1 * part f (damp f Y a) ∂ensemble f b L) =
      part f (fun y => a y + x*b y) := by
  have hp := superpose hf ha hb (b := fun _ => x/L) measurable_const
    (fun _ => ⟨div_nonneg hx hL.le, (div_le_one hL).mpr hxl⟩) hL.le
  have he (y : Space d) : L * (b y * (x/L)) = x*b y := by field_simp
  have hfac (Y : Scene d) : factors (fun _ => x/L) Y = (x/L)^Y.1 := by
    simp only [factors,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  simpa only [hfac,he] using hp

lemma average_real (hf : Repulsive f) (ha : Field a) (hb : Field b)
    (hL : 0 < L) {x : ℝ} (hx : 0 ≤ x) (hxl : x ≤ L) :
    average f a b L x = grand f (a+b) x := by
  have he (Y : Scene d) : marked f a L Y x =
      ((x/L)^Y.1 * part f (damp f Y (fun y => x*a y)) : ℝ) := by
    have heq : damp f Y (fun y => x*a y) = fun y => x*damp f Y a y :=
      funext fun y => mul_assoc _ _ _
    rw [marked,heq,real_grand,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div]
  unfold average
  simp_rw [he]
  rw [integral_complex_ofReal,marked_part hf (ha.times hx) hb hL hx hxl,real_grand]
  simp only [Pi.add_apply,mul_add]

lemma average_eq (hf : Repulsive f) (ha : Field a) (hb : Field b) (hL : 0 < L) :
    Set.EqOn (average f a b L) (grand f (a+b)) (ball 0 L) := by
  have hg : AnalyticOnNhd ℂ (grand f (a+b)) (ball 0 L) :=
    (grand_entire hf (ha.plus hb)).1.differentiableOn.analyticOnNhd isOpen_ball
  have ht : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (Complex.continuous_ofReal.continuousWithinAt
        (x := 0) (s := Set.Ioi 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  have hr : ∀ᶠ x : ℝ in 𝓝[>] 0, average f a b L x = grand f (a+b) x := by
    filter_upwards [Ioo_mem_nhdsGT hL] with x hx
    exact average_real hf ha hb hL hx.1.le hx.2.le
  exact (average_analytic hf ha hb hL).eqOn_of_preconnected_of_frequently_eq
    hg (convex_ball _ _).isPreconnected (mem_ball_self hL) (ht.frequently hr.frequently)

end
end MayerRatios.Front.Exterior
