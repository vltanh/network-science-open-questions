module

public import Entrance.ClockFactor

@[expose] public section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance

namespace ProfileLaw

variable {n : ℕ} {h τ b : ℝ} {A : GraphArray} {ρ : ℕ → ℕ} {c : ℕ → ℝ}

def expression (a : Fin n → ℝ) (h τ κ : ℝ) (c : ℕ → ℝ) (m : ℕ) :=
  Complex.exp (gain a h * (-τ:ℝ)) *
    (Complex.exp (shape a h * κ) * ∏ i ∈ range m, factor a h (c i))

def approximation (a : Fin n → ℝ) (h τ b : ℝ) (c : ℕ → ℝ) (m : ℕ) :=
  expression a h τ (b - ∑ i ∈ range m, c i^3) c m

private theorem norm_contract {I : Finset ℕ} {f : ℕ → ℂ}
    (hf : ∀ i ∈ I, ‖f i‖ ≤ 1) : ‖∏ i ∈ I, f i‖ ≤ 1 := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [prod_insert hi, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf _ (mem_insert_self _ _))).trans
      (ih fun j hj => hf _ (mem_insert_of_mem hj))

private theorem norm_product_gap {I : Finset ℕ} {f g : ℕ → ℂ}
    (hf : ∀ i ∈ I, ‖f i‖ ≤ 1) (hg : ∀ i ∈ I, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ I, f i) - ∏ i ∈ I, g i‖ ≤ ∑ i ∈ I, ‖f i - g i‖ := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hf' (j) (hj : j ∈ I) := hf _ (mem_insert_of_mem hj)
    have hg' (j) (hj : j ∈ I) := hg _ (mem_insert_of_mem hj)
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    let F := ∏ j ∈ I, f j
    let G := ∏ j ∈ I, g j
    rw [show f i*F-g i*G=(f i-g i)*F+g i*(F-G) by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_contract hf')
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hg _ (mem_insert_self _ _))).trans
        (ih hf' hg')

theorem expression_gap (a : Fin n → ℝ) (hh : 0 ≤ h)
    {η δ : ℝ} (hη : 0 ≤ η)
    (he : ∀ y ∈ Set.Ico (0:ℝ) δ,
      ‖factor a h y - Complex.exp (shape a h * (↑(y^3):ℂ))‖ ≤ η*y^3)
    (A : GraphArray) (k m : ℕ) (hδ : weight A k m < δ) :
    ‖expression a h (linear A k) 0 (weight A k) (A.N k) -
      approximation a h (linear A k) (cubic A k) (weight A k) m‖ ≤ η * cubic A k := by
  let N := max (A.N k) m
  let I := range N \ range m
  let y := weight A k
  let f (i : ℕ) := factor a h (y i)
  let g (i : ℕ) := Complex.exp (shape a h * (↑(y i^3):ℂ))
  have hN : A.N k ≤ N := le_max_left _ _
  have hm : m ≤ N := le_max_right _ _
  have hp : ∏ i ∈ range (A.N k), f i = ∏ i ∈ range N, f i := by
    refine prod_subset (range_mono hN) fun i _ hi => ?_
    unfold f y
    rw [weight_finite A k i (le_of_not_gt (mt mem_range.mpr hi)), factor_zero]
  have hc : ∑ i ∈ range N, y i^3 = cubic A k := by
    change ∑ i ∈ range N, y i^3 = A.q k ^ 3 * moment 3 (A.x k)
    rw [← weight_moment A k 3]
    refine (sum_subset (range_mono hN) ?_).symm
    intro i _ hi
    simp [y, weight_finite A k i (le_of_not_gt (mt mem_range.mpr hi))]
  have hp' : ∏ i ∈ range (A.N k), f i = (∏ i ∈ I, f i) * ∏ i ∈ range m, f i :=
    hp.trans (prod_sdiff (range_mono hm)).symm
  have hg : Complex.exp (shape a h * (↑(cubic A k - ∑ i ∈ range m, y i^3):ℂ)) =
      ∏ i ∈ I, g i := by
    rw [← hc, ← sum_sdiff_eq_sub (range_mono hm), Complex.ofReal_sum, mul_sum, Complex.exp_sum]
  have hn (i) : 0 ≤ y i := weight_nonneg _ _ _
  have hgap := norm_product_gap (I := I) (f := f) (g := g)
    (fun i _ => factor_norm a hh (hn i))
    (fun i _ => gaussian_norm a hh (pow_nonneg (hn i) 3))
  have hgap' : ‖(∏ i ∈ I, f i) - ∏ i ∈ I, g i‖ ≤ η * cubic A k := by
    refine hgap.trans ?_
    rw [← hc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (s := I) (t := range N) sdiff_subset
        (fun i _ _ => pow_nonneg (hn i) 3)) hη)
    rw [mul_sum]
    refine sum_le_sum fun i hi => he _ ⟨hn i, ?_⟩
    exact (weight_sorted A k (le_of_not_gt (mt mem_range.mpr (mem_sdiff.mp hi).2))).trans_lt hδ
  unfold approximation expression
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hp', hg, ← mul_sub, ← sub_mul,
    norm_mul, gain_norm, one_mul, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (norm_contract fun i _ => factor_norm a hh (hn i))).trans hgap'

theorem approximation_limit (hp : Profile A.N A.x A.q ρ τ b c) (a : Fin n → ℝ) (h : ℝ)
    {z : ℂ} (ht : Tendsto (fun m => expression a h τ (b-jumpCubic c) c m) atTop (𝓝 z)) :
    Tendsto (approximation a h τ b c) atTop (𝓝 z) := by
  have hm := hp.summable.hasSum.tendsto_sum_nat
  have he : Tendsto (fun m => Complex.exp
      (shape a h * (↑(jumpCubic c - ∑ i ∈ range m, c i^3):ℂ))) atTop (𝓝 1) := by
    have hx := ((hm.const_sub (jumpCubic c)).ofReal.const_mul (shape a h)).cexp
    simpa only [jumpCubic, sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero] using hx
  have hz := ht.mul he
  rw [mul_one] at hz
  refine hz.congr fun m => ?_
  unfold approximation expression
  rw [show (↑(b - ∑ i ∈ range m, c i^3):ℂ) =
      (↑(b-jumpCubic c):ℂ) + (↑(jumpCubic c - ∑ i ∈ range m, c i^3):ℂ) by push_cast; ring,
    mul_add, Complex.exp_add]
  ring

theorem approximation_rows (hp : Profile A.N A.x A.q ρ τ b c)
    (a : Fin n → ℝ) (h : ℝ) (m : ℕ) :
    Tendsto (fun k => approximation a h (linear A (ρ k)) (cubic A (ρ k)) (weight A (ρ k)) m)
      atTop (𝓝 (approximation a h τ b c m)) := by
  have hsum : Tendsto (fun k => ∑ i ∈ range m, weight A (ρ k) i ^ 3)
      atTop (𝓝 (∑ i ∈ range m, c i ^ 3)) :=
    tendsto_finsetSum _ fun i _ => (hp.weights i).pow 3
  have hprod : Tendsto (fun k => ∏ i ∈ range m, factor a h (weight A (ρ k) i)) atTop
      (𝓝 (∏ i ∈ range m, factor a h (c i))) :=
    tendsto_finsetProd _ fun i _ => ((factor_continuous a h).tendsto _).comp (hp.weights i)
  exact (hp.drift.neg.ofReal.const_mul (gain a h)).cexp.mul
    (((hp.cubic.sub hsum).ofReal.const_mul (shape a h)).cexp.mul hprod)

/-- The sorted tail has small individual rates and bounded total cubic mass.
Its product of clock factors may therefore be replaced by a Gaussian exponential. -/
theorem factor_limit (hp : Profile A.N A.x A.q ρ τ b c) (a : Fin n → ℝ)
    (hh : 0 ≤ h) {z : ℂ}
    (ht : Tendsto (fun m => expression a h τ (b-jumpCubic c) c m) atTop (𝓝 z)) :
    Tendsto (fun k => expression a h (linear A (ρ k)) 0 (weight A (ρ k)) (A.N (ρ k)))
      atTop (𝓝 z) := by
  have hb : 0 ≤ b := (show 0 ≤ jumpCubic c from
    tsum_nonneg fun i => pow_nonneg (hp.nonneg i) _).trans hp.bound
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := (ε/3)/(b+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ, hδ, hd⟩ := factor_error a h hη
  have hsmall : ∀ᶠ m in atTop, c m < δ := by
    filter_upwards [hp.summable.tendsto_atTop_zero.eventually
      (gt_mem_nhds (show 0 < δ^3 by positivity))] with m hm
    exact (pow_lt_pow_iff_left₀ (hp.nonneg m) hδ.le (by decide : 3 ≠ 0)).mp hm
  have hh₃ : 0 < ε/3 := by positivity
  obtain ⟨m, hm, hm'⟩ := (hsmall.and
    (Metric.tendsto_nhds.mp (approximation_limit hp a h ht) _ hh₃)).exists
  filter_upwards [(hp.weights m).eventually (gt_mem_nhds hm),
    hp.cubic.eventually (gt_mem_nhds (lt_add_one b)),
    Metric.tendsto_nhds.mp (approximation_rows hp a h m) _ hh₃] with k hk hkb hkm
  have he : η * cubic A (ρ k) ≤ ε/3 := by
    exact (mul_le_mul_of_nonneg_left (show cubic A (ρ k) ≤ b+1 from hkb.le) hη.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  have h₁ := (expression_gap a hh hη.le hd A (ρ k) m hk).trans he
  rw [← dist_eq_norm] at h₁
  exact (dist_triangle _ _ _).trans_lt (add_lt_add_of_le_of_lt h₁
    ((dist_triangle _ _ _).trans_lt (add_lt_add hkm hm'))) |>.trans_le (by linarith)

end ProfileLaw

end Entrance
