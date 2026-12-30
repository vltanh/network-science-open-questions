module

public import MayerRatios.Rods
public import MayerRatios.Boundary
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace MayerRatios.Tonks

open Filter Topology Finset
open scoped Classical
noncomputable section

private def pressureTerms (u : ℕ → ℝ) (n : ℕ) := u n / (n+1:ℝ)

private lemma pressure_eq (u : ℕ → ℝ) (x : ℝ) :
    edgePressure u x = x * stepSeries (pressureTerms u) x := by
  rw [edgePressure,stepSeries,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [pressureTerms,pow_succ]
  ring

private lemma closed_series {u : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hu : ∀ n, 0 ≤ u n) (hs : Summable (fun n => u n * r^(n+1) / (n+1:ℝ))) :
    let q := pressureTerms u
    ContinuousOn (stepSeries q) (Set.Icc 0 r) ∧
      ∀ x ∈ Set.Icc 0 r, Summable (fun n => q n * x^n) := by
  intro q
  have hd : Summable (fun n => q n * r^n) := by
    refine (hs.div_const r).congr fun n => ?_
    unfold q pressureTerms
    rw [pow_succ]
    field_simp
  have hb (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc 0 r) : ‖q n*x^n‖ ≤ q n*r^n := by
    have hq : 0 ≤ q n := div_nonneg (hu n) (by positivity)
    rw [Real.norm_of_nonneg (mul_nonneg hq (pow_nonneg hx.1 _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 _) hq
  exact ⟨continuousOn_tsum (f := fun n x => q n * x^n) (fun _ => by fun_prop) hd hb,
    fun x hx => hd.of_norm_bounded fun n => hb n x hx⟩

/-- Summing the coefficient recurrence gives the density identity by the Cauchy product. -/
private lemma product_identity {u : ℕ → ℝ} {x : ℝ}
    (hu : Summable (fun n => u n * x^n))
    (hq : Summable (fun n => pressureTerms u n * x^n))
    (hrec : ∀ n, u n = pressureTerms u n + forward (convolution (pressureTerms u) u) n/2) :
    x * stepSeries u x * (1-edgePressure u x/2) = edgePressure u x := by
  let q := pressureTerms u
  let A := stepSeries q x
  let U := stepSeries u x
  have hp : HasSum (fun n => convolution q u n * x^n) (A*U) := by
    refine (hasSum_sum_range_mul_of_summable_norm hq.norm hu.norm).congr_fun fun n => ?_
    rw [convolution,sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have h := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [mul_mul_mul_comm (pressureTerms u i),← pow_add,Nat.add_sub_of_le h]
  have hshift : HasSum (fun n => forward (convolution q u) n * x^n) (x*(A*U)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [forward,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,sum_range_one,
      ite_true,zero_mul,sub_zero]
    refine (hp.mul_left x).congr_fun fun n => ?_
    rw [pow_succ]
    ring
  have h : U = A + x*(A*U)/2 := by
    refine hu.hasSum.unique ((hq.hasSum.add (hshift.div_const 2)).congr_fun fun n => ?_)
    rw [hrec n]
    unfold q
    ring
  rw [pressure_eq]
  change x * U * (1-x*A/2) = x*A
  linarith only [congrArg (x * ·) h]

private lemma pressure_derivative {r x : ℝ} {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n)
    (hs : ∀ t ∈ Set.Ico 0 r, Summable (fun n => u n * t^n)) (hx : x ∈ Set.Ico 0 r) :
    HasDerivAt (edgePressure u) (stepSeries u x) x := by
  obtain ⟨b,hxb,hb⟩ := exists_between hx.2
  have hb₀ := hx.1.trans_lt hxb
  let p := fun (n : ℕ) (y : ℝ) => u n * y^(n+1) / (n+1:ℝ)
  let v := fun (n : ℕ) (y : ℝ) => u n * y^n
  refine hasDerivAt_tsum_of_isPreconnected (g := p) (g' := v)
    (hs b ⟨hb₀.le,hb⟩) (isOpen_Ioo (a := -b) (b := b)) isPreconnected_Ioo ?_ ?_
    (show (0:ℝ) ∈ Set.Ioo (-b) b from ⟨neg_lt_zero.mpr hb₀,hb₀⟩) ?_
    (show x ∈ Set.Ioo (-b) b from ⟨(neg_lt_zero.mpr hb₀).trans_le hx.1,hxb⟩)
  · intro n y _
    have h := ((hasDerivAt_pow (n+1) y).const_mul (u n)).div_const (n+1:ℝ)
    rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at h
    unfold v
    convert h using 1
    field_simp
  · intro n y hy
    have hby : ‖y‖ ≤ b := by rw [Real.norm_eq_abs]; exact (abs_lt.mpr hy).le
    unfold v
    rw [norm_mul,Real.norm_of_nonneg (hu n),norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hby n) (hu n)
  · simp [p]

private lemma constant_slope {u : ℕ → ℝ} {x : ℝ} (hx : 0 < x)
    (hd : HasDerivAt (edgePressure u) (stepSeries u x) x)
    (h : x * stepSeries u x * (1-edgePressure u x/2) = edgePressure u x) :
    HasDerivAt (fun y => stepSeries (pressureTerms u) y * Real.exp (-(edgePressure u y/2)))
      0 x := by
  have h₁ := ((hd.mul (hd.div_const 2).neg.exp).div (hasDerivAt_id' x) hx.ne')
  have h₂ : (fun y => stepSeries (pressureTerms u) y * Real.exp (-(edgePressure u y/2))) =ᶠ[𝓝 x]
      (fun y => edgePressure u y * Real.exp (-(edgePressure u y/2)) / y) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    rw [pressure_eq]
    field_simp
  have h₃ := h₁.congr_of_eventuallyEq h₂
  convert h₃ using 1
  simp only [Pi.mul_apply, Pi.neg_apply]
  field_simp
  linarith only [congrArg (Real.exp (-(edgePressure u x/2)) * ·) h]

/-- The quotient Q(x) exp(−Q(x)/2)/x extends continuously to both endpoints.
Its derivative vanishes in the open interval. -/
private lemma implicit_formula {u : ℕ → ℝ} {r : ℝ}
    (h0 : u 0 = 1) (hu : ∀ n, 0 ≤ u n)
    (hs : ∀ t ∈ Set.Ico 0 r, Summable (fun n => u n * t^n))
    (hc : ContinuousOn (stepSeries (pressureTerms u)) (Set.Icc 0 r))
    (he : ∀ t ∈ Set.Ico 0 r, t*stepSeries u t*(1-edgePressure u t/2) = edgePressure u t)
    (x : ℝ) (hx : x ∈ Set.Icc 0 r) :
    edgePressure u x = x * Real.exp (edgePressure u x/2) := by
  let A := stepSeries (pressureTerms u)
  let D := fun y => A y * Real.exp (-(edgePressure u y / 2))
  have hQ : ContinuousOn (edgePressure u) (Set.Icc 0 r) := by
    rw [show edgePressure u = (fun y => y * A y) from funext (pressure_eq u)]
    exact continuousOn_id.mul hc
  have hD : ContinuousOn D (Set.Icc 0 r) :=
    hc.mul (((hQ.div_const 2).neg).rexp)
  have hder (y : ℝ) (hy : y ∈ Set.Ioo 0 x) : HasDerivAt D 0 y := by
    have hy' : y ∈ Set.Ico 0 r := ⟨hy.1.le,hy.2.trans_le hx.2⟩
    exact constant_slope hy.1 (pressure_derivative hu hs hy') (he y hy')
  have hA : A 0 = 1 := by
    unfold A stepSeries
    rw [tsum_eq_single 0]
    · simp [pressureTerms,h0]
    · intro n hn
      simp [zero_pow hn]
  have hz : D 0 = 1 := by simp [D,hA,edgePressure]
  have h : D x = 1 := by
    rcases hx.1.eq_or_lt with e|e
    · exact e ▸ hz
    obtain ⟨_,_,ha⟩ := exists_hasDerivAt_eq_slope D (fun _ => 0) e
      (hD.mono (Set.Icc_subset_Icc le_rfl hx.2)) hder
    rw [eq_div_iff (sub_pos.mpr e).ne',hz] at ha
    linarith
  unfold D at h
  rw [Real.exp_neg,← div_eq_mul_inv,div_eq_iff (Real.exp_pos _).ne',one_mul] at h
  exact (pressure_eq u x).trans (congrArg (x * ·) h)

private lemma critical_value {Q : ℝ} (h : Q = 2 / Real.exp 1 * Real.exp (Q/2)) :
    Q = 2 := by
  by_contra e
  have hs := Real.add_one_lt_exp (show Q/2-1 ≠ 0 by intro ha; apply e; linarith)
  rw [Real.exp_sub] at hs
  rw [lt_div_iff₀ (Real.exp_pos _)] at hs
  rw [div_mul_eq_mul_div,eq_div_iff (Real.exp_pos _).ne'] at h
  linarith

/-- The equation of state for rods at negative activity, including its endpoint. -/
theorem rodPressure
    (hrec : ∀ {a : ℝ}, 0 < a → ∀ n : ℕ,
      let u := rooted (fun x : Space 1 => if |x 0| < a then (1:ℝ) else 0)
      let q := fun j : ℕ => u j / (j+1:ℝ)
      u n = q n + forward (convolution q u) n / 2)
    {a : ℝ} (ha : 0 < a) :
    let u := rooted (fun x : Space 1 => if |x 0| < a then (1:ℝ) else 0)
    let q := edgePressure u
    (∀ x : ℝ, 0 ≤ x → x < 2 / Real.exp 1 →
      q x = x * Real.exp (q x / 2) ∧ x * stepSeries u x * (1-q x/2) = q x) ∧
    q (2 / Real.exp 1) = 2 := by
  intro u q
  let f := fun x : Space 1 => if |x 0| < a then (1:ℝ) else 0
  let r : ℝ := 2 / Real.exp 1
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨hf,_,_,hg⟩ := hardRods ha
  have hR : (growth f)⁻¹ = r := by rw [hg,inv_div]
  have h0 : u 0 = 1 := (initialGrowth (by decide) hf).1
  have hu (n : ℕ) : 0 ≤ u n :=
    zero_le_one.trans ((growthBounds (by decide) hf).2.2.1 n).1
  have hs (t : ℝ) (ht : t ∈ Set.Ico 0 r) : Summable (fun n => u n*t^n) :=
    (uniformEdge (by decide) hf t ht.1 (ht.2.trans_eq hR.symm)).1
  have he : Summable (fun n => u n * r^(n+1) / (n+1:ℝ)) := by
    rw [← hR]
    exact (edgeSum (by decide) hf).1
  obtain ⟨hc,haq⟩ := closed_series hr hu he
  have hp (t : ℝ) (ht : t ∈ Set.Ico 0 r) :
      t * stepSeries u t * (1-q t/2) = q t :=
    product_identity (hs t ht) (haq t ⟨ht.1,ht.2.le⟩) (hrec ha)
  have h := implicit_formula h0 hu hs hc hp
  exact ⟨fun x hx hxr => ⟨h x ⟨hx,hxr.le⟩,hp x ⟨hx,hxr⟩⟩,
    critical_value (h r ⟨hr.le,le_rfl⟩)⟩

end
end MayerRatios.Tonks
