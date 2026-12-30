module

public import MayerRatios.Defs
public import MayerRatios.Activity
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace MayerRatios.Negative

open Finset Filter Topology
open scoped Classical
noncomputable section

lemma cauchy {u v : ℕ → ℝ} {x a b : ℝ}
    (hu : HasSum (fun n => u n * x^n) a) (hv : HasSum (fun n => v n * x^n) b) :
    HasSum (fun n => convolution u v n * x^n) (a*b) := by
  have h := hasSum_sum_range_mul_of_summable_norm hu.summable.norm hv.summable.norm
  rw [hu.tsum_eq,hv.tsum_eq] at h
  refine h.congr_fun fun n => ?_
  rw [convolution,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have k := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [mul_mul_mul_comm (u i), ← pow_add, Nat.add_sub_of_le k]

lemma shift {u : ℕ → ℝ} {x a : ℝ} (h : HasSum (fun n => u n * x^n) a) :
    HasSum (fun n => forward u n * x^n) (x*a) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [forward, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, sum_range_one,
    ite_true, zero_mul, sub_zero]
  refine (h.mul_left x).congr_fun fun n => ?_
  rw [pow_succ]
  ring

lemma series_sum {u : ℕ → ℝ} {g x : ℝ} (hg : 0 < g)
    (hu : ∀ n, 1 ≤ u n ∧ u n ≤ g^n) (hx : 0 ≤ x) (hr : x < g⁻¹) :
    Summable (fun n => u n * x^n) ∧ 0 < stepSeries u x := by
  have h : g*x < 1 := by
    rw [inv_eq_one_div,lt_div_iff₀ hg,mul_comm] at hr
    exact hr
  have hp (n : ℕ) := mul_nonneg (zero_le_one.trans (hu n).1) (pow_nonneg hx n)
  have hs : Summable (fun n => u n * x^n) := by
    refine Summable.of_nonneg_of_le hp ?_ (summable_geometric_of_lt_one (by positivity) h)
    intro n
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (hu n).2 (pow_nonneg hx _)
  exact ⟨hs,hs.tsum_pos hp 0 (by simpa using zero_lt_one.trans_le (hu 0).1)⟩

lemma bounded_series_derivative {u : ℕ → ℝ} {g x : ℝ} (hg : 0 < g)
    (hu : ∀ n, 0 ≤ u n ∧ u n ≤ g^n) (hx : 0 ≤ x) (hr : x < g⁻¹)
    (hsum : Summable fun n => u n * x^n) :
    ∃ a : ℝ, HasDerivAt (stepSeries u) a x ∧
      HasSum (fun n : ℕ => (n+1:ℝ)*u (n+1)*x^n) a := by
  obtain ⟨b,hxb,hb⟩ := exists_between hr
  have hb₀ := hx.trans_lt hxb
  have hb₁ : g*b < 1 := by
    rw [inv_eq_one_div,lt_div_iff₀ hg,mul_comm] at hb
    exact hb
  have z : ‖g*b‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)]; exact hb₁
  let d := fun (n : ℕ) (y : ℝ) => u n * ((n:ℝ)*y^(n-1))
  have maj : Summable (fun n : ℕ => (n:ℝ) * (g*b)^n / b) := by
    simpa using (summable_pow_mul_geometric_of_norm_lt_one 1 z).div_const b
  have bd (n : ℕ) (y : ℝ) (hy : y ∈ Set.Ioo (-b) b) :
      ‖d n y‖ ≤ (n:ℝ) * (g*b)^n / b := by
    cases n with
    | zero => simp [d]
    | succ n =>
      have hby : ‖y‖ ≤ b := by rw [Real.norm_eq_abs]; exact (abs_lt.mpr hy).le
      simp only [d,Nat.add_sub_cancel,norm_mul,norm_pow,
        Real.norm_of_nonneg ((hu _).1),Real.norm_natCast]
      calc
        _ ≤ g^(n+1) * ((n.succ:ℝ) * b^n) := by
          exact mul_le_mul (hu _).2 (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hby _) (by positivity)) (by positivity)
            (by positivity)
        _ = _ := by rw [mul_pow,pow_succ b]; field_simp
  have hx' : x ∈ Set.Ioo (-b) b := ⟨by linarith,hxb⟩
  have hd := hasDerivAt_tsum_of_isPreconnected (g := fun (n : ℕ) (y : ℝ) => u n * y^n)
    (g' := d) maj isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => (hasDerivAt_pow n y).const_mul (u n)) bd hx' hsum hx'
  have hs := Summable.of_norm_bounded (f := fun n => d n x) maj (fun n => bd n x hx')
  refine ⟨_,hd,?_⟩
  rw [hs.tsum_eq_zero_add]
  have hz : d 0 x = 0 := by simp [d]
  rw [hz,zero_add]
  refine ((summable_nat_add_iff 1).mpr hs).hasSum.congr_fun ?_
  intro n
  simp only [d,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  ring

private lemma series_derivative {u : ℕ → ℝ} {g x : ℝ} (hg : 0 < g)
    (hu : ∀ n, 1 ≤ u n ∧ u n ≤ g^n) (hx : 0 ≤ x) (hr : x < g⁻¹) :
    ∃ a : ℝ, HasDerivAt (stepSeries u) a x ∧
      HasSum (fun n : ℕ => (n+1:ℝ)*u (n+1)*x^n) a :=
  bounded_series_derivative hg (fun n => ⟨zero_le_one.trans (hu n).1,(hu n).2⟩)
    hx hr (series_sum hg hu hx hr).1

/-- A coefficient surplus at order one gives a linear correction to the derivative. -/
lemma ode_surplus {u : ℕ → ℝ} {g x δ : ℝ} (hg : 0 < g)
    (hu : ∀ n, 1 ≤ u n ∧ u n ≤ g^n)
    (ho : ∀ n, convolution u u n + forward (convolution (convolution u u) u) n / 4 +
      (if n = 1 then δ else 0) ≤
      (n+1:ℝ)*u (n+1)) (hx : 0 ≤ x) (hr : x < g⁻¹) :
    ∃ a : ℝ, HasDerivAt (stepSeries u) a x ∧
      (stepSeries u x)^2 + x*(stepSeries u x)^3/4 + δ*x ≤ a := by
  have hs : HasSum (fun n => u n * x^n) (stepSeries u x) := (series_sum hg hu hx hr).1.hasSum
  have h₂ := cauchy hs hs
  have h₃ := shift (cauchy h₂ hs)
  obtain ⟨a,hd,ha⟩ := series_derivative hg hu hx hr
  refine ⟨a,hd,?_⟩
  rw [pow_succ _ 2,sq]
  refine hasSum_le ?_ ((h₂.add (h₃.div_const 4)).add (hasSum_ite_eq 1 (δ*x))) ha
  intro n
  have hh := mul_le_mul_of_nonneg_right (ho n) (pow_nonneg hx n)
  by_cases e : n = 1
  · subst n
    simp only [ite_true,pow_one] at hh ⊢
    linarith only [hh]
  · simp only [ite_eq_right e] at hh ⊢
    linarith only [hh]

private lemma ode_at {u : ℕ → ℝ} {g x : ℝ} (hg : 0 < g)
    (hu : ∀ n, 1 ≤ u n ∧ u n ≤ g^n)
    (ho : ∀ n, convolution u u n + forward (convolution (convolution u u) u) n / 4 ≤
      (n+1:ℝ)*u (n+1)) (hx : 0 ≤ x) (hr : x < g⁻¹) :
    ∃ a : ℝ, HasDerivAt (stepSeries u) a x ∧
      (stepSeries u x)^2 + x*(stepSeries u x)^3/4 ≤ a := by
  simpa using ode_surplus (δ := 0) hg hu (by simpa using ho) hx hr

lemma decreasing {r : ℝ} (f : ℝ → ℝ)
    (hf : ∀ t ∈ Set.Ico 0 r, ∃ D ≤ 0, HasDerivAt f D t) :
    AntitoneOn f (Set.Ico 0 r) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ico _ _) ?_ ?_ ?_
  · intro t ht
    obtain ⟨_, _, h⟩ := hf t ht
    exact h.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨_, _, h⟩ := hf t (interior_subset ht)
    exact h.differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨_, hi, h⟩ := hf t (interior_subset ht)
    exact h.deriv.le.trans hi

private lemma right_comparison {r x : ℝ} (hx : x ∈ Set.Ico 0 r) (f g : ℝ → ℝ)
    (hg : ContinuousAt g r) (hfg : ∀ t ∈ Set.Ico 0 r, g t ≤ f t)
    (hf : ∀ t ∈ Set.Ico 0 r, ∃ D ≤ 0, HasDerivAt f D t) : g r ≤ f x := by
  refine le_of_tendsto (x := 𝓝[<] r) (hg.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [(eventually_gt_nhds hx.2).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with y hxy hy
  have h : y ∈ Set.Ico 0 r := ⟨hx.1.trans hxy.le,hy⟩
  exact (hfg y h).trans (decreasing f hf hx h hxy.le)

/-- Compare the reciprocal series and its square to polynomials at the right endpoint. -/
private lemma distance_bound {r : ℝ} (U : ℝ → ℝ)
    (hu : ∀ t ∈ Set.Ico 0 r, 0 < U t)
    (hd : ∀ t ∈ Set.Ico 0 r, ∃ a, HasDerivAt U a t ∧ (U t)^2 + t*(U t)^3/4 ≤ a)
    (x : ℝ) (hx : x ∈ Set.Ico 0 r) :
    (r-x)*(5*r-3*x)*(U x)^2 ≤ 4 := by
  have low (s : ℝ) (hs : s ∈ Set.Ico 0 r) : (r-s)*U s ≤ 1 := by
    rw [← le_div_iff₀ (hu s hs),one_div, sub_le_iff_le_add]
    refine right_comparison hs (fun t => (U t)⁻¹ + t) (fun t => t) continuousAt_id ?_ ?_
    · exact fun t ht => le_add_of_nonneg_left (inv_pos.mpr (hu t ht)).le
    intro t ht
    obtain ⟨a,ha,ho⟩ := hd t ht
    have hp := hu t ht
    refine ⟨_, ?_, (ha.inv hp.ne').add (hasDerivAt_id' t)⟩
    field_simp
    linarith [div_nonneg (mul_nonneg ht.1 (pow_pos hp 3).le) (show (0:ℝ) ≤ 4 by norm_num)]
  have edge :
      8*r*r - 3*r^2 ≤ 4*((U x)⁻¹)^2 + (8*r*x - 3*x^2) := by
    refine right_comparison hx (fun t => 4*((U t)⁻¹)^2 + (8*r*t - 3*t^2))
      (fun t => 8*r*t - 3*t^2) (by fun_prop) (fun _ _ => le_add_of_nonneg_left
      (by positivity)) ?_
    intro t ht
    obtain ⟨a,ha,ho⟩ := hd t ht
    have hp := hu t ht
    refine ⟨_, ?_, (((ha.inv hp.ne').pow 2).const_mul 4).add
      (((hasDerivAt_id' t).const_mul (8*r)).sub ((hasDerivAt_pow 2 t).const_mul 3))⟩
    norm_num
    field_simp
    linarith only [ho,mul_le_mul_of_nonneg_right (low t ht) (sq_nonneg (U t))]
  have hp := hu x hx
  field_simp at edge
  linarith

def partialPressure (u : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ range N, u n * x^(n+1) / (n+1:ℝ)

lemma partial_deriv (u : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    HasDerivAt (partialPressure u N) (∑ n ∈ range N, u n * x^n) x := by
  refine HasDerivAt.fun_sum (A := fun n : ℕ => fun y : ℝ => u n * y^(n+1) / (n+1:ℝ))
    (A' := fun n : ℕ => u n*x^n) fun n _ => ?_
  have h := ((hasDerivAt_pow (n+1) x).const_mul (u n)).div_const (n+1:ℝ)
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at h
  convert h using 1
  field_simp

/-- The derivative of 2xU/(2+xU) dominates every finite pressure derivative. -/
lemma partial_bound {u : ℕ → ℝ} {g : ℝ} (hg : 0 < g)
    (hu : ∀ n, 1 ≤ u n ∧ u n ≤ g^n)
    (ho : ∀ n, convolution u u n + forward (convolution (convolution u u) u) n / 4 ≤
      (n+1:ℝ)*u (n+1)) (N : ℕ) {x : ℝ} (hx : 0 ≤ x) (hr : x < g⁻¹) :
    partialPressure u N x ≤ 2*(x*stepSeries u x) / (2+x*stepSeries u x) := by
  let U := stepSeries u
  have hm : AntitoneOn (fun y => partialPressure u N y -
      2*(y*U y) / (2+y*U y)) (Set.Ico 0 g⁻¹) := by
    refine decreasing _ ?_
    intro t ht
    obtain ⟨hs,hp⟩ := series_sum hg hu ht.1 ht.2
    obtain ⟨a,hd,ha⟩ := ode_at hg hu ho ht.1 ht.2
    have ht' := ht.1
    have hden : 0 < 2+t*stepSeries u t := by positivity
    have h := (hasDerivAt_id' t).mul hd
    refine ⟨_, ?_, (partial_deriv u N t).sub
      ((h.const_mul 2).div ((hasDerivAt_const t 2).add h) hden.ne')⟩
    rw [sub_nonpos]
    have b : (∑ n ∈ range N, u n * t^n) ≤ stepSeries u t :=
      hs.sum_le_tsum _ fun n _ => mul_nonneg (zero_le_one.trans (hu n).1) (pow_nonneg ht.1 _)
    apply b.trans
    simp only [Pi.mul_apply]
    rw [le_div_iff₀ (pow_pos hden 2)]
    linarith only [mul_le_mul_of_nonneg_left ha ht']
  have h := hm (show (0:ℝ) ∈ Set.Ico 0 g⁻¹ from ⟨le_rfl,inv_pos.mpr hg⟩) ⟨hx,hr⟩ hx
  have h0 : partialPressure u N 0 = 0 := by simp [partialPressure]
  simp only [h0,zero_mul,mul_zero,zero_div,sub_zero,sub_nonpos] at h
  exact h

private lemma pressure_series {u : ℕ → ℝ} {g : ℝ} (hg : 0 < g)
    (hu : ∀ n, 1 ≤ u n ∧ u n ≤ g^n)
    (ho : ∀ n, convolution u u n + forward (convolution (convolution u u) u) n / 4 ≤
      (n+1:ℝ)*u (n+1)) :
    Summable (fun n => u n * (g⁻¹)^(n+1) / (n+1:ℝ)) ∧ edgePressure u g⁻¹ ≤ 2 := by
  have hr : 0 < g⁻¹ := inv_pos.mpr hg
  have b (n : ℕ) : partialPressure u n g⁻¹ ≤ 2 := by
    have hc : ContinuousAt (partialPressure u n) g⁻¹ :=
      (partial_deriv u n _).continuousAt
    refine le_of_tendsto (x := 𝓝[<] g⁻¹) (hc.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [(eventually_gt_nhds hr).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with y hy hy'
    have hU := (series_sum hg hu hy.le hy').2
    refine (partial_bound hg hu ho n hy.le hy').trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hs : Summable (fun n => u n * (g⁻¹)^(n+1) / (n+1:ℝ)) := by
    refine summable_of_sum_range_le ?_ b
    intro n
    have := zero_lt_one.trans_le (hu n).1
    positivity
  exact ⟨hs,le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall b)⟩

/-- Uniform control of the density series at the negative edge. -/
theorem uniformEdge
    (hODE : ∀ {d : ℕ}, 0 < d → ∀ {f : Space d → ℝ}, Repulsive f → ∀ n : ℕ,
      let u := rooted f
      convolution u u n + forward (convolution (convolution u u) u) n / 4 ≤
        (n+1:ℝ)*u (n+1))
    {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (x : ℝ) (hx : 0 ≤ x) (hr : x < (growth f)⁻¹) :
    let r := (growth f)⁻¹
    let U := stepSeries (rooted f)
    Summable (fun n => rooted f n * x^n) ∧
    (∃ a : ℝ, HasDerivAt U a x ∧ (U x)^2 + x*(U x)^3/4 ≤ a) ∧
      (r-x)*(5*r-3*x)*(U x)^2 ≤ 4 := by
  intro r U
  have hg : 0 < growth f := Real.exp_pos _
  have hu := (growthBounds hd hf).2.2.1
  have ho := hODE hd hf
  refine ⟨(series_sum hg hu hx hr).1,ode_at hg hu ho hx hr,?_⟩
  exact distance_bound U (fun t ht => (series_sum hg hu ht.1 ht.2).2)
    (fun t ht => ode_at hg hu ho ht.1 ht.2) x ⟨hx,hr⟩

/-- Absolute convergence of the pressure at its critical modulus, with a universal bound. -/
theorem edgeSum
    (hODE : ∀ {d : ℕ}, 0 < d → ∀ {f : Space d → ℝ}, Repulsive f → ∀ n : ℕ,
      let u := rooted f
      convolution u u n + forward (convolution (convolution u u) u) n / 4 ≤
        (n+1:ℝ)*u (n+1))
    {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    let r := (growth f)⁻¹
    Summable (fun n => rooted f n * r^(n+1) / (n+1:ℝ)) ∧
      edgePressure (rooted f) r ≤ 2 := by
  exact pressure_series (g := growth f) (Real.exp_pos _) (growthBounds hd hf).2.2.1 (hODE hd hf)

end
end MayerRatios.Negative
