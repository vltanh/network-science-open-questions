module

public import Entrance.Gaussian

/-! Gaussian test events for the bounded-time exclusion. -/

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

private theorem unit_lower {f : ℝ → ℝ} (hf : Continuous f) {a c : ℝ}
    (hl : ∀ x ∈ Set.Icc a (a+1), c ≤ f x) :
    c ≤ ∫ x in Set.Ioc a (a+1), f x := by
  have ha : a ≤ a+1 := by linarith
  have h := intervalIntegral.integral_mono_on ha (μ := volume)
    (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _) hl
  rw [intervalIntegral.integral_const, intervalIntegral.integral_of_le ha] at h
  simpa using h

private theorem log_slack {d v : ℝ} (hv : 1 ≤ v) : -(|Real.log d| * v) ≤ Real.log d := by
  have h := le_mul_of_one_le_right (abs_nonneg (Real.log d)) hv
  exact (neg_le_neg h).trans (neg_abs_le _)

/-- The Gaussian at time 1/v yields an exponential lower bound in v. See `lem:terminal-test`. -/
theorem terminalTest (s t : ℝ) (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 1 ≤ v →
      Real.exp (-(C*v)) ≤ normalTail ((s+t*(1/v)-(1/v)^2/2) / Real.sqrt (1/v)) := by
  let d := (Real.sqrt (2 * Real.pi))⁻¹
  let A := s + |t| + 1
  have hd : 0 < d := by unfold d; positivity
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A^2/2 + |Real.log d|,by positivity,?_⟩
  intro v hv
  have hv' : 0 < v := by linarith
  let x := (s + t*(1/v) - (1/v)^2/2) / Real.sqrt (1/v)
  let a := (s+|t|) * Real.sqrt v
  have ha : 0 < a := by unfold a; positivity
  have hx : x ≤ a := by
    have ht : t*(1/v) ≤ |t| := by
      apply le_trans (mul_le_mul_of_nonneg_right (le_abs_self t) (by positivity))
      exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hv').mpr hv)
    unfold x a
    rw [one_div,Real.sqrt_inv,div_inv_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [← one_div]
    linarith [sq_nonneg (1/v)]
  let f := fun y : ℝ => Real.exp (-(1/2:ℝ)*y^2)
  have hf : Continuous f := by unfold f; fun_prop
  have hlow : Real.exp (-(A^2*v)/2) ≤ ∫ y in Set.Ioc a (a+1), f y := by
    apply unit_lower hf
    intro y hy
    have hy' : y ≤ A*Real.sqrt v := by
      have h1 := Real.one_le_sqrt.mpr hv
      exact hy.2.trans (by unfold A a; linarith)
    have he := pow_le_pow_left₀ (ha.le.trans hy.1) hy' 2
    rw [mul_pow,Real.sq_sqrt hv'.le] at he
    exact Real.exp_le_exp.mpr (by linarith)
  have hi : Integrable f volume := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)
  have sub : Set.Ioc a (a+1) ⊆ Set.Ioi x := fun _ h => hx.trans_lt h.1
  have hm : (∫ y in Set.Ioc a (a+1), f y) ≤ ∫ y in Set.Ioi x, f y :=
    setIntegral_mono_set hi.integrableOn
      (Eventually.of_forall (fun _ => (Real.exp_pos _).le)) (Eventually.of_forall fun _ h => sub h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hlow.trans hm) hd.le)
  change _ ≤ d * Real.exp _
  conv_rhs => lhs; rw [← Real.exp_log hd]
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [log_slack (d := d) hv]

private theorem strip_point {s u : ℝ} (hs : 0 < s) (hu : 1 ≤ u) (y : ℝ)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    Real.exp (-(1/2:ℝ)) * (s^2/(2+s^2)/u) ≤
      Real.exp (-y^2/(2*u)) - Real.exp (-(y+s)^2/(2*u)) := by
  have hu' : 0 < u := by linarith
  let z := s^2/(2*u)
  have hz : 0 < z := by unfold z; positivity
  have hz' : z ≤ s^2/2 :=
    div_le_div_of_nonneg_left (sq_nonneg s) (by norm_num) (by linarith)
  have hlow : s^2/(2+s^2)/u ≤ 1 - Real.exp (-z) := by
    apply le_of_mul_le_mul_left _ (show 0 < z+1 by positivity)
    calc
      _ ≤ (s^2/2+1) * (s^2/(2+s^2)/u) :=
        mul_le_mul_of_nonneg_right (add_le_add_left hz' _) (by positivity)
      _ = z := by unfold z; field_simp; ring
      _ ≤ _ := by linarith [expBound z]
  have hdiff : Real.exp (-(y+s)^2/(2*u)) ≤
      Real.exp (-y^2/(2*u)) * Real.exp (-z) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    unfold z
    field_simp
    nlinarith [mul_nonneg hy.1 hs.le]
  have hg : Real.exp (-(1/2:ℝ)) ≤ Real.exp (-y^2/(2*u)) := by
    rw [Real.exp_le_exp,le_div_iff₀ (by positivity)]
    nlinarith [hy.1,hy.2]
  linarith [mul_le_mul hg hlow (by positivity) (Real.exp_pos _).le]

private theorem strip_lower {s u : ℝ} (hs : 0 < s) (hu : 1 ≤ u) :
    ((Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(1/2:ℝ)) * (s^2/(2+s^2))) /
      (u * Real.sqrt u) ≤ reflectedStrip s u := by
  have hu' : 0 < u := by linarith
  have hi := unit_lower
    (f := fun y : ℝ => Real.exp (-y^2/(2*u)) - Real.exp (-(y+s)^2/(2*u)))
    (by fun_prop) (a := 0) (c := Real.exp (-(1/2:ℝ)) * (s^2/(2+s^2)/u))
    (fun y hy => strip_point hs hu y (by simpa using hy))
  rw [zero_add] at hi
  unfold reflectedStrip
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (by positivity))
  exact le_of_eq (by ring)

private theorem cost_bound {u : ℝ} (hu : 1 ≤ u) (t : ℝ) :
    (u+|t|) + (u+|t|)^2*u/2 ≤ ((1+|t|) + (1+|t|)^2/2)*u^3 := by
  have hu' := zero_le_one.trans hu
  have hm : u+|t| ≤ (1+|t|)*u := by
    linarith [le_mul_of_one_le_right (abs_nonneg t) hu]
  have h1 : u+|t| ≤ (1+|t|)*u^3 := hm.trans
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hu (by decide)) (by positivity))
  have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm 2) hu'
  linarith

/-- The reflected strip and drift cost give the cubic survival exponent. See `lem:survival-test`. -/
theorem survivalTestBound (s t : ℝ) (hs : 0 < s) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, 1 ≤ u →
      Real.exp (-(K*u^3)) ≤ survivalTest s t u := by
  let A := (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(1/2:ℝ)) * (s^2/(2+s^2))
  let M := (1+|t|) + (1+|t|)^2/2
  have hA : 0 < A := by unfold A; positivity
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M + 2 + |Real.log A|,by positivity,?_⟩
  intro u hu
  have hu' := zero_lt_one.trans_le hu
  have hu3 : u ≤ u^3 := le_self_pow₀ hu (by decide)
  have hpow : u * Real.sqrt u ≤ Real.exp (2*u) := by
    have h : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hroot : Real.sqrt u ≤ u :=
      Real.sqrt_le_iff.mpr ⟨hu'.le,le_self_pow₀ hu (by decide)⟩
    rw [two_mul,Real.exp_add]
    exact mul_le_mul h (hroot.trans h) (by positivity) (by positivity)
  have hstrip : Real.exp (Real.log A - 2*u) ≤ reflectedStrip s u := by
    rw [Real.exp_sub,Real.exp_log hA]
    exact (div_le_div_of_nonneg_left hA.le (by positivity) hpow).trans (strip_lower hs hu)
  unfold survivalTest
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hstrip (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp]
  have ht : (u+|t|) + (u+|t|)^2*u/2 ≤ M*u^3 := cost_bound hu t
  linarith [log_slack (d := A) (hu.trans hu3)]

/-- The CDF sandwich and Brownian comparison events imply escape of the graph time. See `thm:observed-escape`. -/
theorem escapeFromObservation (I : ℕ → Type) [∀ n, Fintype (I n)] (x : ∀ n, I n → ℝ)
    (s t : ℝ) (q : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (hx : ∀ n i, 0 ≤ x n i) (hs : 0 < s) (hq : ∀ n, 0 < q n)
    (hF : ∀ n u, 0 < u → F n u ≤ massEvent (x n) s (fun z => z ≤ u) ∧
      1 - F n u ≤ massEvent (x n) (s + q n*u) (fun z => u < z))
    (hlim : ∀ u, 0 < u → Tendsto (fun n => F n u) atTop (𝓝 (f u)))
    (hterminal : ∀ u ∈ Set.Ioc (0:ℝ) 1,
      normalTail ((s+t*u-u^2/2) / Real.sqrt u) ≤ f u)
    (hstrip : ∀ᶠ u : ℝ in atTop, survivalTest s t u ≤ 1 - f u) :
    Tendsto q atTop atTop := by
  obtain ⟨C,hC,he⟩ := terminalTest s t hs
  obtain ⟨K,hK,hl⟩ := survivalTestBound s t hs
  apply escapeTime I x s q F f C K hx hs hq hC hK hF hlim
  · intro v hv
    have hv' := zero_lt_one.trans_le hv
    exact (he v hv).trans (hterminal _ ⟨by positivity,(div_le_one hv').mpr hv⟩)
  · filter_upwards [eventually_ge_atTop 1,hstrip] with u hu h
    exact (hl u hu).trans h

end Entrance
