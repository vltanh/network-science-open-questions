module

public import CriticalSlope.Poisson

public section

open Real

namespace CriticalSlope

open MeasureTheory

/-- Geometric input at one rate t. u is a common upper scale for long
occupied arms. The conditional probabilities refer to counts in one cell
and in the entire domain. -/
structure Observation (I A : Type*) [Fintype I] [DecidableEq I] [MeasurableSpace A]
    (n T : ℕ) (t a K u v : ℝ) (whole : ℕ → ℝ) where
  ν : I → Measure A
  prob : ∀ i, IsProbabilityMeasure (ν i)
  E : Set (I → A)
  Q : Fin n → Plan E T
  shift : I → Fin 4 → Equiv.Perm (Fin n)
  p : I → ℕ → ℝ
  bounded : ∀ i k, p i k ∈ Set.Icc (0:ℝ) 1
  increasing : ∀ i, Monotone (p i)
  unconditional : ∀ i, (Measure.pi ν).real E = law (p i) t
  remove : ∀ i, ((Measure.pi ν).prod (Measure.pi ν)).real (Drops E i) ≤
    (Measure.pi ν).real E - p i 0
  add : ∑ i, law (diff (p i)) t =
    Fintype.card I * law (diff whole) (Fintype.card I * t)
  variance : v ≤ (Measure.pi ν).real E * (1 - (Measure.pi ν).real E)
  arms : ∀ i j, ∃ d, ∃ s B r w : ℝ, s = ((shift i d j).val:ℝ)+1 ∧
    0 ≤ B ∧ 0 ≤ r ∧ 0 ≤ w ∧ s ≤ n * (K * B)^2 ∧ r * B ≤ K * u ∧
    w ≤ K * s^(-a) ∧ (Measure.pi ν).real ((Q j).queried i) ≤ r * w

variable {I A : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace A]
    {n T : ℕ} [NeZero n] {t a K u v : ℝ} {whole : ℕ → ℝ}

/-- The decision and cell estimates give a lower bound for the response
to a change in the intensity of points. -/
theorem response (P : Observation I A n T t a K u v whole)
    (ht : 0 < t) (ha : 0 < a) (ha' : a < 1/2) (hk : 0 ≤ K) (hu : 0 ≤ u) :
    v ≤ 4 * (K^3*u) / (1/2-a) * (n:ℝ)^(-a) *
        (t * exp t * (Fintype.card I * law (diff whole) (Fintype.card I * t))) := by
  let _ := P.prob
  refine crossing_cost P.ν P.Q ha ha' (by positivity) P.shift ?_ P.variance ?_
  · intro i j
    obtain ⟨d,s,B,r,w,rfl,hb,hr,hw,c,g,dv,q⟩ := P.arms i j
    exact ⟨d, query_cost (by positivity) (by positivity) hk hr hu hb hw c g dv q⟩
  rw [← P.add, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (P.remove i).trans ?_
  rw [P.unconditional i]
  exact cell_bound (P.bounded i) (P.increasing i) ht

omit [NeZero n] in
theorem total_derivative (hw : ∀ k, whole k ∈ Set.Icc (0:ℝ) 1)
    (m t : ℝ) :
    HasDerivAt (fun x => law whole (m*x)) (m * law (diff whole) (m*t)) t := by
  have d := (law_deriv hw (m*t)).comp t ((hasDerivAt_id' t).const_mul m)
  simpa only [mul_one, mul_comm _ m, Function.comp_def] using d

/-- Integrate the response over a window of nondegenerate crossings. -/
theorem window {l h : ℝ} (hl : 0 < l) (hh : l < h)
    (ha : 0 < a) (ha' : a < 1/2) (hk : 0 ≤ K) (hu : 0 ≤ u)
    (hw : ∀ k, whole k ∈ Set.Icc (0:ℝ) 1)
    (jump : law whole (Fintype.card I * h) - law whole (Fintype.card I * l) ≤ 1)
    (data : ∀ x ∈ Set.Ioo l h, Nonempty (Observation I A n T x a K u v whole)) :
    v * (h-l) ≤ (4*K^3/(1/2-a) * (h*exp h)) * (u * (n:ℝ)^(-a)) := by
  let m : ℝ := Fintype.card I
  let f := fun x => law whole (m*x)
  let f' := fun x => m * law (diff whole) (m*x)
  have dr : ∀ x, HasDerivAt f (f' x) x := total_derivative hw m
  have cont : Continuous f := continuous_iff_continuousAt.mpr fun x => (dr x).continuousAt
  obtain ⟨x,hx,eq⟩ := exists_hasDerivAt_eq_slope f f' hh cont.continuousOn
    (fun x _ => dr x)
  obtain ⟨P⟩ := data x hx
  have pos := lt_trans hl hx.1
  have z := response P pos ha ha' hk hu
  have c : 0 < (1/2:ℝ)-a := sub_pos.mpr ha'
  have le : x * exp x * f' x ≤ h * exp h * (1 / (h-l)) := by
    rw [eq]
    have : f h - f l ≤ 1 := jump
    have ab : 0 ≤ x * exp x := by positivity
    apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right this
      (sub_pos.mpr hh).le) ab)
    exact mul_le_mul_of_nonneg_right (mul_le_mul hx.2.le (Real.exp_le_exp.mpr hx.2.le)
      (exp_pos _).le (pos.trans hx.2).le) (by have := sub_pos.mpr hh; positivity)
  have b := z.trans (mul_le_mul_of_nonneg_left le (by positivity))
  rw [← le_div_iff₀ (sub_pos.mpr hh)]
  apply b.trans_eq
  ring

end CriticalSlope
