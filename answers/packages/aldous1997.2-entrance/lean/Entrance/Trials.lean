module

public import Entrance.Return

/-! Finite exponential selections and the queue at a fixed level. -/

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]

private theorem clock_union {μ : Measure Ω} [IsProbabilityMeasure μ] {x : I → ℝ} {w r : ℝ}
    {a : Ω → I → ℝ} (hclock : ∀ S, μ.real {ω | marked (a ω) w = S} = draw x r S)
    (E : ℝ → Prop) (A : Set Ω) (h : ∀ ω ∈ A, E (work x (a ω) w)) :
    μ.real A ≤ massEvent x r E := by
  let T := univ.filter fun S : Finset I => E (∑ i ∈ S, x i)
  let F (S : Finset I) := {ω | marked (a ω) w = S}
  have ha : A ⊆ ⋃ S ∈ T, F S := by
    intro ω hω
    exact Set.mem_iUnion₂.mpr ⟨marked (a ω) w,mem_filter.mpr ⟨mem_univ _,h ω hω⟩,rfl⟩
  refine (measureReal_mono ha (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le T F).trans ?_)
  unfold F
  simp_rw [hclock]
  rw [massEvent,← sum_filter]

/-- At each observation time the queue gives the initial and terminal independent selections. See `lem:clock-test`. -/
theorem queueBounds (I : Type) [Fintype I] (x : I → ℝ) (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a : Ω → I → ℝ) (Y : Ω → ℝ) (s q : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : 0 < s) (hq : 0 < q) (hm : Measurable Y)
    (here : ∀ ω, IsLeast {w : ℝ | 0 ≤ w ∧
      work (fun i => q*x i) (a ω) w - q*w ≤ -s} (s/q + Y ω))
    (hclock : ∀ w : ℝ, 0 ≤ w → ∀ S, μ.real {ω | marked (a ω) w = S} = draw x (q*w) S)
    (u : ℝ) (hu : 0 < u) :
    μ.real {ω | Y ω ≤ u} ≤ massEvent x s (fun z => z ≤ u) ∧
    1 - μ.real {ω | Y ω ≤ u} ≤ massEvent x (s+q*u) (fun z => u < z) := by
  have hw (ω : Ω) (v : ℝ) :
      work (fun i => q*x i) (a ω) (s/q + v) - q*(s/q + v) =
      q * (work x (a ω) (s/q + v) - v) - s := by
    unfold work
    rw [← mul_sum,mul_add,mul_div_cancel₀ _ hq.ne']
    ring
  constructor
  · have h0 := hclock (s/q) (by positivity)
    rw [mul_div_cancel₀ _ hq.ne'] at h0
    apply clock_union h0
    intro ω hω
    have hle := (here ω).1.2
    rw [hw] at hle
    have hm' : work x (a ω) (s/q + Y ω) ≤ Y ω := by
      by_contra! h
      linarith [mul_pos hq (sub_pos.mpr h)]
    have hpos : 0 ≤ Y ω := (sum_nonneg (fun i _ => hx i)).trans hm'
    refine le_trans ?_ (hm'.trans hω)
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans
        (le_add_of_nonneg_right hpos)⟩
    · exact fun i _ _ => hx i
  · have h1 := hclock (s/q + u) (by positivity)
    rw [mul_add,mul_div_cancel₀ _ hq.ne'] at h1
    have hc := measureReal_compl (μ := μ) (measurableSet_le hm (measurable_const (a := u)))
    rw [probReal_univ] at hc
    rw [← hc]
    apply clock_union h1
    intro ω hω
    by_contra! h
    apply hω
    have hi : s/q + Y ω ≤ s/q + u := (here ω).2 ⟨by positivity,by
      rw [hw]
      linarith [mul_nonpos_of_nonneg_of_nonpos hq.le (sub_nonpos.mpr h)]⟩
    exact le_of_add_le_add_left hi

/-- The transform of a selected mass factors over the vertices. See `lem:clock-test`. -/
theorem trialIdentity (I : Type) [Fintype I] (x : I → ℝ) (r θ : ℝ) :
    (∑ S : Finset I, draw x r S * Real.exp (θ * ∑ i ∈ S, x i)) = trial x r θ := by
  rw [trial,Fintype.prod_add]
  apply sum_congr rfl
  intro S _
  rw [draw,prod_mul_distrib,mul_sum,Real.exp_sum]
  ring

private theorem draw_nonneg {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) {r : ℝ}
    (hr : 0 ≤ r) (S : Finset I) : 0 ≤ draw x r S := by
  exact mul_nonneg (prod_nonneg fun i _ =>
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr (hx i)))))
    (prod_nonneg fun _ _ => (Real.exp_pos _).le)

theorem exponentialTest {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) {r : ℝ} (hr : 0 ≤ r)
    (θ b : ℝ) (E : ℝ → Prop) (h : ∀ z, E z → b ≤ θ*z) :
    massEvent x r E ≤ Real.exp (-b) * trial x r θ := by
  rw [massEvent,← trialIdentity,mul_sum]
  apply sum_le_sum
  intro S _
  have h0 := draw_nonneg hx hr S
  split
  next hE =>
    rw [mul_left_comm,← Real.exp_add]
    exact le_mul_of_one_le_right h0 (Real.one_le_exp_iff.mpr (by linarith [h _ hE]))
  next => positivity

theorem factor_nonneg {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (θ : ℝ) :
    0 ≤ (1 - Real.exp (-(r*x))) * Real.exp (θ*x) + Real.exp (-(r*x)) :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hr hx)))) (Real.exp_pos _).le) (Real.exp_pos _).le

private theorem half_min {z : ℝ} (hz : 0 ≤ z) :
    min z 1 ≤ 2 * (1 - Real.exp (-z)) := by
  have h := expBound z
  rcases le_total z 1 with h1|h1
  · rw [min_eq_left h1]
    apply le_of_mul_le_mul_left _ (show 0 < z+1 by linarith)
    nlinarith
  · rw [min_eq_right h1]
    nlinarith [Real.exp_pos (-z)]

private theorem laplace_factor {s M x : ℝ} (v : ℝ) (hx : 0 ≤ x) (hm : 0 ≤ M)
    (hM : x ≤ M) (hs : 0 < s) :
    (1 - Real.exp (-(s*x))) * Real.exp (-(v^2)*x) + Real.exp (-(s*x)) ≤
      Real.exp ((-s/(2*(1+s*M))) * (x * min (v^2*x) 1)) := by
  have h0 : 0 ≤ 1 - Real.exp (-(s*x)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hx' : s*x ≤ (1+s*M) * (1 - Real.exp (-(s*x))) := by
    have h := mul_le_mul_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_left hM hs.le) 1) h0
    nlinarith [expBound (s*x)]
  have hp := mul_le_mul hx' (half_min (z := v^2*x) (by positivity))
    (by positivity) (mul_nonneg (by positivity) h0)
  have he : s / (2*(1+s*M)) * (x * min (v^2*x) 1) ≤
      (1 - Real.exp (-(s*x))) * (1 - Real.exp (-(v^2*x))) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  rw [neg_div,neg_mul,neg_mul]
  refine le_trans ?_ (Real.one_sub_le_exp_neg _)
  linarith

/-- The small-time CDF lower bound controls a truncated sum of the vertex masses. See `lem:clock-test`. -/
theorem truncationBound (I : Type) [Fintype I] (x : I → ℝ) (s M C v : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hm : 0 ≤ M) (hM : ∀ i, x i ≤ M) (hs : 0 < s) (hv : 1 ≤ v)
    (h : Real.exp (-(C*v)) ≤ massEvent x s (fun z => z ≤ 1/v)) :
    s * truncation x v ≤ 2 * (1+s*M) * ((C+1)*v) := by
  have hv' : 0 < v := by linarith
  have he := exponentialTest hx hs.le (-(v^2)) (-v) (fun z => z ≤ 1/v) (by
    intro z hz
    have hh := mul_le_mul_of_nonneg_left hz (sq_nonneg v)
    rw [show v^2 * (1/v) = v by field_simp] at hh
    linarith)
  rw [neg_neg] at he
  have hp : trial x s (-(v^2)) ≤ Real.exp ((-s/(2*(1+s*M))) * truncation x v) := by
    rw [trial,truncation,mul_sum,Real.exp_sum]
    exact prod_le_prod₀ (fun i _ => factor_nonneg hs.le (hx i) _)
      (fun i _ => laplace_factor _ (hx i) hm (hM i) hs)
  have h' := (h.trans he).trans (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp,div_mul_eq_mul_div] at h'
  have h1 : 0 < 2 * (1+s*M) := by positivity
  have h2 := (le_div_iff₀ h1).mp
    (show -(C*v) - v ≤ -s * truncation x v / (2 * (1+s*M)) by linarith)
  linarith

private theorem positive_factor {x r θ v : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r)
    (hθ : 0 ≤ θ) (hv : 0 < v) :
    (1 - Real.exp (-(r*x))) * Real.exp (θ*x) + Real.exp (-(r*x)) ≤
      Real.exp ((θ + r*θ*Real.exp (θ/v^2)/v^2) * (x*min (v^2*x) 1)) := by
  have h1 := Real.one_le_exp_iff.mpr (mul_nonneg hθ hx)
  rcases le_total 1 (v^2*x) with h|h
  · rw [min_eq_right h,mul_one]
    refine le_trans ?_ (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hx))
    linarith [le_mul_of_one_le_right (Real.exp_pos (-(r*x))).le h1]
  · rw [min_eq_left h]
    have hb : θ*x ≤ θ/v^2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h hθ]
    have he : Real.exp (θ*x) - 1 ≤ θ*x * Real.exp (θ/v^2) := by
      have h' := expBound (-(θ*x))
      rw [neg_neg] at h'
      exact le_trans (by linarith : Real.exp (θ*x) - 1 ≤ θ*x * Real.exp (θ*x))
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb) (by positivity))
    have h' := mul_le_mul
      (show 1 - Real.exp (-(r*x)) ≤ r*x by linarith [Real.one_sub_le_exp_neg (r*x)])
      he (sub_nonneg.mpr h1) (mul_nonneg hr hx)
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [add_mul,show r*θ*Real.exp (θ/v^2)/v^2 * (x*(v^2*x)) =
      r*x * (θ*x*Real.exp (θ/v^2)) by field_simp]
    linarith [show 0 ≤ θ * (x * (v^2*x)) by positivity]

/-- The large and small mass estimates combine at cutoff 1/v². See `lem:clock-test`. -/
theorem splitMoment (I : Type) [Fintype I] (x : I → ℝ) (r θ v : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hr : 0 ≤ r) (hθ : 0 ≤ θ) (hv : 0 < v) :
    trial x r θ ≤ Real.exp ((θ + r*θ*Real.exp (θ/v^2)/v^2) * truncation x v) := by
  rw [trial,truncation,mul_sum,Real.exp_sum]
  exact prod_le_prod₀ (fun i _ => factor_nonneg hr (hx i) _)
    (fun i _ => positive_factor (hx i) hr hθ hv)

end Entrance
