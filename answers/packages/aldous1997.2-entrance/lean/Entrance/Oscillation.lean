module

public import Entrance.Rows

@[expose] public section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance

namespace ProfileLaw

open Driver

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Ω → ℝ → ℝ} {T : Ω → ℕ → ℝ} {c : ℕ → ℝ} {v h θ d : ℝ}

def step (X : Ω → ℝ → ℝ) (v : ℝ) (ω : Ω) (w : ℝ) := X ω (v+w) - X ω v

omit [IsProbabilityMeasure μ] in
theorem increments {X : Ω → ℝ → ℝ} (hx : Rising μ X) (hv : 0 ≤ v) :
    Rising μ (step X v) where
  measurable w hw := (hx.measurable _ (add_nonneg hv hw)).sub (hx.measurable _ hv)
  integrable w hw := (hx.integrable _ (add_nonneg hv hw)).sub (hx.integrable _ hv)
  mean w hw := by
    have hi := hx.inc v (v+w) hv (le_add_of_nonneg_right hw) Set.univ MeasurableSet.univ
    simp only [Set.preimage_univ, Measure.restrict_univ] at hi
    unfold step
    rw [integral_sub (hx.integrable _ (add_nonneg hv hw)) (hx.integrable _ hv)]
    exact sub_nonneg.mpr hi
  inc s t hs hst A hA := by
    let F (x : ℝ → ℝ) (w : ℝ) := x (v+max 0 (min s w)) - x v
    have hf : Measurable F :=
      Measurable.of_eval fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _)
    have he : past (step X v) s = F ∘ past X (v+s) := by
      funext ω w
      have hvw : 0 ≤ v+max 0 (min s w) := add_nonneg hv (le_max_left _ _)
      have hw : v+max 0 (min s w) ≤ v+s := by
        gcongr
        exact max_le hs (min_le_left _ _)
      simp only [past, step, Function.comp, F, min_eq_right hw, min_eq_right (le_add_of_nonneg_right hs),
        max_eq_right hvw, max_eq_right hv]
    rw [he, Set.preimage_comp]
    unfold step
    rw [integral_sub (hx.integrable _ (add_nonneg hv hs)).integrableOn (hx.integrable _ hv).integrableOn,
      integral_sub (hx.integrable _ (add_nonneg hv (hs.trans hst))).integrableOn
        (hx.integrable _ hv).integrableOn]
    exact sub_le_sub (hx.inc _ _ (add_nonneg hv hs) (add_le_add le_rfl hst) _ (hf hA)) le_rfl

omit [MeasurableSpace Ω] in
theorem step_right {X : Ω → ℝ → ℝ} {ω : Ω}
    (hr : ∀ w, ContinuousWithinAt (X ω) (Set.Ici w) w) (v w : ℝ) :
    ContinuousWithinAt (step X v ω) (Set.Ici w) w := by
  have ht : ContinuousWithinAt (fun t => v+t) (Set.Ici w) w := by fun_prop
  have hs : Set.MapsTo (fun t => v+t) (Set.Ici w) (Set.Ici (v+w)) :=
    fun _ h => add_le_add le_rfl h
  exact ((hr _).comp ht hs).sub continuousWithinAt_const

def cell (d v h : ℝ) := Real.exp (-(v*d)) - Real.exp (-((v+h)*d))

theorem cell_nonneg (hd : 0 ≤ d) (hh : 0 ≤ h) (v : ℝ) : 0 ≤ cell d v h := by
  unfold cell
  refine sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg ?_))
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hh) hd

theorem cell_lt (hd : 0 ≤ d) (hv : 0 ≤ v) (h : ℝ) : cell d v h < 1 := by
  have he : Real.exp (-(v*d)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hv hd))
  exact (sub_lt_self _ (Real.exp_pos _)).trans_le he

theorem cell_range (hd : 0 ≤ d) (hv : 0 ≤ v) (hh : 0 ≤ h) :
    h*d - h*(v+h/2)*d^2 ≤ cell d v h ∧ cell d v h ≤ h*d := by
  let U := 1 - Real.exp (-(h*d))
  let V := 1 - Real.exp (-(v*d))
  have he : cell d v h = U - U*V := by
    unfold cell U V
    rw [add_mul, neg_add, Real.exp_add]
    ring
  have hU : 0 ≤ U := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hh hd)))
  have hV : 0 ≤ V := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hv hd)))
  have h₁ : U ≤ h*d := by unfold U; linarith [Real.one_sub_le_exp_neg (h*d)]
  have h₂ : V ≤ v*d := by unfold V; linarith [Real.one_sub_le_exp_neg (v*d)]
  have h₃ : h*d - (h*d)^2/2 ≤ U := by
    have hb := (penalty_bounds zero_le_one (mul_nonneg hh hd)).2
    simp only [penalty, mul_one] at hb
    unfold U
    linarith
  rw [he]
  constructor
  · linarith [mul_le_mul h₁ h₂ hV (mul_nonneg hh hd)]
  · exact (sub_le_self _ (mul_nonneg hU hV)).trans h₁

theorem cell_prob (H : DriverLaw μ B T c) {i : ℕ} (hd : 0 < c i)
    (hv : 0 ≤ v) (hh : 0 ≤ h) :
    μ.real {ω | v < T ω i ∧ T ω i ≤ v+h} = cell (c i) v h := by
  have he : {ω | v < T ω i ∧ T ω i ≤ v+h} =
      {ω | v < T ω i} \ {ω | v+h < T ω i} := by ext; simp
  have hs : {ω | v+h < T ω i} ⊆ {ω | v < T ω i} :=
    fun _ hw => (le_add_of_nonneg_right hh).trans_lt hw
  rw [he, measureReal_sdiff hs (measurableSet_lt measurable_const H.measurableT.eval),
    H.survival i hd _ hv, H.survival i hd _ (add_nonneg hv hh)]
  rfl

theorem tick_step (d t v : ℝ) (hh : 0 ≤ h) :
    tick d t (v+h) - tick d t v =
      d * (if v < t ∧ t ≤ v+h then 1 else 0) - d^2*h := by
  rcases le_or_gt t v with ht | ht
  · simp only [tick, ht, ht.trans (le_add_of_nonneg_right hh), not_lt.mpr ht, false_and,
      ↓reduceIte]
    ring
  · simp only [tick, not_le.mpr ht, ht, true_and, ↓reduceIte]
    ring

def expCell (d v h θ : ℝ) := Real.exp (θ*h*d^2) *
  (1 - cell d v h * (1 - Real.exp (-(θ*d))))

theorem exp_cell_pos (hd : 0 ≤ d) (hv : 0 ≤ v) (hh : 0 ≤ h) (θ : ℝ) :
    0 < expCell d v h θ := by
  have h₁ := cell_nonneg hd hh v
  have h₂ := cell_lt hd hv h
  unfold expCell
  refine mul_pos (Real.exp_pos _) (sub_pos.mpr ?_)
  exact lt_of_le_of_lt (mul_le_of_le_one_right h₁ (sub_le_self _ (Real.exp_pos _).le)) h₂

theorem exp_cell_le (hd : 0 ≤ d) (hv : 0 ≤ v) (hh : 0 ≤ h) (hθ : 0 ≤ θ) :
    expCell d v h θ ≤ Real.exp (h * (θ^2/2+θ*(v+h/2)) * d^3) := by
  have hs := cell_range hd hv hh
  have ha := cell_nonneg hd hh v
  have hb := (penalty_bounds zero_le_one (mul_nonneg hθ hd)).2
  simp only [penalty, mul_one, one_mul, one_pow] at hb
  unfold expCell
  refine (mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hs.1 (mul_nonneg hθ hd),
    mul_le_mul_of_nonneg_right hs.2 (show 0 ≤ (θ*d)^2/2 by positivity),
    mul_le_mul_of_nonneg_left hb ha]

theorem step_exp_tick (H : DriverLaw μ B T c) {i : ℕ} (hd : 0 ≤ c i)
    (hv : 0 ≤ v) (hh : 0 ≤ h) (θ : ℝ) :
    (∫ ω, Real.exp (-θ * (tick (c i) (T ω i) (v+h) - tick (c i) (T ω i) v)) ∂μ) =
      expCell (c i) v h θ := by
  rcases hd.eq_or_lt with hz | hp
  · simp [tick, expCell, ← hz]
  let E := {ω | v < T ω i ∧ T ω i ≤ v+h}
  have he : MeasurableSet E := (measurableSet_lt measurable_const H.measurableT.eval).inter
    (measurableSet_le H.measurableT.eval measurable_const)
  have heq : (fun ω => Real.exp (-θ * (tick (c i) (T ω i) (v+h) - tick (c i) (T ω i) v))) =
      fun ω => Real.exp (θ*h*(c i)^2) *
        (1 - E.indicator (fun _ => 1 - Real.exp (-(θ*c i))) ω) := by
    funext ω
    rw [tick_step _ _ _ hh]
    by_cases hω : v < T ω i ∧ T ω i ≤ v+h
    · have hm : ω ∈ E := hω
      rw [Set.indicator_of_mem hm, ite_eq_left hω, sub_sub_cancel, ← Real.exp_add]
      ring_nf
    · have hm : ω ∉ E := hω
      rw [Set.indicator_of_notMem hm, ite_eq_right hω]
      ring_nf
  rw [heq, integral_const_mul, integral_sub (integrable_const _) ((integrable_const _).indicator he),
    integral_const, probReal_univ, one_smul, integral_indicator_const _ he]
  have hE : μ.real E = cell (c i) v h := cell_prob H hp hv hh
  rw [hE]
  rfl

theorem step_exp (H : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i)
    (hv : 0 ≤ v) (hh : 0 ≤ h) (m : ℕ) (θ : ℝ) :
    (∫ ω, Real.exp (θ * step (signal (range m) c 0 B T) v ω h) ∂μ) =
      ∏ i ∈ range m, expCell (c i) v h θ := by
  let F (i : Fin m) (t : ℝ) := Real.exp (-θ * (tick (c i) t (v+h) - tick (c i) t v))
  have hF (i : Fin m) : Measurable (F i) :=
    (measurable_const.mul ((measurable_tick _ _).sub (measurable_tick _ _))).exp
  have hi := H.clocks.precomp (Fin.val_injective (n := m))
  have hprod := hi.integral_fun_prod_comp (fun _ => H.measurableT.eval.aemeasurable)
    (fun i => (hF i).aestronglyMeasurable)
  have he : (fun ω => Real.exp (θ * step (signal (range m) c 0 B T) v ω h)) =
      (fun ω => ∏ i : Fin m, F i (T ω i)) := by
    funext ω
    have hg : θ * step (signal (range m) c 0 B T) v ω h =
        -θ * (jumps (range m) c (T ω) (v+h) - jumps (range m) c (T ω) v) := by
      unfold step signal
      ring
    rw [hg]
    unfold jumps
    rw [← sum_sub_distrib, ← Fin.sum_univ_eq_sum_range, mul_sum, Real.exp_sum]
  rw [he, hprod, ← Fin.prod_univ_eq_prod_range (fun i => expCell (c i) v h θ)]
  exact prod_congr rfl fun i _ => step_exp_tick H (hc i.val) hv hh θ

theorem increment_bound (H : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i)
    (hv : 0 ≤ v) (hh : 0 ≤ h) (m : ℕ) (hθ : 0 < θ) (τ ε : ℝ) :
    μ.real (crosses (step (height B (jumpPrefix c T m) τ 0) v) ε h) ≤
      Real.exp (-θ*(ε - |τ| * h) + h*(θ^2/2+θ*(v+h/2)) * ∑ i ∈ range m, c i ^ 3) := by
  let Y := step (signal (range m) c 0 B T) v
  have hsub : crosses (step (height B (jumpPrefix c T m) τ 0) v) ε h ⊆
      crosses Y (ε - |τ| * h) h := by
    rintro ω ⟨w, hw, he⟩
    refine ⟨w, hw, ?_⟩
    have he' : step (height B (jumpPrefix c T m) τ 0) v ω w = Y ω w - τ*w := by
      unfold Y step signal height
      rw [Real.sqrt_zero]
      change -(_ + _ - _ + jumpPrefix c T m ω (v+w)) - -(_ + _ - _ + jumpPrefix c T m ω v) =
        -(_ + jumpPrefix c T m ω (v+w)) - -(_ + jumpPrefix c T m ω v) - _
      ring
    have ht : -(τ*w) ≤ |τ| * h :=
      (neg_le_abs _).trans (by rw [abs_mul, abs_of_nonneg hw.1]; gcongr; exact hw.2)
    linarith
  have hi : Integrable (fun ω => Real.exp (θ*Y ω h)) μ := by
    apply mgf_pos_iff.mp
    unfold mgf Y
    rw [step_exp H hc hv hh]
    exact prod_pos fun i _ => exp_cell_pos (hc i) hv hh θ
  have hmax := (increments (signal_rising H hc (range m) 0) hv).maximal
    (z := ε - |τ| * h) hh (fun ω w _ => step_right (signal_right H _ _ ω) v w) hθ hi
  rw [step_exp H hc hv hh] at hmax
  refine (measureReal_mono hsub).trans (hmax.trans ?_)
  rw [Real.exp_add, mul_sum, Real.exp_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact prod_le_prod₀ (fun i _ => (exp_cell_pos (hc i) hv hh θ).le)
    (fun i _ => exp_cell_le (hc i) hv hh hθ.le)

end ProfileLaw

end Entrance
