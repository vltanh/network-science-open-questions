module

public import ReceiverTest.ScoreMoments

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Score

variable {k : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

def fourthAt (p : State → ℝ) (V : State → Vec k) (w : Vec k) :=
  ∑ s, p s * ⟪V s,w⟫^4

def fourthEnergy (p : State → ℝ) (V : State → Vec k) :=
  ∑ s, p s * ‖V s‖^4

/-- Original and Gaussian blocks have matching covariance and a common fourth moment bound. -/
structure Block (μ : Measure Ω) (Y : Ω → Vec k) (p : State → ℝ) (V : State → Vec k) : Prop where
  measurable : Measurable Y
  directional : ∀ w, Moments μ (fun ω => ⟪Y ω,w⟫) (varAt p V w) (3 * fourthAt p V w)
  radial : Integrable (fun ω => ‖Y ω‖^4) μ
  fourth : (∫ ω, ‖Y ω‖^4 ∂μ) ≤ 3 * fourthEnergy p V

lemma Block.comp {α : Type} [MeasurableSpace α] {ν : Measure α} {T : α → Ω}
    {Y : Ω → Vec k} {p : State → ℝ} {V : State → Vec k}
    (h : Block μ Y p V) (ht : MeasurePreserving T ν μ) : Block ν (fun z => Y (T z)) p V := by
  have hm := h.measurable
  refine ⟨hm.comp ht.measurable, fun w => (h.directional w).comp ht,
    ht.integrable_comp_of_integrable h.radial, ?_⟩
  rw [integral_preserving ht (fun z => ‖Y z‖^4) (by fun_prop)]
  exact h.fourth

lemma Block.memLp_sq {Y : Ω → Vec k} {p : State → ℝ} {V : State → Vec k}
    (h : Block μ Y p V) : MemLp (fun z => ‖Y z‖^2) 2 μ := by
  have hm := h.measurable
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  simpa only [← pow_mul] using h.radial

lemma vec_norm_sq (x : Vec k) :
    ‖x‖^2 = ∑ j : Fin k, ⟪x,EuclideanSpace.single j 1⟫^2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul]

lemma Block.energy [IsProbabilityMeasure μ] {Y : Ω → Vec k} {p : State → ℝ} {V : State → Vec k}
    (h : Block μ Y p V) : (∫ ω, ‖Y ω‖^2 ∂μ) = energyAt p V := by
  simp only [vec_norm_sq, energyAt_eq_sum]
  rw [integral_finsetSum _ (fun j _ =>
    (h.directional (EuclideanSpace.single j 1)).int_pow (by decide) (by decide))]
  exact sum_congr rfl fun j _ => (h.directional _).second

private lemma square_average (p a : State → ℝ) (hp : ∀ s, 0 ≤ p s) (hm : ∑ s, p s = 1) :
    (∑ s, p s * (a s)^2)^2 ≤ ∑ s, p s * (a s)^4 := by
  let m := ∑ s, p s * (a s)^2
  have h : 0 ≤ ∑ s, p s * ((a s)^2 - m)^2 :=
    sum_nonneg fun s _ => mul_nonneg (hp s) (sq_nonneg _)
  have he (s) : p s * ((a s)^2 - m)^2 =
      p s * (a s)^4 - 2*m * (p s * (a s)^2) + m^2*p s := by ring
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, hm, mul_one] at h
  change m^2 ≤ _
  change 0 ≤ _ - 2*m*m + m^2 at h
  linarith

variable {ι : Type} [Fintype ι] {p : ι → State → ℝ} {V : ι → State → Vec k}
    {d L : ℝ}

lemma varAt_sq_le (h : Frame p V d L) (i : ι) (w : Vec k) :
    (varAt (p i) (V i) w)^2 ≤ fourthAt (p i) (V i) w :=
  square_average (p i) (fun s => ⟪V i s,w⟫) (h.nonneg i) (h.mass i)

lemma energyAt_sq_le (h : Frame p V d L) (i : ι) :
    (energyAt (p i) (V i))^2 ≤ fourthEnergy (p i) (V i) :=
  square_average (p i) (fun s => ‖V i s‖) (h.nonneg i) (h.mass i)

lemma fourthAt_nonneg (h : Frame p V d L) (i : ι) (w : Vec k) :
    0 ≤ fourthAt (p i) (V i) w :=
  (sq_nonneg _).trans (varAt_sq_le h i w)

lemma fourthEnergy_nonneg (h : Frame p V d L) (i : ι) :
    0 ≤ fourthEnergy (p i) (V i) :=
  (sq_nonneg _).trans (energyAt_sq_le h i)

lemma fourthAt_le (h : Frame p V d L) (i : ι) (w : Vec k) :
    fourthAt (p i) (V i) w ≤ L * ‖w‖^2 * varAt (p i) (V i) w := by
  rw [fourthAt, varAt, mul_sum]
  refine sum_le_sum fun s _ => ?_
  have hV : ‖V i s‖^2 ≤ L :=
    (le_mul_of_one_le_left (sq_nonneg _) h.degree).trans (h.leverage i s)
  have hs : ⟪V i s,w⟫^2 ≤ L * ‖w‖^2 := calc
    _ ≤ (‖V i s‖ * ‖w‖)^2 := by
      rw [sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ ‖V i s‖ * ‖w‖)]
      exact abs_real_inner_le_norm _ _
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hV (sq_nonneg _)
  rw [mul_left_comm (L * ‖w‖^2)]
  apply mul_le_mul_of_nonneg_left _ (h.nonneg i s)
  convert mul_le_mul_of_nonneg_right hs (sq_nonneg ⟪V i s,w⟫) using 1
  ring

lemma fourthEnergy_le (h : Frame p V d L) (i : ι) :
    d * fourthEnergy (p i) (V i) ≤ L * energyAt (p i) (V i) := by
  rw [fourthEnergy, energyAt, mul_sum, mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [mul_left_comm d, mul_left_comm L]
  apply mul_le_mul_of_nonneg_left _ (h.nonneg i s)
  convert mul_le_mul_of_nonneg_right (h.leverage i s) (sq_nonneg ‖V i s‖) using 1
  ring

private lemma fourth_cross [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {a b : ℝ}
    (hx : Moments μ X a (3*a^2)) (hy : Moments μ Y b (3*b^2)) :
    Integrable (fun z => (X z)^2*(Y z)^2) μ ∧
      (∫ z, (X z)^2*(Y z)^2 ∂μ) ≤ 3*(a*b) := by
  have hX := hx.measurable
  have hY := hy.measurable
  have hi : MemLp (fun z => (X z)^2) 2 μ := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    simpa only [← pow_mul] using hx.int_pow (k := 4) (by decide) (by decide)
  have hj : MemLp (fun z => (Y z)^2) 2 μ := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    simpa only [← pow_mul] using hy.int_pow (k := 4) (by decide) (by decide)
  have ha : 0 ≤ a := hx.second ▸ integral_nonneg fun _ => sq_nonneg _
  have hb : 0 ≤ b := hy.second ▸ integral_nonneg fun _ => sq_nonneg _
  refine ⟨hi.integrable_mul hj, ?_⟩
  apply (scalar_cauchy hi hj (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)).trans
  simp only [← pow_mul, show (2:ℕ)*2 = 4 by decide]
  apply (mul_le_mul (Real.sqrt_le_sqrt hx.fourth) (Real.sqrt_le_sqrt hy.fourth)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3),
    Real.sqrt_sq ha, Real.sqrt_sq hb, mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num)]

lemma gaussian_block [IsProbabilityMeasure μ] (h : Frame p V d L) (i : ι) {Y : Ω → Vec k}
    (hm : Measurable Y)
    (hg : ∀ w, Moments μ (fun z => ⟪Y z,w⟫) (varAt (p i) (V i) w)
      (3*(varAt (p i) (V i) w)^2)) :
    Block μ Y (p i) (V i) := by
  let e : Fin k → Vec k := fun j => EuclideanSpace.single j 1
  have hi (j l : Fin k) := fourth_cross (hg (e j)) (hg (e l))
  have he (z) : ‖Y z‖^4 = ∑ j, ∑ l, ⟪Y z,e j⟫^2 * ⟪Y z,e l⟫^2 := by
    rw [← sum_mul_sum, ← sq, ← vec_norm_sq, ← pow_mul]
  refine ⟨hm, fun w => (hg w).mono (mul_le_mul_of_nonneg_left (varAt_sq_le h i w)
    (by norm_num)), ?_, ?_⟩
  · simp only [he]
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => (hi j l).1
  · apply le_trans _ (mul_le_mul_of_nonneg_left (energyAt_sq_le h i) (by norm_num : (0:ℝ) ≤ 3))
    simp only [he]
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun l _ => (hi j l).1),
      energyAt_eq_sum, sq, sum_mul_sum, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [integral_finsetSum _ (fun l _ => (hi j l).1), mul_sum]
    exact sum_le_sum fun l _ => (hi j l).2

end Score
end ReceiverTest
