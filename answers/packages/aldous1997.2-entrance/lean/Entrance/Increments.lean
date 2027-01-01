module

public import Entrance.FactorLimit

@[expose] public section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance

namespace ProfileLaw

open Driver

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Ω → ℝ → ℝ} {T : Ω → ℕ → ℝ} {c : ℕ → ℝ} {n : ℕ} {h κ : ℝ}

def difference (x : ℝ → ℝ) (h : ℝ) (j : ℕ) :=
  x ((j:ℝ)*h+h) - x ((j:ℝ)*h)

def wave (a : Fin n → ℝ) (h : ℝ) (x : ℝ → ℝ) :=
  Complex.exp (∑ j, (a j:ℂ)*difference x h j*Complex.I)

theorem wave_continuous (a : Fin n → ℝ) (h : ℝ) : Continuous (wave a h) := by
  unfold wave difference
  fun_prop

theorem wave_measurable (a : Fin n → ℝ) (h : ℝ) : Measurable (wave a h) := by
  unfold wave difference
  fun_prop

theorem wave_norm (a : Fin n → ℝ) (h : ℝ) (x : ℝ → ℝ) : ‖wave a h x‖ = 1 := by
  simp [wave, Complex.norm_exp]

theorem wave_add (a : Fin n → ℝ) (h : ℝ) (x y : ℝ → ℝ) :
    wave a h (fun w => x w + y w) = wave a h x * wave a h y := by
  unfold wave
  rw [← Complex.exp_add, ← sum_add_distrib]
  refine congrArg Complex.exp (sum_congr rfl fun i _ => ?_)
  unfold difference
  push_cast
  ring

theorem wave_sum (a : Fin n → ℝ) (h : ℝ) (I : Finset ℕ) (x : ℕ → ℝ → ℝ) :
    wave a h (fun w => ∑ i ∈ I, x i w) = ∏ i ∈ I, wave a h (x i) := by
  induction I using Finset.induction_on with
  | empty => simp [wave, difference]
  | @insert i I hi ih => simp_rw [sum_insert hi, prod_insert hi, wave_add, ih]

theorem wave_linear (a : Fin n → ℝ) (h τ : ℝ) :
    wave a h (fun w => -τ*w) = Complex.exp (gain a h * (-τ:ℝ)) := by
  rw [wave, gain, sum_mul]
  refine congrArg Complex.exp (sum_congr rfl fun i _ => ?_)
  unfold difference
  push_cast
  ring

def quadratic (κ : ℝ) (b : ℝ → ℝ) (w : ℝ) :=
  -Real.sqrt κ * b w + κ*w^2/2

def pulse (a : Fin n → ℝ) (h d t : ℝ) := wave a h (fun w => -tick d t w)

theorem pulse_measurable (a : Fin n → ℝ) (h d : ℝ) : Measurable (pulse a h d) :=
  (wave_measurable a h).comp
    (Measurable.of_eval fun _ => (measurable_tick _ _).neg)

theorem wave_height (a : Fin n → ℝ) (h τ κ : ℝ) (m : ℕ) (c : ℕ → ℝ)
    (b : ℝ → ℝ) (t : ℕ → ℝ) :
    wave a h (height id (jumpPrefix c (fun _ => t) m) τ κ b) =
      Complex.exp (gain a h * (-τ:ℝ)) * (wave a h (quadratic κ b) *
        ∏ i ∈ range m, pulse a h (c i) (t i)) := by
  have he : height id (jumpPrefix c (fun _ => t) m) τ κ b =
      fun w => -τ*w + (quadratic κ b w + ∑ i ∈ range m, -tick (c i) (t i) w) := by
    funext w
    simp only [quadratic, height, id, jumpPrefix, sum_neg_distrib, tick]
    ring
  rw [he, wave_add, wave_linear, wave_add, wave_sum]
  rfl

def inCell (t h : ℝ) (j : ℕ) := (j:ℝ)*h < t ∧ t ≤ (j:ℝ)*h+h

theorem unique_cell (hh : 0 ≤ h) {i j : ℕ} {t : ℝ} (hi : inCell t h i) (hj : inCell t h j) :
    i = j := by
  have hnot {l r : ℕ} (hl : inCell t h l) (hr : inCell t h r) : ¬l<r := by
    intro he
    have hn : (l:ℝ)+1 ≤ (r:ℝ) := by exact_mod_cast he
    linarith [mul_le_mul_of_nonneg_right hn hh, hl.2, hr.1]
  exact le_antisymm (le_of_not_gt (hnot hj hi)) (le_of_not_gt (hnot hi hj))

theorem sparse_exp (hh : 0 ≤ h) (t : ℝ) (f : Fin n → ℂ) :
    Complex.exp (∑ j : Fin n, if inCell t h j then f j else 0) =
      1 + ∑ j : Fin n, if inCell t h j then Complex.exp (f j)-1 else 0 := by
  by_cases hx : ∃ j : Fin n, inCell t h j
  · obtain ⟨j, hj⟩ := hx
    have hnot (i : Fin n) (hi : i ≠ j) : ¬inCell t h i :=
      fun he => hi (Fin.ext (unique_cell hh he hj))
    rw [sum_eq_single_of_mem j (mem_univ _) (fun i _ hi => ite_eq_right (hnot i hi)),
      sum_eq_single_of_mem j (mem_univ _) (fun i _ hi => ite_eq_right (hnot i hi)),
      ite_eq_left hj, ite_eq_left hj]
    ring
  · push Not at hx
    simp [hx]

theorem pulse_formula (a : Fin n → ℝ) (hh : 0 ≤ h) (d t : ℝ) :
    pulse a h d t = Complex.exp (gain a h * (d:ℂ)^2) *
      (1 + ∑ j : Fin n, if inCell t h j then Complex.exp (-(a j:ℂ)*d*Complex.I)-1 else 0) := by
  have he : (∑ j, (a j:ℂ)*difference (fun w => -tick d t w) h j*Complex.I) =
      gain a h * (d:ℂ)^2 +
        ∑ j : Fin n, if inCell t h j then -(a j:ℂ)*d*Complex.I else 0 := by
    rw [gain, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [difference, inCell, neg_sub_neg]
    rw [← neg_sub, tick_step _ _ _ hh]
    by_cases hcase : (j.val:ℝ)*h < t ∧ t ≤ (j.val:ℝ)*h+h <;>
      simp only [hcase, and_self, ↓reduceIte] <;> push_cast <;> ring
  rw [pulse, wave, he, Complex.exp_add, sparse_exp hh]

theorem pulse_integral (H : DriverLaw μ B T c) (a : Fin n → ℝ)
    (hh : 0 ≤ h) {i : ℕ} (hc : 0 ≤ c i) :
    (∫ ω, pulse a h (c i) (T ω i) ∂μ) = factor a h (c i) := by
  rcases hc.eq_or_lt with hz | hp
  · simp [← hz, pulse, wave, difference, tick, factor_zero]
  let E (j : Fin n) := {ω | inCell (T ω i) h j}
  let C (j : Fin n) := Complex.exp (-(a j:ℂ)*c i*Complex.I) - 1
  have hm (j : Fin n) : MeasurableSet (E j) :=
    (measurableSet_lt measurable_const H.measurableT.eval).inter
      (measurableSet_le H.measurableT.eval measurable_const)
  have hi (j : Fin n) : Integrable ((E j).indicator (fun _ => C j)) μ :=
    (integrable_const _).indicator (hm j)
  have hi' : Integrable (fun ω => ∑ j, (E j).indicator (fun _ => C j) ω) μ :=
    integrable_finsetSum _ fun j _ => hi j
  have he : (fun ω => pulse a h (c i) (T ω i)) = fun ω =>
      Complex.exp (gain a h * (c i:ℂ)^2) *
        (1 + ∑ j, (E j).indicator (fun _ => C j) ω) := by
    funext ω
    rw [pulse_formula a hh]
    rfl
  rw [he, integral_const_mul, integral_add (integrable_const _) hi',
    integral_finsetSum _ (fun j _ => hi j), integral_const, probReal_univ, one_smul, factor]
  refine congrArg (_ * ·) (congrArg (1 + ·) (sum_congr rfl fun j _ => ?_))
  rw [integral_indicator_const _ (hm j), Complex.real_smul]
  have he' : μ.real (E j) = cell (c i) ((j.val:ℝ)*h) h :=
    cell_prob H hp (by positivity) hh
  rw [he']

theorem pulse_product (H : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i)
    (a : Fin n → ℝ) (hh : 0 ≤ h) (m : ℕ) :
    (∫ ω, ∏ i ∈ range m, pulse a h (c i) (T ω i) ∂μ) =
      ∏ i ∈ range m, factor a h (c i) := by
  have hi := H.clocks.precomp (Fin.val_injective (n := m))
  have he := hi.integral_fun_prod_comp (fun _ => H.measurableT.eval.aemeasurable)
    (fun i => (pulse_measurable a h (c i)).aestronglyMeasurable)
  simp_rw [← Fin.prod_univ_eq_prod_range (fun i => factor a h (c i)) m]
  refine Eq.trans ?_ (he.trans (prod_congr rfl fun i _ => pulse_integral H a hh (hc i)))
  exact integral_congr_ae (Eventually.of_forall fun ω =>
    (Fin.prod_univ_eq_prod_range (fun i => pulse a h (c i) (T ω i)) m).symm)

end ProfileLaw

end Entrance
