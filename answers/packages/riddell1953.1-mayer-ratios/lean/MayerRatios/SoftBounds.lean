module

public import MayerRatios.SoftBoundsAnalytic
public import MayerRatios.SoftBoundsMemory

@[expose] public section

namespace MayerRatios.Soft

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Slit Jacobi Bounds

variable {f : Space 1 → ℝ} {p : ℝ → ℝ} {s : ℂ} {r M b q : ℝ}

/-- The memory kernel along a new gap has a finite integral. -/
theorem corr_integrable (hf : Law f) (hp : State f p) (s : ℂ) (n : ℕ) :
    IntegrableOn (fun y : ℝ => Complex.exp (-s*y) * p y *
      (corr f s n (place f p y) - corr f s n (gap f))) (Set.Icc 0 6) := by
  exact term_int hf hp s (n+1)

/-- Equation `eq:memorybound`. Long gaps give a stronger bound on the difference. -/
theorem memory (hf : Law f) (hp : State f p) (hM : 1 ≤ M) (hs : ‖s‖ ≤ M)
    (hq : 0 < q) (hu : q ≤ 1) (h : short f ≤ q^2/(12*Real.exp (6*M))^2) (n : ℕ) :
    ‖corr f s n p‖ ≤ 12*Real.exp (6*M)*q^n ∧
    (Regular f p → ‖corr f s n p - corr f s n (gap f)‖ ≤ q^(n+1)) := by
  have he : 1 ≤ Real.exp (6*M) := Real.one_le_exp (by linarith only [hM])
  induction n generalizing p with
  | zero =>
    constructor
    · rw [value,pow_zero,mul_one]
      exact (total (fun _ hy => first_norm hf hp hs hy)).trans (by linarith only [he])
    intro hr
    rw [pow_one]
    exact (regular_difference hf hp hr (fun _ hy => initial_difference hp hs hy)).trans
      (initial_cost he hq hu h)
  | succ n ih =>
    let E := Real.exp (6*M)
    let A := 12*E*q^n
    have ha : 0 ≤ A := by unfold A E; positivity
    have hb (v : ℝ → ℝ) (hv : State f v) (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 6) :
        ‖Bounds.term f s (n+1) v y‖ ≤ (E * (A+A))*gap f y :=
      next_short hf hv hs ha (fun _ hw => (ih hw).1) hy
    have hk : E * (A+A) * short f ≤ q^(n+2)/2 :=
      short_cost n (Real.exp_pos _) hq h
    constructor
    · rw [value]
      have hl (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 6) (ht : 3 ≤ y) :
          ‖Bounds.term f s (n+1) p y‖ ≤ E*q^(n+1) :=
        next_long hf hp hs (pow_pos hq (n+1)).le (fun _ hw => (ih hw).2) hy ht
      refine (split_bound hf (by unfold E; positivity) (hb p hp) hl).trans ?_
      exact (add_le_add_left hk _).trans (combine_cost n he hq hu)
    intro hr
    refine (regular_difference hf hp hr (A := E*(A+A)+E*(A+A)) ?_).trans ?_
    · intro y hy
      rw [add_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hb p hp y hy) (hb _ (gap_state hf) y hy))
    rw [add_mul]
    linarith only [hk]

/-- Equation `eq:softlaw`. Each coefficient of the correction is entire. -/
theorem entire (hf : Law f) (hp : State f p) (n : ℕ) :
    Differentiable ℂ (fun s => corr f s n p) := by
  induction n generalizing p with
  | zero =>
    refine integrate_term hf hp 0 fun y _ => ?_
    simp only [Bounds.term]
    fun_prop
  | succ n ih =>
    refine integrate_term hf hp (n+1) fun y hy => ?_
    simp only [Bounds.term]
    exact Differentiable.mul (by fun_prop)
      ((ih (hp.next hf hy.1)).sub (ih (gap_state hf)))

lemma corr_real (hf : Law f) (hp : State f p) (r : ℝ) (n : ℕ) :
    (corr f r n p).im = 0 := by
  induction n generalizing p with
  | zero =>
    refine value_real hf hp fun y _ => ?_
    simp [Bounds.term,Complex.mul_im,Complex.exp_im]
  | succ n ih =>
    refine value_real hf hp fun y hy => ?_
    simp [Bounds.term,Complex.mul_im,Complex.exp_im,ih (hp.next hf hy.1),ih (gap_state hf)]

end
end MayerRatios.Soft
