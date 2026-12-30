module

public import MayerRatios.Upward
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

namespace MayerRatios.ShiftRoot

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f : Space d → ℝ}

def rod (n : ℕ) := (n+1:ℝ)^n / (2^n * n.factorial)

lemma rod_pos (n : ℕ) : 0 < rod n := by unfold rod; positivity

lemma rod_step (n : ℕ) : rod (n+1) / rod n =
    (1+1/(n+1:ℝ))^(n+1) / 2 := by
  rw [rod,rod,Nat.factorial_succ]
  push_cast
  rw [show 1 + 1 / (n+1:ℝ) = (n+1+1:ℝ)/(n+1) by field_simp,div_pow,pow_succ (2:ℝ),
    pow_succ (n+1:ℝ)]
  field_simp

lemma rod_limit : Tendsto (fun n => rod (n+1) / rod n) atTop (𝓝 (Real.exp 1 / 2)) := by
  simp_rw [rod_step]
  simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one]
    using ((Real.tendsto_one_add_div_pow_exp 1).comp (tendsto_add_atTop_nat 1)).div_const 2

lemma min_growth (hd : 0 < d) (hf : Repulsive f) (hl : ∀ n, rod n ≤ rooted f n) :
    Real.exp 1 / 2 ≤ growth f := by
  by_contra! h
  obtain ⟨r,hr₁,hr₂⟩ := exists_between h
  have hp : 0 < growth f := Real.exp_pos _
  have hr := hp.trans hr₁
  let b := fun n => rod n / r^n
  have hsum : Summable b := by
    refine Summable.of_nonneg_of_le (g := b) (fun n => div_nonneg (rod_pos n).le (pow_pos hr n).le)
      (f := fun n => (growth f/r)^n) (fun n => ?_)
      (summable_geometric_of_lt_one (by positivity) ((div_lt_one hr).mpr hr₁))
    unfold b
    rw [div_pow]
    exact div_le_div_of_nonneg_right ((hl n).trans ((growthBounds hd hf).2.2.1 n).2)
      (by positivity)
  refine not_summable_of_ratio_test_tendsto_gt_one ((one_lt_div hr).mpr hr₂) ?_ hsum
  refine (rod_limit.div_const r).congr fun n => ?_
  have hb (k : ℕ) : 0 ≤ b k := div_nonneg (rod_pos k).le (by positivity)
  rw [Real.norm_of_nonneg (hb _),Real.norm_of_nonneg (hb _)]
  unfold b
  rw [pow_succ]
  have := rod_pos n
  field_simp

lemma rod_rate (he : ∀ n, rooted f n = rod n) : growth f ≤ Real.exp 1 / 2 := by
  have hr : 0 < Real.exp 1 / 2 := by positivity
  have hstep (n : ℕ) : rod (n+1) / rod n ≤ Real.exp 1 / 2 := by
    rw [rod_step,div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)]
    have h : 1 + 1/(n+1:ℝ) ≤ Real.exp (1/(n+1:ℝ)) := by
      rw [add_comm]
      exact Real.add_one_le_exp _
    refine (pow_le_pow_left₀ (by positivity) h (n+1)).trans_eq ?_
    rw [← Real.exp_natCast_mul,Nat.cast_add,Nat.cast_one,mul_one_div,div_self (by positivity)]
  have hle (n : ℕ) : rooted f n ≤ (Real.exp 1 / 2)^n := by
    rw [he]
    induction n with
    | zero => simp [rod]
    | succ n ih =>
      rw [pow_succ']
      exact ((div_le_iff₀ (rod_pos n)).mp (hstep n)).trans (mul_le_mul_of_nonneg_left ih hr.le)
  rw [growth,← Real.le_log_iff_exp_le hr]
  apply csSup_le
  · exact ⟨_,1,by decide,rfl⟩
  rintro x ⟨n,hn,rfl⟩
  have h := Real.log_le_log (show 0 < rooted f n by rw [he]; exact rod_pos _) (hle n)
  rw [Real.log_pow,mul_comm] at h
  exact (div_le_iff₀ (by positivity)).mpr h


/-- Hard exclusion on the line at separation strictly less than a. -/
def rods (a : ℝ) (x : Space 1) : ℝ := if |x 0| < a then 1 else 0

lemma rods_law {a : ℝ} (ha : 0 < a) : Repulsive (rods a) ∧ mass (rods a) = 2*a := by
  let s := Set.Ioo (-a) a
  have hs : MeasurableSet s := measurableSet_Ioo
  have he := measurePreserving_piUnique (fun _ : Fin 1 => (volume : Measure ℝ))
  have hm : (fun x : Space 1 => x 0) = ⇑(MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)) := rfl
  have h : rods a = s.indicator (fun _ => (1:ℝ)) ∘
      ⇑(MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)) := by
    rw [← hm]
    funext x
    simp [s,Set.indicator,rods,abs_lt]
  have hi : Integrable (s.indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff hs).mpr (integrableOn_const (by simp [s,Real.volume_Ioo]))
  have a₁ : mass (rods a) = 2*a := by
    rw [mass,h]
    erw [he.integral_comp' (s.indicator (fun _ => (1:ℝ)))]
    rw [integral_indicator hs,setIntegral_const]
    simp only [s,measureReal_def,smul_eq_mul,Real.volume_Ioo,ENNReal.toReal_ofReal (by linarith : 0 ≤ a- -a)]
    ring
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,a₁⟩
  · rw [h]
    exact (measurable_const.indicator hs).comp he.measurable
  · rw [h]
    exact he.integrable_comp_of_integrable hi
  · intro x; unfold rods; split <;> norm_num
  · intro x; unfold rods; split <;> norm_num
  · intro x; simp [rods]
  · change 0 < mass (rods a)
    rw [a₁]; positivity

lemma rods_clique {a : ℝ} (u v w : Space 1) (hu : u 0 < w 0) (hv : v 0 < w 0)
    (hu' : 0 < rods a (u-w)) (hv' : 0 < rods a (v-w)) : rods a (u-v) = 1 := by
  simp only [rods,Pi.sub_apply] at *
  split at hu' <;> try exact absurd hu' (lt_irrefl _)
  split at hv' <;> try exact absurd hv' (lt_irrefl _)
  apply ite_eq_left
  rw [abs_lt] at *
  constructor <;> linarith

end
end MayerRatios.ShiftRoot
