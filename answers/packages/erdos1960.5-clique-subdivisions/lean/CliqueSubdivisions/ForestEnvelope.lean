module

public import CliqueSubdivisions.ForestMoment

/-! Convert bounds on the marked exponential moments into a finite
probability bound for the simultaneous size and surplus event. -/

@[expose] public section

namespace CliqueSubdivisions.Forest

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Real Simplicity

variable {n : ℕ} {w z C h : ℝ}

lemma mean_sizes (hz : Small z) (n : ℕ) :
    n*z^2/4 ≤ meanSize n z ∧ meanSurplus n z ≤ n*z^3/2 := by
  have hl : (1+z+z^2/2)*exp (-z) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
    have he := expo_lower hz.pos.le
    unfold expo at he
    linarith only [he]
  have he : 1/2 ≤ exp (-z) := by linarith only [add_one_le_exp (-z),hz.small]
  have he' : exp (-z) ≤ 1 := exp_le_one_iff.mpr (by linarith only [hz.pos])
  constructor
  · have h : z^2/4 ≤ 1 - (1+z)*exp (-z) := by
      linarith only [hl,mul_le_mul_of_nonneg_left he (sq_nonneg z)]
    unfold meanSize
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)]
  have h : z-2+(2+z)*exp (-z) ≤ z^3/2 := by
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 2-z by linarith only [hz.small]),
      mul_le_mul_of_nonneg_left he' (pow_nonneg hz.pos.le 3)]
  unfold meanSurplus
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)]

lemma near_raw (hz : Small z) {S : EdgeSet n} {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1/8)
    (hs : |(coreSize S:ℝ)-meanSize n z| ≤ η*n*z^2)
    (hu : |(coreSurplus S:ℝ)-meanSurplus n z| ≤ η*n*z^3) :
    nearProfile (coreSize S) (coreSurplus S) n z η := by
  refine ⟨?_,by simpa [coreSize] using card_le_univ (core (host S)),hη,hs,hu⟩
  have hs' : (n:ℝ)*z^2/8 ≤ coreSize S := by
    linarith only [(mean_sizes hz n).1,(abs_le.mp hs).1,
      mul_le_mul_of_nonneg_right hη' (show 0 ≤ n*z^2 by positivity)]
  have hu' : (coreSurplus S:ℝ) ≤ n*z^3 := by
    have hp := mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hz.pos.le 3)
    linarith only [(mean_sizes hz n).2,(abs_le.mp hu).2,
      mul_le_mul_of_nonneg_right hη' hp,hp]
  have hh : (coreSurplus S:ℝ) ≤ coreSize S := by
    linarith only [hs',hu',mul_le_mul_of_nonneg_right hz.small (show 0 ≤ n*z^2 by positivity),
      show 0 ≤ n*z^2 by positivity]
  exact_mod_cast hh

def inverse (n : ℕ) (z : ℝ) := (√(n*z^3))⁻¹

lemma inverse_pos (hn : 0 < n) (hz : Small z) : 0 < inverse n z := by
  have := hz.pos
  unfold inverse
  positivity

lemma inverse_sq (hn : 0 < n) (hz : Small z) : n*z^3*(inverse n z)^2 = 1 := by
  have := hz.pos
  rw [inverse,inv_pow,sq_sqrt (by positivity),mul_inv_cancel₀ (by positivity)]

lemma inverse_scales (hn : 0 < n) (hz : Small z) :
    inverse n z * n*z^2 = √(n*z) ∧ inverse n z * n*z^3 = √(n*z^3) := by
  have := hz.pos
  constructor
  · rw [inverse,show (n:ℝ)*z^3 = n*z*z^2 by ring,sqrt_mul (by positivity),sqrt_sq hz.pos.le]
    field_simp
    rw [sq_sqrt (by positivity)]
  rw [inverse]
  field_simp
  rw [sq_sqrt (by positivity)]

lemma inverse_small (hg : 1 ≤ n*z^3) : |inverse n z| ≤ 1 := by
  have hh : 1 ≤ √(n*z^3) := (le_sqrt zero_le_one (zero_le_one.trans hg)).mpr (by simpa using hg)
  rw [inverse,abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hh)),inv_le_one₀ (zero_lt_one.trans_le hh)]
  exact hh

lemma near_exp (hn : 0 < n) (hz : Small z) (hC : 0 < C)
    (ht : 2*C / √(n*z^3) ≤ 1/8) {S : EdgeSet n}
    (hp : exponent z (inverse n z) S ≤ C)
    (hm : exponent z (-inverse n z) S ≤ C) :
    nearProfile (coreSize S) (coreSurplus S) n z (2*C / √(n*z^3)) := by
  have hi := inverse_pos hn hz
  have hz' := hz.pos
  have hi' := inverse_scales hn hz
  have hdev : deviation n (size S) z ≤ C := by
    unfold exponent at hp hm
    linarith only [hp,hm]
  have h₀ : 0 ≤ deviation n (size S) z := by unfold deviation; positivity
  have hu : |(coreSurplus S:ℝ)-meanSurplus n z| ≤ C * √(n*z^3) := by
    unfold exponent at hp hm
    rw [← div_le_iff₀ (by positivity), div_eq_mul_inv,← show inverse n z = (√(n*z^3))⁻¹ from rfl,
      ← abs_of_pos hi, ← abs_mul]
    apply abs_le.mpr
    constructor <;> linarith only [hp,hm,h₀]
  rw [deviation,div_le_iff₀ (by positivity)] at hdev
  have hr : √(n*z^3) ≤ √(n*z) :=
    sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one hz.pos.le (by linarith only [hz.small]) (by norm_num)) (by positivity))
  have he : 2*(size S:ℝ) = 2*coreSize S+coreSurplus S := by exact_mod_cast profile_eq S
  refine near_raw hz (by positivity) ht ?_ ?_
  · rw [div_eq_mul_inv,← show inverse n z = (√(n*z^3))⁻¹ from rfl,mul_assoc,mul_assoc,
      ← mul_assoc (inverse n z),hi'.1]
    unfold meanEdges at hdev
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hdev,abs_le.mp hu,
      mul_le_mul_of_nonneg_left hr hC.le,he,mul_nonneg hC.le (sqrt_nonneg (n*z))]
  rw [div_eq_mul_inv,← show inverse n z = (√(n*z^3))⁻¹ from rfl,mul_assoc,mul_assoc,
    ← mul_assoc (inverse n z),hi'.2]
  linarith only [hu,abs_nonneg ((coreSurplus S:ℝ)-meanSurplus n z)]

lemma weight_pos (hw : 0 < w) (S : EdgeSet n) : 0 ≤ independent (w/(1+w)) S := by
  rw [independent_eq hw,normalizer]
  positivity

/-- A simultaneous concentration estimate for core size and surplus. -/
lemma finite_error_of_remote (hn : 0 < n) (hz : Small z) (hw : 0 < w) (hc : parameter z = n*w)
    (hg : 1 ≤ n*z^3) (hC : 0 < C) (ht : 2*C / √(n*z^3) ≤ 1/8)
    {r : ℝ} (hr : prob (independent (w/(1+w))) (fun S : EdgeSet n => ¬centered w z S) ≤ r) :
    prob (independent (w/(1+w))) (fun S : EdgeSet n =>
      ¬ nearProfile (coreSize S) (coreSurplus S) n z (2*C / √(n*z^3))) ≤
      r + exp (-C)*(momentCap*12 + momentCap*12) := by
  let i := inverse n z
  have hh : |i| ≤ 1 := inverse_small hg
  have hu : n*z^3*i^2 = 1 := inverse_sq hn hz
  have hp := aggregate_moment hz hn hw hc hg hh hu.le
  have hm := aggregate_moment hz hn hw hc hg (h := -i)
    (by rwa [abs_neg]) (by rw [neg_sq,hu])
  refine le_trans ?_ (add_le_add hr
    (mul_le_mul_of_nonneg_left (add_le_add hp hm) (exp_pos _).le))
  rw [prob,prob,← sum_add_distrib,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro S _
  have h₀ := weight_pos hw S
  by_cases ha : centered w z S
  · simp only [ha,not_true_eq_false,ite_false,zero_add,marked]
    split
    · rename_i he
      have hc' : C < exponent z i S ∨ C < exponent z (-i) S := by
        by_contra! hl
        exact he (near_exp hn hz hC ht hl.1 hl.2)
      have h₁ (t : ℝ) (hx : C < exponent z t S) :
          independent (w/(1+w)) S ≤
          exp (-C)*(independent (w/(1+w)) S*exp (exponent z t S)) := by
        rw [mul_left_comm,← exp_add]
        exact le_mul_of_one_le_right h₀ (one_le_exp (by linarith))
      rw [mul_add]
      rcases hc' with h'|h'
      · exact le_add_of_le_of_nonneg (h₁ i h') (by positivity)
      exact le_add_of_nonneg_of_le (by positivity) (h₁ (-i) h')
    positivity
  simp only [marked,ha,not_false_eq_true,ite_false,ite_true,add_zero,mul_zero]
  split
  · exact le_rfl
  exact h₀

lemma finite_error (hn : 0 < n) (hz : Small z) (hw : 0 < w) (hc : parameter z = n*w)
    (hg : 1 ≤ n*z^3) (hC : 0 < C) (ht : 2*C / √(n*z^3) ≤ 1/8) :
    prob (independent (w/(1+w))) (fun S : EdgeSet n =>
      ¬ nearProfile (coreSize S) (coreSurplus S) n z (2*C / √(n*z^3))) ≤
      remoteError n z + exp (-C)*(momentCap*12 + momentCap*12) := by
  exact finite_error_of_remote hn hz hw hc hg hC ht (remote_prob hz hn hw hc)

end

end CliqueSubdivisions.Forest
