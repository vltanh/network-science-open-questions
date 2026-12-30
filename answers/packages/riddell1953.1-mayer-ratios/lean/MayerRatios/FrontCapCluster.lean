module

public import MayerRatios.FrontCapShift

@[expose] public section

namespace MayerRatios.Front.Cap

open Filter Topology Finset MeasureTheory Metric
open scoped Classical
noncomputable section

variable {c : ℕ → ℝ} {a u : ℝ}

variable {d : ℕ} {f : Space d → ℝ} {A : Set (Space d)}

lemma cluster_sign (hf : Repulsive f) (A : Set (Space d)) (n : ℕ) :
    (-1:ℝ)^n * clusterCoeff f A n = -|clusterCoeff f A n| := by
  cases n with
  | zero => simp [clusterCoeff]
  | succ n =>
    have hp : 0 ≤ (-1:ℝ)^n * clusterCoeff f A (n+1) := by
      rw [clusterCoeff, ← mul_div_assoc, ← integral_const_mul]
      refine div_nonneg (integral_nonneg fun Y => ?_) (by positivity)
      have h := Test.positive hf Test.unit_gate (fun i : Fin n => Y (some i) - Y none)
      rw [Test.constant, Fintype.card_fin] at h
      rw [mul_left_comm]
      exact mul_nonneg (Canon.inside_nonneg _ _) h
    have he := abs_of_nonneg hp
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at he
    rw [he, pow_succ]
    ring

lemma cluster_mass (hd : 0 < d) (hf : Repulsive f) (hA : MeasurableSet A)
    (hV : volume A ≠ ⊤) :
    Summable (fun n => |clusterCoeff f A n| * radius f^n) ∧
      ∑' n, |clusterCoeff f A n| * radius f^n ≤ (2 / mass f) * volume.real A := by
  obtain ⟨hs,hb⟩ := Finite.absoluteBulk hd hf
  have hr : 0 < radius f := inv_pos.mpr (mul_pos hf.pos (Real.exp_pos _))
  have he (n : ℕ) : |clusterCoeff f A n| * radius f^n ≤
      volume.real A * (|mayer f n| * radius f^n) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (volumeBound hf hA hV n) (by positivity)
  have ht := Summable.of_nonneg_of_le (fun n => by positivity) he (hs.mul_left _)
  refine ⟨ht, (ht.tsum_le_tsum he (hs.mul_left _)).trans ?_⟩
  rw [tsum_mul_left, mul_comm (2 / mass f)]
  exact mul_le_mul_of_nonneg_left hb measureReal_nonneg

lemma signed_sum (hf : Repulsive f) (ha : 0 ≤ a) (hu : 0 < u)
    (hs : Summable (fun n => |clusterCoeff f A n| * (a+u)^n)) {w : ℂ} (hw : ‖w‖ ≤ u) :
    HasSum (fun j => -((shifted (clusterCoeff f A) a j:ℂ)*(-w)^j))
      (clusterSum f A (-(a:ℂ)+w)) := by
  have ht := (shift_sum ha hu hs (w := -w) (by rwa [norm_neg])).neg
  convert ht using 1
  rw [← tsum_neg, clusterSum]
  refine tsum_congr fun n => ?_
  have he : ((-1:ℂ)^n * (clusterCoeff f A n:ℂ)) = -((|clusterCoeff f A n|:ℝ):ℂ) :=
    by exact_mod_cast cluster_sign hf A n
  rw [show -(a:ℂ)+w = -((a:ℂ)+ -w) by ring, neg_pow, ← mul_assoc, mul_comm (clusterCoeff f A n:ℂ),
    he, neg_mul]

/-- Delete the constant coefficient when normalizing at the new centre. -/
def signed (c : ℕ → ℝ) (a : ℝ) (j : ℕ) :=
  if j = 0 then 0 else -((-1:ℝ)^j * shifted c a j)

lemma signed_zero (c : ℕ → ℝ) (a : ℝ) : signed c a 0 = 0 := by simp [signed]

lemma signed_abs (ha : 0 ≤ a) {n : ℕ} (hn : n ≠ 0) :
    |signed c a n| = shifted c a n := by
  rw [signed, ite_eq_right hn, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (shifted_nonneg ha n)]

lemma difference_sum (hf : Repulsive f) (ha : 0 ≤ a) (hu : 0 < u)
    (hs : Summable (fun n => |clusterCoeff f A n| * (a+u)^n)) {w : ℂ} (hw : ‖w‖ ≤ u) :
    HasSum (fun j => (signed (clusterCoeff f A) a j:ℂ) * w^j)
      (clusterSum f A (-(a:ℂ)+w) - clusterSum f A (-(a:ℂ))) := by
  have ht := signed_sum hf ha hu hs hw
  have h₀ := (signed_sum hf ha hu hs (w := 0) (by simpa using hu.le)).tsum_eq
  rw [tsum_eq_single 0] at h₀
  · simp only [add_zero, pow_zero, mul_one] at h₀
    rw [← h₀]
    refine (ht.sub (hasSum_ite_eq 0 (-((shifted (clusterCoeff f A) a 0:ℂ))))).congr_fun ?_
    intro j
    by_cases hj : j = 0
    · simp [hj, signed_zero]
    rw [signed, ite_eq_right hj, ite_eq_right hj, sub_zero, neg_pow]
    push_cast
    ring
  exact fun n hn => by simp [zero_pow hn]

lemma on_disk (ha : 0 ≤ a) (he : a+u = radius f) {w : ℂ} (hw : ‖w‖ ≤ u) :
    ‖-(a:ℂ)+w‖ ≤ radius f := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg ha, ← he]
  exact add_le_add_right hw a

lemma centre_expansion (hd : 0 < d) (hf : Repulsive f) (hA : MeasurableSet A)
    (hV : volume A ≠ ⊤) (ha : 0 ≤ a) (hu : 0 < u) (he : a+u = radius f)
    {w : ℂ} (hw : ‖w‖ ≤ u) :
    let B := signed (clusterCoeff f A) a
    Summable (fun n => (B n:ℂ)*w^n) ∧
      Barrier.centred (gasSum f A) (-a) w = Complex.exp (∑' n, (B n:ℂ)*w^n) := by
  have hs := (cluster_mass hd hf hA hV).1
  rw [← he] at hs
  have hh := difference_sum hf ha hu hs hw
  refine ⟨hh.summable, ?_⟩
  have h₁ := (volumeExp hd hf hA hV _ (on_disk ha he hw)).2.2.1
  have h₂ : ‖-(a:ℂ)‖ ≤ radius f := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg ha, ← he]
    exact le_add_of_nonneg_right hu.le
  rw [Barrier.centred, Complex.ofReal_neg, h₁, (volumeExp hd hf hA hV _ h₂).2.2.1,
    hh.tsum_eq, Complex.exp_sub]

end
end MayerRatios.Front.Cap
