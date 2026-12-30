module

public import MayerRatios.Defs

@[expose] public section

namespace MayerRatios.Zeros

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {m : ℕ}

def score (c : Fin m → ℝ) (w : ℂ) :=
  ∑ i, ∑ j, c i * c j * (w^(i.val+j.val+2)).re

lemma continuous_score (c : Fin m → ℝ) : Continuous (score c) := by
  unfold score
  fun_prop

lemma real_score (c : Fin m → ℝ) (w : ℂ) (hw : w.im = 0) : 0 ≤ score c w := by
  have he : w = (w.re : ℂ) := Complex.ext rfl hw
  rw [he]
  suffices score c (w.re:ℂ) = (∑ i, c i * w.re ^ (i.val+1))^2 by
    rw [this]
    exact sq_nonneg _
  rw [score,sq,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← Complex.ofReal_pow,Complex.ofReal_re,mul_mul_mul_comm,
    ← pow_add,show i.val+1+(j.val+1) = i.val+j.val+2 by omega]

lemma negative_set (c : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ K : Set ℂ, IsCompact K ∧ (∀ z ∈ K, z.im ≠ 0) ∧ ∃ B : ℝ, 0 < B ∧
      ∀ w : ℂ, ‖w‖ ≤ R → -ε - (if -w⁻¹ ∈ K then B else 0) ≤ score c w := by
  let D := Metric.closedBall (0:ℂ) R
  let A := D ∩ {w | score c w ≤ -ε}
  have hs : IsCompact D := isCompact_closedBall _ _
  have ha : IsCompact A := hs.inter_right (isClosed_le (continuous_score _) continuous_const)
  have hn {w : ℂ} (hw : w ∈ A) : w.im ≠ 0 := by
    intro he
    exact (real_score c w he).not_gt (hw.2.trans_lt (neg_neg_of_pos hε))
  have hp {w : ℂ} (hw : w ∈ A) : w ≠ 0 := fun h => hn hw (by rw [h]; rfl)
  let K := (fun w => -w⁻¹) '' A
  have hc : IsCompact K := ha.image_of_continuousOn
    (continuousOn_id.inv₀ (fun _ hw => hp hw)).neg
  have hz (z : ℂ) (h : z ∈ K) : z.im ≠ 0 := by
    obtain ⟨w,hw,rfl⟩ := h
    simp only [Complex.neg_im,Complex.inv_im,neg_div,neg_neg]
    exact div_ne_zero (hn hw) (Complex.normSq_pos.mpr (hp hw)).ne'
  obtain ⟨B,hB⟩ := (hs.image (continuous_score c)).bddBelow
  refine ⟨K,hc,hz,|B|+1,by positivity,fun w hw => ?_⟩
  have hw' : w ∈ D := by simpa [D,Metric.mem_closedBall] using hw
  have hb : B ≤ score c w := hB (Set.mem_image_of_mem _ hw')
  split
  · linarith [neg_le_abs B]
  next h =>
    rw [sub_zero]
    exact le_of_not_ge fun he => h ⟨w,⟨hw',he⟩,rfl⟩

lemma count_score {T a R : ℝ} (hT : 1 ≤ T) (ha : 0 < a) (c : Fin m → ℝ) :
    ∃ K : Set ℂ, IsCompact K ∧ (∀ z ∈ K, z.im ≠ 0) ∧ ∃ e : ℝ, 0 < e ∧
      ∀ V : ℝ, ∀ k : ℕ, ∀ w : Fin k → ℂ,
        (k:ℝ) * Real.log 2 ≤ 6 * V * T → (∀ i, ‖w i‖ ≤ R) →
        (∑ i, score c (w i)) ≤ -(2*a*V) →
        e * V ≤ ((univ.filter (fun i => -(w i)⁻¹ ∈ K)).card : ℝ) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : 0 < T := by linarith
  let ε := a * Real.log 2 / (6*T)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨K,hK,hz,B,hB,h⟩ := negative_set c he R
  refine ⟨K,hK,hz,a/B,by positivity,fun V k w hk hw hs => ?_⟩
  have hf : (k:ℝ)*ε ≤ a * V := by
    rw [show ε = a * Real.log 2 / (6*T) from rfl, ← mul_div_assoc,
      div_le_iff₀ (by positivity : 0 < 6*T)]
    nlinarith only [mul_le_mul_of_nonneg_left hk ha.le]
  have hg := (sum_le_sum (s := univ) (fun i _ => h (w i) (hw i))).trans hs
  simp only [sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hg
  rw [div_mul_eq_mul_div,div_le_iff₀ hB]
  linarith only [hg,hf]

def rates {k : ℕ} (w : Fin k → ℂ) (n : ℕ) := ∑ i, (w i ^ (n+2)).re

lemma score_sum {k : ℕ} (c : Fin m → ℝ) (w : Fin k → ℂ) :
    (∑ i, score c (w i)) = hankel (rates w) m c := by
  unfold score hankel rates
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]

def budget (c : Fin m → ℝ) :=
  ∑ i, ∑ j, |c i * c j| * (12 * ((i.val+j.val:ℕ)+2:ℝ))

lemma local_score (c : Fin m → ℝ) (u v : ℕ → ℝ) {V T : ℝ}
    (hT : 1 ≤ T) (hV : 0 < V)
    (he : ∀ n, |u n - v n| ≤ 12 * (n+2:ℝ) * V / T^(n+1)) :
    hankel u m c ≤ hankel v m c + budget c * V / T := by
  simp only [hankel,budget,sum_mul,sum_div,←sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  let n := i.val+j.val
  have ht : 0 < T := by linarith
  have h₁ : T ≤ T^(n+1) := le_self_pow₀ hT (by omega)
  have h₂ : |u n - v n| ≤ 12 * (n+2:ℝ) * V / T :=
    (he _).trans (div_le_div_of_nonneg_left (by positivity) ht h₁)
  rw [← sub_le_iff_le_add',← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)).trans_eq (by unfold n; ring)

lemma choose_size (c : Fin m → ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ V : ℝ, 0 < V → budget c * V / T ≤ a * V := by
  obtain ⟨T,hT⟩ := exists_gt (max 1 (budget c / a))
  have ht := (le_max_left _ _).trans hT.le
  have hh := (div_le_iff₀ ha).mp ((le_max_right _ _).trans hT.le)
  refine ⟨T,ht,fun V hv => (div_le_iff₀ (by linarith : 0 < T)).mpr ?_⟩
  exact (mul_le_mul_of_nonneg_right hh hv.le).trans_eq (by ring)

end
end MayerRatios.Zeros
