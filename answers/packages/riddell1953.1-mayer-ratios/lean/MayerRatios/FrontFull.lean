module

public import MayerRatios.FrontFullPatch
public import MayerRatios.FrontCap

@[expose] public section

namespace MayerRatios.Front

open Filter Topology Finset MeasureTheory Metric
open scoped Classical
noncomputable section

namespace Full

variable {d : ℕ} {f : Space d → ℝ} {A B : Set (Space d)}

lemma inside_mono {ι : Type} [Fintype ι] (h : B ⊆ A) (x : ι → Space d) :
    inside B x ≤ inside A x := by
  refine prod_le_prod₀ (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) ?_
  intro i _
  by_cases hi : x i ∈ B
  · rw [Set.indicator_of_mem hi,Set.indicator_of_mem (h hi)]
  rw [Set.indicator_of_notMem hi]
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

lemma cluster_abs (hf : Repulsive f) (A : Set (Space d)) (n : ℕ) :
    |clusterCoeff f A (n+1)| = (-1:ℝ)^n * clusterCoeff f A (n+1) := by
  have he := Cap.cluster_sign hf A (n+1)
  rw [pow_succ] at he
  linarith only [he]

lemma cluster_mono (hf : Repulsive f) (ha : MeasurableSet A) (hv : volume A ≠ ⊤)
    (hb : MeasurableSet B) (h : B ⊆ A) (k : ℕ) :
    |clusterCoeff f B k| ≤ |clusterCoeff f A k| := by
  cases k with
  | zero => simp [clusterCoeff]
  | succ n =>
    rw [cluster_abs hf,cluster_abs hf,clusterCoeff,clusterCoeff,
      ← mul_div_assoc,← mul_div_assoc,← integral_const_mul,← integral_const_mul]
    refine div_le_div_of_nonneg_right (integral_mono
      ((Canon.cluster_int (Fin n) hf hb (measure_ne_top_of_subset h hv)).const_mul _)
      ((Canon.cluster_int (Fin n) hf ha hv).const_mul _) (fun Y => ?_)) (by positivity)
    have hp := Test.positive hf Test.unit_gate (fun i : Fin n => Y (some i) - Y none)
    rw [Test.constant,Fintype.card_fin] at hp
    simp only [mul_left_comm ((-1:ℝ)^n)]
    exact mul_le_mul_of_nonneg_right (inside_mono h Y) hp

lemma head_mono (hf : Repulsive f) (ha : MeasurableSet A) (hv : volume A ≠ ⊤)
    (hb : MeasurableSet B) (h : B ⊆ A) {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    headSum f B t N ≤ headSum f A t N :=
  sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (cluster_mono hf ha hv hb h k)
    (pow_nonneg ht k)

lemma zero_of_pos {Z : ℂ → ℂ} {K : Set ℂ} {u : ℝ} (hu : 0 < u)
    (hz : zerosAtLeast Z K u) : ∃ z ∈ K, Z z = 0 := by
  obtain ⟨k,hk,ζ,hζ,G,_,he⟩ := hz
  have hk' : 0 < k := by exact_mod_cast hu.trans_le hk
  let i : Fin k := ⟨0,hk'⟩
  refine ⟨ζ i,hζ i,?_⟩
  rw [he,prod_eq_zero (mem_univ i) (sub_self _),mul_zero]

lemma near_of_missing (hd : 0 < d) (hf : Repulsive f) {ε h : ℝ} (he : 0 < ε) (hh : 0 < h) :
    ∃ L : ℝ, 0 < L ∧ ∀ A : Set (Space d), MeasurableSet A → 0 < volume.real A →
      (centres A L h).Nonempty → ∃ z ∈ ball (-(radius f : ℂ)) ε, gasSum f A z = 0 := by
  obtain ⟨t,K,ht,_,hc⟩ := sectionTest hd hf he
  obtain ⟨L,hL,hg⟩ := growing hd hf ht hh
  refine ⟨L,hL,?_⟩
  rintro A ha hv ⟨x,hx⟩
  obtain ⟨N,hN⟩ := hg (K * volume.real A)
  obtain ⟨c,hc',hZ⟩ := hc N
  refine zero_of_pos (mul_pos hc' hv) (hZ A ha hv ((hN A ha x hx).trans ?_))
  exact head_mono hf ha (ENNReal.toReal_pos_iff.mp hv).2.ne
    (ha.inter measurableSet_closedBall) Set.inter_subset_left ((activityLaw hd hf).1.trans ht).le N

end Full

/-- A sufficiently full cube forces a zero near the first singularity. -/
theorem nearCube {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {ε : ℝ} (he : 0 < ε) :
    ∃ L h : ℝ, 0 < L ∧ 0 < h ∧
      ∀ A : Set (Space d), MeasurableSet A → 0 < volume.real A →
        (centres A L h).Nonempty →
        ∃ z ∈ Metric.ball (-(radius f : ℂ)) ε, gasSum f A z = 0 := by
  obtain ⟨L,hL,hz⟩ := Full.near_of_missing hd hf he zero_lt_one
  exact ⟨L,1,hL,zero_lt_one,hz⟩

end
end MayerRatios.Front
