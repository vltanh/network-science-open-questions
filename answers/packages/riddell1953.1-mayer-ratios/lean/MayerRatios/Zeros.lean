module

public import MayerRatios.ZerosError
public import MayerRatios.ShiftedFailure

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Zeros

namespace Zeros

lemma filteredFactors {F G : ℂ → ℂ} {k : ℕ} {w : Fin k → ℂ} (hG : Differentiable ℂ G)
    (hw : ∀ i, w i ≠ 0) (hf : ∀ z, F z = G z * ∏ i, (1+w i*z))
    {K : Set ℂ} {a : ℝ} (ha : a ≤ ((univ.filter (fun i => -(w i)⁻¹ ∈ K)).card : ℝ)) :
    zerosAtLeast F K a := by
  let S := univ.filter (fun i => -(w i)⁻¹ ∈ K)
  let e := (Fintype.equivFin (↥S)).symm
  let H := fun z => G z * (∏ i ∈ univ \ S, (1+w i*z)) * ∏ i ∈ S, w i
  have hd : Differentiable ℂ H := by unfold H; fun_prop
  refine ⟨Fintype.card S,by simpa using ha,fun i => -(w (e i))⁻¹,
    fun i => (mem_filter.mp (e i).property).2,H,hd,?_⟩
  intro z
  have ht (i : Fin k) : w i * (z - -(w i)⁻¹) = 1 + w i*z := by
    rw [sub_neg_eq_add,mul_add,mul_inv_cancel₀ (hw i),add_comm]
  have he : (∏ i ∈ S, (z - -(w i)⁻¹)) = ∏ i, (z - -(w (e i))⁻¹) :=
    (Finset.prod_coe_sort S (fun i => z - -(w i)⁻¹)).symm.trans
      (e.prod_comp (fun i => z - -(w i)⁻¹)).symm
  unfold H
  rw [← he,mul_assoc,← prod_mul_distrib]
  simp only [ht]
  rw [mul_assoc,Finset.prod_sdiff (subset_univ S),hf]

lemma scalar_test {d : ℕ} (hd : 0 < d) {g : Space d → ℝ} (hg : Repulsive g) (t : ℝ)
    {P : Set (Space d) → Prop}
    (hp : ∀ A : ℕ → Set (Space d), (∀ n, MeasurableSet (A n)) →
      (∀ n, 0 < volume.real (A n)) → folner A → ∀ᶠ n in atTop, P (A n)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : Set (Space d), MeasurableSet A → 0 < volume.real A →
      logPartition g A t / volume.real A < physicalPressure g t + δ → P A := by
  by_contra! h
  choose A ha hv hh hP using fun n : ℕ => h (1/((n:ℝ)+1)) (by positivity)
  have h₁ (n) : physicalPressure g t ≤ logPartition g (A n) t / volume.real (A n) := by
    have hb := (Shore.normalized_bounds hd hg ha hv t n).1
    exact sub_nonneg.mp (le_trans (mul_nonneg (by positivity) (div_nonneg
      (integral_nonneg fun _ => integral_nonneg fun _ => hg.nonneg _) (hv n).le)) hb)
  have h₂ := tendsto_one_div_add_atTop_nhds_zero_nat.const_add (physicalPressure g t)
  rw [add_zero] at h₂
  have h₃ := Shore.detect hd hg ha hv t
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ h₁ (fun n => (hh n).le))
  obtain ⟨n,hn⟩ := (hp A ha hv h₃).exists
  exact hP n hn

end Zeros

/-- One activity for any probe gas certifies a positive density of nonreal zeros. -/
theorem nonrealZeros {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {m : ℕ} (c : Fin m → ℝ) (h : hankel (fun n => moment f (n+1)) m c < 0) :
    ∃ K : Set ℂ, IsCompact K ∧ (∀ z ∈ K, z.im ≠ 0) ∧ ∃ a : ℝ, 0 < a ∧
      ∀ g : Space d → ℝ, Repulsive g → ∀ t : ℝ, ∃ δ : ℝ, 0 < δ ∧
        ∀ A : Set (Space d), MeasurableSet A → 0 < volume.real A →
          logPartition g A t / volume.real A < physicalPressure g t + δ →
          zerosAtLeast (gasSum f A) K (a * volume.real A) := by
  let a := -(hankel (fun n => moment f (n+1)) m c) / 4
  have ha : 0 < a := by unfold a; linarith only [h]
  obtain ⟨T,hT,hB⟩ := choose_size c ha
  obtain ⟨K,hK,hz,e,he,hk⟩ := count_score (R := (radius f)⁻¹) hT ha c
  refine ⟨K,hK,hz,e,he,?_⟩
  intro g hg t
  apply scalar_test hd hg t
  intro A hA hV hF
  have hl := signed_limit hf hA hV hF m c
  have hh : hankel (fun n => moment f (n+1)) m c < -(3*a) := by unfold a; linarith only [h]
  filter_upwards [hl.eventually (gt_mem_nhds hh)] with n hn
  have hv := hV n
  have hp := Shore.Translation.finite hv
  obtain ⟨hZ,h₀,hg'⟩ := entire_region hf (hA n) hp
  obtain ⟨k,w,G,hG,hG₀,hE,hw,hc,hg''⟩ := local_factors hZ h₀ hv hT hg'
  apply filteredFactors hG hw hE
  refine hk _ k w hc (reciprocal_bound hd hf (hA n) hp hw hE) ?_
  rw [score_sum]
  refine (local_score c _ _ hT hv (compare_rates hd hf (hA n) hv hT hG hG₀ hE hg'')).trans ?_
  have hu := (div_lt_iff₀ hv).mp hn
  linarith only [hu,hB _ hv]

end
end MayerRatios
