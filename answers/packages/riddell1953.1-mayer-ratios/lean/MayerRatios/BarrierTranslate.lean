module

public import MayerRatios.BarrierLoss

@[expose] public section

namespace MayerRatios.Barrier

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open scoped ComplexConjugate

variable {F : ℂ → ℂ} {r C a : ℝ}

/-- Normalize a partition function at a positive real centre. -/
def centred (F : ℂ → ℂ) (a : ℝ) (z : ℂ) := F (a+z) / F a

lemma centred_products (ha : F a ≠ 0) (R : Removal (centred F a) r C)
    (S : Finset (Fin R.k)) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧
      ∀ z, F z = H z * ∏ i ∈ S, (z - ((a:ℂ) + -(R.w i)⁻¹)) := by
  let f := fun i z => 1+R.w i*(z-a)
  let H := fun z => F a * R.G (z-a) * (∏ i ∈ Finset.univ \ S, f i z) * ∏ i ∈ S, R.w i
  have hd : Differentiable ℂ H := by
    have hg := R.regular
    unfold H f
    fun_prop
  refine ⟨H,hd,fun z => ?_⟩
  have he := R.eqn (z-a)
  rw [centred,add_sub_cancel] at he
  have ht (i : Fin R.k) : R.w i * (z - ((a:ℂ) + -(R.w i)⁻¹)) = f i z := by
    have hi := (R.roots i).1
    unfold f
    field_simp
    ring
  unfold H
  rw [mul_assoc,← prod_mul_distrib]
  simp only [ht]
  rw [mul_assoc,Finset.prod_sdiff (subset_univ S)]
  rw [mul_assoc,← show centred F a (z-a) = R.G (z-a) * ∏ i, f i z from R.eqn (z-a)]
  rw [centred,add_sub_cancel]
  field_simp

lemma translated_zeros {K : Set ℂ} (ha : F a ≠ 0) (R : Removal (centred F a) r C)
    (S : Finset (Fin R.k)) {y : ℝ} (hS : y ≤ S.card)
    (hs : ∀ i ∈ S, (a:ℂ) + -(R.w i)⁻¹ ∈ K) :
    zerosAtLeast F K y := by
  let e := (Fintype.equivFin (↥S)).symm
  obtain ⟨H,hH,hf⟩ := centred_products ha R S
  refine ⟨Fintype.card S,by simpa using hS,fun i => (a:ℂ) + -(R.w (e i))⁻¹,
    fun i => hs _ (e i).property,H,hH,?_⟩
  intro z
  rw [hf]
  congr 1
  exact (Finset.prod_coe_sort S (fun i => z - ((a:ℂ) + -(R.w i)⁻¹))).symm.trans
    (e.prod_comp (fun i => z - ((a:ℂ) + -(R.w i)⁻¹))).symm

lemma conjugate_zeros {K : Set ℂ} {y : ℝ} (hf : ∀ z, F (conj z) = conj (F z))
    (hz : zerosAtLeast F {z | conj z ∈ K} y) :
    zerosAtLeast F K y := by
  obtain ⟨k,hk,ζ,hζ,G,hG,he⟩ := hz
  refine ⟨k,hk,fun i => conj (ζ i),hζ,conj ∘ G ∘ conj,
    fun z => differentiableAt_conj_conj_iff.mpr (hG _),?_⟩
  intro z
  have h := congrArg (conj : ℂ → ℂ) (he (conj z))
  simpa [hf,map_prod] using h

def upperSlice (a r δ : ℝ) := {z : ℂ | ‖z-a‖ ≤ r ∧ δ ≤ z.im}

lemma compact_slice (a r δ : ℝ) : IsCompact (upperSlice a r δ) := by
  simpa only [upperSlice,Metric.closedBall,dist_eq_norm,Set.inter_def,Set.mem_ofPred_eq] using
    (isCompact_closedBall (a:ℂ) r).inter_right
      (isClosed_le (continuous_const (y := δ)) Complex.continuous_im)

lemma slice_sector {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) (hr : r < ε*(a-r)) :
    ∀ z ∈ upperSlice a r δ, 0 < z.im ∧ z.im < ε*z.re := by
  rintro z ⟨hz,hi⟩
  have h₁ := (z-(a:ℂ)).abs_re_le_norm.trans hz
  rw [Complex.sub_re,Complex.ofReal_re] at h₁
  have h₂ : a-r ≤ z.re := by linarith [le_abs_self (z.re-a), (abs_le.mp h₁).1]
  have h₃ := (z-(a:ℂ)).abs_im_le_norm.trans hz
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at h₃
  exact ⟨hd.trans_le hi,((le_abs_self _).trans h₃).trans_lt
    (hr.trans_le (mul_le_mul_of_nonneg_left h₂ he.le))⟩

lemma half_count {δ : ℝ} (hf : ∀ z, F (conj z) = conj (F z)) (ha : F a ≠ 0)
    (R : Removal (centred F a) r C)
    (hgap : ∀ z : ℂ, ‖z‖ ≤ r → |z.im| < δ → F (a+z) ≠ 0) :
    zerosAtLeast F (upperSlice a r δ) (R.k/2) := by
  let p := fun i : Fin R.k => δ ≤ (-(R.w i)⁻¹).im
  have hh : R.k / (2:ℝ) ≤ (univ.filter p).card ∨
      R.k / (2:ℝ) ≤ (univ.filter (fun i => ¬ p i)).card := by
    have hh := card_filter_add_card_filter_not (s := univ) p
    rw [card_univ,Fintype.card_fin] at hh
    have h' := congrArg Nat.cast (α := ℕ) (β := ℝ) hh
    rw [Nat.cast_add] at h'
    by_cases hs : (R.k:ℝ)/2 ≤ (univ.filter p).card
    · exact .inl hs
    exact .inr (by linarith)
  rcases hh with hs | hs
  · apply translated_zeros ha R _ hs
    intro i hi
    have hu : δ ≤ (-(R.w i)⁻¹).im := (mem_filter.mp hi).2
    exact ⟨by simpa using (R.roots i).2, by simpa using hu⟩
  · apply conjugate_zeros hf
    apply translated_zeros ha R _ hs
    intro i hi
    have hu : ¬δ ≤ (-(R.w i)⁻¹).im := (mem_filter.mp hi).2
    have hv : δ ≤ -(-(R.w i)⁻¹).im := by
      by_contra! h
      have he := R.vanishes i
      have h0 := hgap _ (R.roots i).2 (abs_lt.mpr ⟨by linarith,lt_of_not_ge hu⟩)
      exact div_ne_zero h0 ha he
    change conj ((a:ℂ) + -(R.w i)⁻¹) ∈ upperSlice a r δ
    refine ⟨?_,?_⟩
    · have ht := (R.roots i).2
      rw [map_add,Complex.conj_ofReal,add_sub_cancel_left,Complex.norm_conj]
      exact ht
    · rw [Complex.conj_im,Complex.add_im,Complex.ofReal_im,zero_add]
      exact hv

end
end MayerRatios.Barrier
