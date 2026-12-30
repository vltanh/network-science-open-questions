module

public import MayerRatios.FrontDonateWeight
public import MayerRatios.FrontAttach

@[expose] public section

namespace MayerRatios.Front

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d n m : ℕ} {f a b v : Space d → ℝ} {M s t : ℝ} {A B : Set (Space d)}

namespace Donation

lemma identical (hf : Repulsive f) (b v : Space d → ℝ) (x : Space d) (k : ℕ) (i j : Fin n) :
    (∫ Y, body f b x k (mark v b i) Y) = ∫ Y, body f b x k (mark v b j) Y := by
  let e := Equiv.swap i j
  have he : e i = j := Equiv.swap_apply_left _ _
  refine Canon.relabel e _ _ fun X Y hY => ?_
  have hy : Y ∘ e = X := funext hY
  have hk : pinnedK f x Y = pinnedK f x X := by rw [← hy,permuteK hf]
  have hc : contact f b Y = contact f b X :=
    (Fintype.sum_equiv e _ _ (fun a => congrArg (effect f b) (hY a).symm)).symm
  rw [body,body,hk,hc]
  congr 2
  refine (Fintype.prod_equiv e _ _ fun a => ?_).symm
  simp only [hY,mark,← he,e.injective.eq_iff]

lemma first (hf : Repulsive f) (a b : Space d → ℝ) (x : Space d) (n k : ℕ) (t : ℝ) :
    slope f a b x (n+1) k t =
      (∫ Y, body f b x k (mark (mix a b t) b (0 : Fin (n+1))) Y) / n.factorial := by
  have he := identical hf b (mix a b t) x k (n:=n+1)
  rw [slope,sum_congr rfl (fun i _ => he i 0), sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fin,Nat.factorial_succ,Nat.cast_mul]
  field_simp

def extra (f b : Space d → ℝ) (Y : Fin n → Space d) (y : Space d) :=
  (∑ i, f (Y i-y)) * b y

lemma extra_nn (hf : Repulsive f) (hb : mild b) (Y : Fin n → Space d) (y : Space d) :
    0 ≤ extra f b Y y :=
  mul_nonneg (sum_nonneg fun _ _ => hf.nonneg _) (hb.nn _)

lemma extra_total (hf : Repulsive f) (hb : mild b) (Y : Fin n → Space d) :
    Integrable (extra f b Y) ∧ (∫ y, extra f b Y y) = contact f b Y := by
  have hi (i : Fin n) (_ : i ∈ univ) := effect_int hf hb (Y i)
  unfold extra
  simp only [sum_mul]
  exact ⟨integrable_finsetSum _ hi,integral_finsetSum _ hi⟩

lemma lower_point (hf : Repulsive f) (hb : mild b) (hv : mild v)
    (x y : Space d) (Y : Fin n → Space d) (k : ℕ) :
    body f b x k (fun _ => v) Y * extra f b Y y ≤
      body f b x k (mark v b (0 : Fin (n+1))) (Fin.cons y Y) := by
  have hu := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (hf.nonneg (x-y))) (k_nonneg hf x Y)).trans (attach hf x y Y)
  have hv' := mul_nonneg (hb.nn y) (prod_nonneg (s := univ) fun i _ => hv.nn (Y i))
  have hq : contact f b Y ≤ contact f b (Fin.cons y Y : Fin (n+1) → Space d) := by
    simp [contact,Fin.sum_univ_succ,(effect_mild hf hb).nn]
  rw [body,body,Fin.prod_univ_succ]
  simp only [mark,ite_true,Fin.cons_zero,Fin.cons_succ,
    Ne.symm (Fin.succ_ne_zero _),ite_false,extra]
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_right hu hv')
    (pow_le_pow_left₀ (contact_nn hf hb Y) hq k)
    (pow_nonneg (contact_nn hf hb Y) k) (mul_nonneg (k_nonneg hf x _) hv'))
  exact le_of_eq (by ring)

lemma lower_integral (hf : Repulsive f) (hb : mild b) (hv : mild v)
    (x : Space d) (n k : ℕ) :
    (∫ Y : Fin n → Space d, body f b x (k+1) (fun _ => v) Y) ≤
      ∫ Y, body f b x k (mark v b (0 : Fin (n+1))) Y := by
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => Space d) 0).symm
  have hi := he.integrable_comp_of_integrable (body_int hf hb (mark_mild hv hb 0) x k)
  rw [← he.integral_comp']
  refine le_trans ?_ (integral_prod_symm _ hi).ge
  refine integral_mono_ae (body_int hf hb (fun _ => hv) x (k+1)) hi.integral_prod_right ?_
  filter_upwards [hi.prod_left_ae] with Y hY
  have h : body f b x (k+1) (fun _ => v) Y =
      ∫ y, body f b x k (fun _ => v) Y * extra f b Y y := by
    rw [integral_const_mul,(extra_total hf hb Y).2,body,body,pow_succ,mul_assoc]
    ring
  rw [h]
  refine integral_mono ((extra_total hf hb Y).1.const_mul _) hY fun y => ?_
  simp only [Function.comp_apply,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
    Equiv.coe_fn_mk,Fin.insertNth_zero']
  exact lower_point hf hb hv x y Y k

lemma slope_lower (hf : Repulsive f) (ha : mild a) (hb : mild b) (x : Space d) (n k : ℕ)
    (ht : 0 ≤ t) :
    level f b x n (k+1) (mix a b t) ≤ slope f a b x (n+1) k t := by
  rw [first hf]
  exact div_le_div_of_nonneg_right (lower_integral hf hb (mix_mild ha hb ht) x n k)
    (by positivity)

end Donation

end
end MayerRatios.Front
