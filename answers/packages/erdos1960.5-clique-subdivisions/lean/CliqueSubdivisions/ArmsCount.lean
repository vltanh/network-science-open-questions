module

public import CliqueSubdivisions.ArmsRoot

@[expose] public section

namespace CliqueSubdivisions.Arms

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Simplicity

variable {D k m n s u : ℕ}

lemma freq_change {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J) (v : I → Fin s)
    (j : Fin s) :
    (univ.filter fun i => v (e.symm i) = j).card = (univ.filter fun i => v i = j).card := by
  rw [← Fintype.card_subtype,← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquiv e.symm fun _ => Iff.rfl)

lemma word_volume {x : ListX s u} (ht : total x = u) (hm : 2*m = 2*s+u) :
    (∑ v : Word s m, bit (Meets v x)) = factor s m * product x := by
  let e := Fintype.equivFin (Slot m)
  let d (i : Fin s) := (x i).val + 2
  have hd : ∑ i, d i = Fintype.card (Slot m) := by
    simp only [d,sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
      Slot,Fintype.card_prod,Fintype.card_bool]
    change total x + _ = _
    omega
  calc
    _ = Histogram.classMass (Fintype.card (Slot m)) (fun _ => 1) d := by
      apply Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl (Fin s)))
      intro v
      have he : Histogram.counts ((Equiv.arrowCongr e (Equiv.refl (Fin s))) v) = d ↔
          Meets v x := by
        rw [funext_iff]
        unfold Meets
        exact forall_congr' fun i => by
          change (univ.filter fun j => v (e.symm j) = i).card = d i ↔ _
          rw [freq_change]
          rfl
      simp only [prod_const_one,bit,he]
    _ = _ := by
      rw [Histogram.class_formula _ _ _ hd]
      simp only [factor,Shuffle,Fintype.card_perm,product,coeff,one_pow,prod_div_distrib,
        prod_const_one,prod_const,card_univ,Fintype.card_fin,d]
      field_simp

lemma simple_volume {x : ListX s u} {v : Word s m} (ht : total x = u) (hv : Meets v x)
    (hf : Fit D v) (hm : 2*m = 2*s+u) (hs : 32 ≤ s) (hu : 160*(D+1)*u ≤ s) :
    factor s m * product x ≤ simpleCount m x * 16 := by
  have hsm : s ≤ m := by omega
  obtain ⟨a,ha,hsub⟩ := allocate x ht hm hsm
  have hc : cost x ≤ ((D:ℝ)+1)*u := by
    rw [← show (∑ i, ((x i).val:ℝ)) = (u:ℝ) by exact_mod_cast ht, mul_sum]
    apply sum_le_sum
    intro i _
    have hl := (hf.1 i).2
    rw [hv i] at hl
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show (x i).val + 3 ≤ D+1 by omega))
      (by positivity)
  have hl : 1/16 ≤ accept (pairs a) := by
    have he := allocated_loss ha hsub hs
    rw [slots_eq] at he
    have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hu' : 160*((D:ℝ)+1)*u ≤ m := by exact_mod_cast hu.trans hsm
    have hle : 10 * cost x / (2 * m) ≤ 1/16 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith [baseline_pos hsm hs]
  rw [simple_count ha,mul_assoc]
  exact le_mul_of_one_le_right (mul_pos (factor_pos s m) (product_pos x)).le (by linarith)

lemma mass_eq {I : Type} (H : Finset I) (E : I → Prop) :
    (∑ i ∈ H, bit (E i)) = mass H E := by
  unfold bit mass
  exact sum_boole E H

def badCount (D m : ℕ) (A : Finset (Fin n)) (x : ListX A.card u) :=
  ∑ w : Word A.card m, bit (Meets w x ∧ BadWord D A w)

lemma bad_shuffle (D : ℕ) (A : Finset (Fin n)) (x : ListX A.card u) (π : Shuffle m) :
    badCount D m A x =
      ∑ v : Word A.card m, bit (Meets v x ∧ BadWord D A (v ∘ π.symm)) := by
  symm
  apply Fintype.sum_equiv (Equiv.arrowCongr π (Equiv.refl (Fin A.card)))
  intro v
  have hh : Meets (v ∘ π.symm) x ↔ Meets v x := by
    unfold Meets
    exact forall_congr' fun j => by rw [show freq (v ∘ π.symm) j = freq v j from freq_change π v j]
  change _ = bit (Meets (v ∘ π.symm) x ∧ _)
  rw [hh]
  rfl

lemma bad_ratio (hD : 4 ≤ D) (hk : 65536*(D+1)^4 ≤ k) (hu : k^7 ≤ u)
    {A : Finset (Fin n)} {x : ListX A.card u} (ht : total x = u)
    (hm : 2*m = 2*A.card+u) (hs : 32 ≤ A.card) (hu' : 160*(D+1)*u ≤ A.card) :
    badCount D m A x ≤ simpleCount m x * (16*risk D k) := by
  by_cases h : ∃ w : Word A.card m, Meets w x ∧ BadWord D A w
  · obtain ⟨w,hw,hb⟩ := h
    have hf := fit_bad hb
    have hv (v : Word A.card m) (hv : Meets v x) : Fit D v := by
      have he : freq v = freq w := funext fun i => (hv i).trans (hw i).symm
      unfold Fit
      rw [he]
      exact hf
    have hc : 0 < (Fintype.card (Shuffle m):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    refine le_of_mul_le_mul_left ?_ hc
    calc
      _ = ∑ v : Word A.card m, ∑ π : Shuffle m,
          bit (Meets v x ∧ BadWord D A (v ∘ π.symm)) := by
        rw [sum_comm]
        simp_rw [← bad_shuffle]
        simp
      _ ≤ ∑ v : Word A.card m, bit (Meets v x) * (Fintype.card (Shuffle m) * risk D k) := by
        apply sum_le_sum
        intro v _
        by_cases h' : Meets v x
        · simp only [h',true_and,bit_yes,one_mul]
          rw [mass_eq]
          exact mass_badword hD hk hu A v (hv v h') hm
        simp [h',bit]
      _ ≤ _ := by
        rw [← sum_mul, word_volume ht hm]
        refine (mul_le_mul_of_nonneg_right (simple_volume ht hw hf hm hs hu')
          (mul_nonneg hc.le (risk_nonneg D k))).trans_eq ?_
        ring
  have he : badCount D m A x = 0 :=
    sum_eq_zero fun v _ => bit_no fun hv => h ⟨v,hv⟩
  rw [he]
  exact mul_nonneg (sum_nonneg fun _ _ => bit_nonneg _) (mul_nonneg (by norm_num) (risk_nonneg D k))

end

end CliqueSubdivisions.Arms
