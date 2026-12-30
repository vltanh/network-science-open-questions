module

public import MayerRatios.FrontMark

@[expose] public section

namespace MayerRatios.Front

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d n m : ℕ} {f a b v : Space d → ℝ} {M s t : ℝ} {A B : Set (Space d)}

open Shore

lemma product_drop {ι : Type} [DecidableEq ι] {u w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hle : ∀ i, w i ≤ u i) (S : Finset ι) :
    ∏ j ∈ S, u j - ∏ j ∈ S, w j ≤
      ∑ i ∈ S, ∏ j ∈ S, if j = i then u j - w j else u j := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have he : (∏ j ∈ S, if j = i then u j - w j else u j) = ∏ j ∈ S, u j :=
      prod_congr rfl fun j hj => ite_eq_right (show j ≠ i from fun e => hi (e ▸ hj))
    rw [prod_insert hi,prod_insert hi,sum_insert hi,prod_insert hi,he,ite_eq_left rfl]
    have ht := mul_le_mul_of_nonneg_left ih ((hw i).trans (hle i))
    have hc : (∑ k ∈ S, ∏ j ∈ insert i S, if j = k then u j - w j else u j) =
        u i * ∑ k ∈ S, ∏ j ∈ S, if j = k then u j - w j else u j := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [prod_insert hi,ite_eq_right (show i ≠ k from fun e => hi (e.symm ▸ hk))]
    rw [hc]
    have hl := mul_le_mul_of_nonneg_left (prod_le_prod₀ (s:=S) (fun j _ => hw j)
      fun j _ => hle j) (sub_nonneg.mpr (hle i))
    linarith only [ht,hl]

lemma lower_field (ha : Field a) (hb : Field b) (hle : b ≤ a) :
    Field (a-b) ∧ a-b ≤ a :=
  ⟨⟨ha.meas.sub hb.meas,fun x => sub_nonneg.mpr (hle x),ha.int.sub hb.int⟩,
    fun x => sub_le_self _ (hb.nonneg x)⟩

lemma loss_point (hf : Repulsive f) (hb : Field b) (hle : b ≤ a) (X : Sites d n) :
    marked f a a none X - marked f b b none X ≤
      ∑ i, marked f a (a-b) i X := by
  simp only [marked,ite_self,Pi.sub_apply,← mul_sum,← mul_sub]
  exact mul_le_mul_of_nonneg_left
    (product_drop (fun j => hb.nonneg (X j)) (fun j => hle (X j)) _) (k_nonneg hf _ _)

lemma loss (hf : Repulsive f) (ha : Field a) (hb : Field b) (hle : b ≤ a) (n : ℕ) :
    linked f a (n+1) - linked f b (n+1) ≤ ∫ x, (a x - b x) * atRoot f a x n := by
  obtain ⟨hab,hlab⟩ := lower_field ha hb hle
  have hi (i : Option (Fin n)) (_ : i ∈ univ) := marked_int hf ha hab hlab i
  have hh := integral_mono ((marked_int (n:=n) hf ha ha le_rfl none).sub
    (marked_int hf hb hb le_rfl none)) (integrable_finsetSum _ hi)
    (fun X => loss_point hf hb hle X)
  simp only [Pi.sub_apply] at hh
  rw [integral_sub (marked_int hf ha ha le_rfl none) (marked_int hf hb hb le_rfl none),
    integral_finsetSum _ hi,sum_congr rfl (fun i _ => same_mark hf a (a-b) i),
    sum_const,nsmul_eq_mul,card_univ,Fintype.card_option,Fintype.card_fin,
    pin_mark hf ha hab hlab,all_mark hf ha,all_mark hf hb,← mul_sub,← mul_assoc,
    ← Nat.cast_mul,← Nat.factorial_succ] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

lemma root_meas (hf : Repulsive f) (ha : Field a) (n : ℕ) :
    Measurable (fun x => atRoot f a x n) := by
  have hm : Measurable (fun p : Space d × (Fin n → Space d) =>
      pinnedK f p.1 p.2 * ∏ i, a (p.2 i)) :=
    (measurable_const.mul ((Box.measurable_kernel hf).comp (Measurable.of_eval fun j =>
      ((measurable_pi_apply j).comp measurable_snd).sub measurable_fst))).mul
        (Finset.measurable_prod _ fun i _ => ha.meas.comp
          ((measurable_pi_apply i).comp measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable.div_const _

lemma root_int (hf : Repulsive f) (ha : Field a) (hm : mild a)
    (hh : controlled f a M) (hv : Field v) (n : ℕ) :
    Integrable (fun x => v x * atRoot f a x n) :=
  hv.int.mul_bdd (c:=M) (root_meas hf ha n).aestronglyMeasurable
    (.of_forall fun x => by
      rw [Real.norm_of_nonneg (root_nonneg hf hm x n)]
      exact ((hh x).1.le_tsum n (fun j _ => root_nonneg hf hm x j)).trans (hh x).2)

lemma root_total (hf : Repulsive f) (ha : Field a) (hm : mild a)
    (hh : controlled f a M) (hv : Field v) :
    let g := fun n => ∫ x, v x * atRoot f a x n
    Summable g ∧ ∑' n, g n ≤ M * ∫ x, v x := by
  intro g
  have hn : 0 ≤ g := fun _ => integral_nonneg fun x =>
    mul_nonneg (hv.nonneg _) (root_nonneg hf hm _ _)
  suffices h : ∀ S : Finset ℕ, ∑ i ∈ S, g i ≤ M * ∫ x, v x from
    ⟨summable_of_sum_le hn h,Real.tsum_le_of_sum_le hn h⟩
  intro S
  have hi (n : ℕ) (_ : n ∈ S) := root_int hf ha hm hh hv n
  unfold g
  rw [← integral_finsetSum _ hi,← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ hi) (hv.int.const_mul M) fun x => ?_
  simp only [← mul_sum]
  rw [mul_comm M]
  exact mul_le_mul_of_nonneg_left (((hh x).1.sum_le_tsum S (fun n _ =>
    root_nonneg hf hm x n)).trans (hh x).2) (hv.nonneg x)

lemma linked_nn (hf : Repulsive f) (ha : mild a) (n : ℕ) : 0 ≤ linked f a n := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    exact div_nonneg (integral_nonneg fun x => mul_nonneg (ha.nn x)
      (root_nonneg hf ha _ _)) (by positivity)

lemma linked_le (hf : Repulsive f) (ha : Field a) (hm : mild a) (hh : controlled f a M)
    (hb : Field b) (hn : mild b) (hle : b ≤ a) (n : ℕ) : linked f b n ≤ linked f a n := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    exact div_le_div_of_nonneg_right
      (integral_mono (root_int hf hb hn (weaken hf hn hm hle hh) hb _)
        (root_int hf ha hm hh ha _) (fun x => mul_le_mul (hle x)
          (root_le hf hn hm hle x n) (root_nonneg hf hn _ _) (ha.nonneg _))) (by positivity)

end
end MayerRatios.Front
