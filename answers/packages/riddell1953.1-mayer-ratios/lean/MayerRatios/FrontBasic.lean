module

public import MayerRatios.FrontDefs
public import MayerRatios.SmoothOrder
public import MayerRatios.VaryBounds
public import MayerRatios.Confined
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

namespace MayerRatios.Front

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d n m : ℕ} {f a b v : Space d → ℝ} {M s t : ℝ} {A B : Set (Space d)}

lemma mild.meas (h : mild a) : Measurable a := h.1
lemma mild.nn (h : mild a) : ∀ x, 0 ≤ a x := h.2.1

lemma mild.ub (h : mild a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, a x ≤ C := by
  obtain ⟨C,hC⟩ := h.2.2
  exact ⟨C,(h.nn 0).trans (hC 0),hC⟩

lemma mild.add (ha : mild a) (hb : mild b) : mild (a+b) := by
  obtain ⟨C,_,hc⟩ := ha.ub
  obtain ⟨D,_,hd⟩ := hb.ub
  exact ⟨ha.meas.add hb.meas,fun x => add_nonneg (ha.nn x) (hb.nn x),
    C+D,fun x => add_le_add (hc x) (hd x)⟩

lemma mild.scale (ha : mild a) (ht : 0 ≤ t) : mild (fun x => t*a x) := by
  obtain ⟨C,_,hc⟩ := ha.ub
  exact ⟨measurable_const.mul ha.meas,fun x => mul_nonneg ht (ha.nn x),
    t*C,fun x => mul_le_mul_of_nonneg_left (hc x) ht⟩

lemma mild.prod (ha : mild a) (hb : mild b) : mild (fun x => a x * b x) := by
  obtain ⟨C,hc,hC⟩ := ha.ub
  obtain ⟨D,_,hD⟩ := hb.ub
  exact ⟨ha.meas.mul hb.meas,fun x => mul_nonneg (ha.nn x) (hb.nn x),
    C*D,fun x => mul_le_mul (hC x) (hD x) (hb.nn x) hc⟩

lemma mild_const (ht : 0 ≤ t) : mild (fun _ : Space d => t) :=
  ⟨measurable_const,fun _ => ht,t,fun _ => le_rfl⟩

lemma k_nonneg (hf : Repulsive f) (x : Space d) (Y : Fin n → Space d) :
    0 ≤ pinnedK f x Y := by
  have h := Test.positive hf Test.unit_gate (fun j => Y j - x)
  rwa [Test.constant,Fintype.card_fin] at h

lemma k_meas (hf : Repulsive f) (x : Space d) (n : ℕ) :
    Measurable (pinnedK (n:=n) f x) :=
  measurable_const.mul ((Box.measurable_kernel hf).comp (Measurable.of_eval fun i =>
    (measurable_pi_apply i).sub measurable_const))

lemma k_int (hf : Repulsive f) (x : Space d) (n : ℕ) :
    Integrable (pinnedK (n:=n) f x) :=
  ((connectedIntegrable (Fin n) hf).2.comp_sub_right (fun _ => x)).const_mul _

lemma k_sum (hf : Repulsive f) (x : Space d) (n : ℕ) :
    (∫ Y : Fin n → Space d, pinnedK f x Y) / n.factorial = raw f n := by
  have he := integral_sub_right_eq_self (μ:=volume) (connectedKernel (Fin n) f) (fun _ => x)
  rw [← Jacobi.moment_eq_raw hf, moment,graphMayer,Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add,Nat.cast_one]
  unfold pinnedK
  rw [integral_const_mul,show (∫ Y : Fin n → Space d,
    connectedKernel (Fin n) f (fun j => Y j - x)) = _ from he]
  field_simp

lemma atRoot_const (hf : Repulsive f) (x : Space d) (r : ℝ) (n : ℕ) :
    atRoot f (fun _ => r) x n = raw f n * r^n := by
  rw [atRoot,← k_sum hf x n]
  simp only [prod_const,card_univ,Fintype.card_fin,integral_mul_const]
  ring

lemma start (hd : 0 < d) (hf : Repulsive f) (r : ℝ) (hr : 0 < r) (hr' : r < radius f) :
    ∃ M : ℝ, 0 < M ∧ controlled f (fun _ => r) M := by
  have hs : Summable (fun n => raw f n * r^n) := by
    apply ((Variation.raw_sum hd hf hr.le hr').div_const r).congr
    intro n
    rw [pow_succ,← mul_assoc,mul_div_cancel_right₀ _ hr.ne']
  refine ⟨_,hs.tsum_pos (fun n => mul_nonneg (Variation.raw_pos hd hf n).le
    (pow_nonneg hr.le _)) 0 (mul_pos (Variation.raw_pos hd hf _) (pow_pos hr _)), fun x => ?_⟩
  rw [show atRoot f (fun _ => r) x = fun n => raw f n*r^n from funext (atRoot_const hf x r)]
  exact ⟨hs,le_rfl⟩

lemma k_mixed_int (hf : Repulsive f) {w : Fin n → Space d → ℝ} (hw : ∀ i, mild (w i))
    (x : Space d) :
    Integrable (fun Y : Fin n → Space d => pinnedK f x Y * ∏ i, w i (Y i)) := by
  choose c _ hc using fun i => (hw i).ub
  refine (k_int hf x n).mul_bdd (c:=∏ i, c i) (Finset.measurable_prod _
    (fun i _ => (hw i).meas.comp (measurable_pi_apply i))).aestronglyMeasurable
    (.of_forall fun Y => ?_)
  rw [norm_prod]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
    (Real.norm_of_nonneg ((hw i).nn _)).trans_le (hc i _)

lemma k_weight_int (hf : Repulsive f) (ha : mild a) (x : Space d) (n : ℕ) :
    Integrable (fun Y : Fin n → Space d => pinnedK f x Y * ∏ i, a (Y i)) :=
  k_mixed_int hf (w:=fun _ => a) (fun _ => ha) x

lemma root_nonneg (hf : Repulsive f) (ha : mild a) (x : Space d) (n : ℕ) :
    0 ≤ atRoot f a x n :=
  div_nonneg (integral_nonneg fun Y =>
    mul_nonneg (k_nonneg hf x Y) (prod_nonneg fun _ _ => ha.nn _)) (by positivity)

lemma root_le (hf : Repulsive f) (ha : mild a) (hb : mild b) (hle : a ≤ b)
    (x : Space d) (n : ℕ) : atRoot f a x n ≤ atRoot f b x n :=
  div_le_div_of_nonneg_right (integral_mono (k_weight_int hf ha x n) (k_weight_int hf hb x n)
    fun Y => mul_le_mul_of_nonneg_left
      (prod_le_prod₀ (fun _ _ => ha.nn _) (fun _ _ => hle _)) (k_nonneg hf x Y)) (by positivity)

lemma weaken (hf : Repulsive f) (ha : mild a) (hb : mild b) (hle : a ≤ b)
    (hc : controlled f b M) : controlled f a M := by
  intro x
  have hs := Summable.of_nonneg_of_le (root_nonneg hf ha x) (root_le hf ha hb hle x) (hc x).1
  exact ⟨hs,(hs.tsum_le_tsum (root_le hf ha hb hle x) (hc x).1).trans (hc x).2⟩

def effect (f b : Space d → ℝ) (x : Space d) := ∫ y, f (x-y) * b y

lemma effect_int (hf : Repulsive f) (hb : mild b) (x : Space d) :
    Integrable (fun y => f (x-y)*b y) := by
  obtain ⟨C,_,hc⟩ := hb.ub
  exact (hf.integrable.comp_sub_left x).mul_bdd (c:=C) hb.meas.aestronglyMeasurable
    (.of_forall fun y => (Real.norm_of_nonneg (hb.nn y)).trans_le (hc y))

lemma effect_mild (hf : Repulsive f) (hb : mild b) : mild (effect f b) := by
  obtain ⟨C,_,hc⟩ := hb.ub
  have hm : Measurable (fun p : Space d × Space d => f (p.1-p.2)*b p.2) :=
    (hf.meas.comp (measurable_fst.sub measurable_snd)).mul (hb.meas.comp measurable_snd)
  refine ⟨hm.stronglyMeasurable.integral_prod_right'.measurable,fun x =>
    integral_nonneg fun _ => mul_nonneg (hf.nonneg _) (hb.nn _),mass f*C,fun x => ?_⟩
  rw [mass,← integral_sub_left_eq_self f volume x, ← integral_mul_const]
  exact integral_mono (effect_int hf hb x) ((hf.integrable.comp_sub_left x).mul_const C)
    fun y => mul_le_mul_of_nonneg_left (hc y) (hf.nonneg _)

lemma transfer_mild (hf : Repulsive f) (ha : mild a) (hb : mild b) :
    mild (transfer f a b) := by
  have hg := effect_mild hf hb
  obtain ⟨C,_,hc⟩ := hg.ub
  exact ha.prod (b:=fun x => Real.exp (effect f b x)) ⟨hg.meas.exp,fun _ => (Real.exp_pos _).le,
    Real.exp C,fun x => Real.exp_le_exp.mpr (hc x)⟩

end
end MayerRatios.Front
