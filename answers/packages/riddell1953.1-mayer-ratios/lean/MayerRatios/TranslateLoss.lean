module

public import MayerRatios.Shifted

@[expose] public section

namespace MayerRatios.Away

open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section

open Test

variable {d : ℕ} {f : Space d → ℝ}

private lemma miss_range {ι : Type} (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (s : Finset ι) : 0 ≤ ∏ i ∈ s, (1 - p i) ∧ (∏ i ∈ s, (1 - p i)) ≤ 1 := by
  have h (i : ι) (_ : i ∈ s) := sub_nonneg.mpr (hp i).2
  exact ⟨prod_nonneg h, prod_le_one₀ h fun i _ => sub_le_self _ (hp i).1⟩

private lemma joint_step {p q x y w : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (ih : (1-x)*y + (1-w) ≤ 1-x) :
    (1-(1-p)*x) * ((1-q)*y) + (1-(1-p*q)*w) ≤ 1-(1-p)*x := by
  have ha := mul_nonneg (sub_nonneg.mpr (Tree.unit_mul hp hq).2) (sub_nonneg.mpr ih)
  have hb := mul_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) hy.1)
    (mul_nonneg hq.1 (sub_nonneg.mpr hx.2))
  have hc := mul_nonneg (mul_nonneg (sub_nonneg.mpr hq.2) hx.1)
    (mul_nonneg hp.1 (sub_nonneg.mpr hy.2))
  linarith only [ha,hb,hc]

/-- A common hit implies a hit in each of the independent experiments. -/
private lemma joint_hits {ι : Type} (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (s : Finset ι) :
    (1 - ∏ i ∈ s, (1-p i)) * (∏ i ∈ s, (1-q i)) +
      (1 - ∏ i ∈ s, (1-p i*q i)) ≤ 1 - ∏ i ∈ s, (1-p i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact joint_step (hp i) (hq i) (miss_range p hp s) (miss_range q hq s) ih

variable {ι : Type} [Fintype ι]

private def loss (f : Space d → ℝ) (b : Space d) (y : Option ι → Space d) :=
  block f (fun _ => 1) y * background f b y

private lemma unit_positive (hf : Repulsive f) (y : Option ι → Space d) :
    0 ≤ block f (fun _ => 1) y := by
  rw [block_as]
  exact mul_nonneg (Test.positive hf unit_gate _) (hit_range hf unit_gate y).1

private lemma loss_range (hf : Repulsive f) (b : Space d) (y : Option ι → Space d) :
    0 ≤ loss f b y ∧ loss f b y ≤ block f (fun _ => 1) y := by
  have ht := miss_range (fun i => f (y i + b)) (fun _ => ⟨hf.nonneg _,hf.le_one _⟩) univ
  exact ⟨mul_nonneg (unit_positive hf y) ht.1,
    mul_le_of_le_one_right (unit_positive hf y) ht.2⟩

private lemma loss_int (ι : Type) [Fintype ι] (hf : Repulsive f) (b : Space d) :
    Integrable (loss (ι := ι) f b) volume := by
  refine (block_int ι hf unit_gate).mono_nonneg ?_
    (Eventually.of_forall fun y => (loss_range hf b y).1)
    (Eventually.of_forall fun y => (loss_range hf b y).2)
  have h : Measurable (background (ι := Option ι) f b) :=
    Finset.measurable_prod _ fun i _ => measurable_const.sub
      (hf.meas.comp (show Measurable (fun y : Option ι → Space d => y i + b) from
        (measurable_pi_apply i).add measurable_const))
  exact ((block_meas hf unit_gate).mul h).aestronglyMeasurable

private lemma overlap (hf : Repulsive f) (b : Space d) (y : Option ι → Space d) :
    loss f b y + block f (shifted f b) y ≤ block f (fun _ => 1) y := by
  simp only [loss,block_as,hit,mul_one,background,shifted]
  rw [mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left
    (joint_hits (fun i => f (y i)) (fun i => f (y i + b))
      (fun _ => ⟨hf.nonneg _,hf.le_one _⟩) (fun _ => ⟨hf.nonneg _,hf.le_one _⟩) univ)
    (Test.positive hf unit_gate _)

lemma escape_bound (hf : Repulsive f) (b : Space d) (n : ℕ) :
    0 ≤ escape f b n ∧
      escape f b n + Test.rate f (shifted f b) n ≤ plain f n := by
  have hm : 0 < mass f := hf.pos
  have hg : Gate (shifted f b) :=
    ⟨hf.meas.comp (measurable_id.add_const b),fun _ => hf.nonneg _,fun _ => hf.le_one _⟩
  have hl := loss_int (Fin n) hf b
  have hi := block_int (Fin n) hf hg
  unfold escape plain Test.rate
  refine ⟨div_nonneg (integral_nonneg fun y => (loss_range hf b y).1) (by positivity),?_⟩
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact (integral_add hl hi).symm.trans_le
    (integral_mono (hl.add hi) (block_int _ hf unit_gate) (overlap hf b))

private lemma consecutive {x y z : ℝ} (hx : 0 ≤ x ∧ x ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1) :
    (1-x)*z ≤ (1-x)*y + (1-y)*z := by
  have ha := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) hy.1) (sub_nonneg.mpr hz.2)
  have hb := mul_nonneg (mul_nonneg hx.1 hz.1) (sub_nonneg.mpr hy.2)
  linarith only [ha,hb]

private lemma translate_loss (hf : Repulsive f) (a b : Space d) (y : Option ι → Space d) :
    loss f (a+b) y ≤ loss f a y + loss f b (y + fun _ => a) := by
  simp only [loss,block_as,hit,mul_one,background,Pi.add_apply,add_sub_add_right_eq_sub,
    add_assoc]
  rw [mul_assoc,mul_assoc,mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (consecutive
    (miss_range (fun i => f (y i)) (fun _ => ⟨hf.nonneg _,hf.le_one _⟩) univ)
    (miss_range (fun i => f (y i+a)) (fun _ => ⟨hf.nonneg _,hf.le_one _⟩) univ)
    (miss_range (fun i => f (y i+(a+b))) (fun _ => ⟨hf.nonneg _,hf.le_one _⟩) univ))
    (Test.positive hf unit_gate _)

lemma escape_add (hf : Repulsive f) (a b : Space d) (n : ℕ) :
    escape f (a+b) n ≤ escape f a n + escape f b n := by
  have hm : 0 < mass f := hf.pos
  have ha := loss_int (Fin n) hf a
  have hb := (loss_int (Fin n) hf b).comp_add_right (fun _ => a)
  have h := integral_mono (loss_int (Fin n) hf (a+b)) (ha.add hb) (translate_loss hf a b)
  simp only [Pi.add_apply,integral_add ha hb,integral_add_right_eq_self] at h
  unfold escape
  rw [← add_div]
  exact div_le_div_of_nonneg_right h (by positivity)

end
end MayerRatios.Away
