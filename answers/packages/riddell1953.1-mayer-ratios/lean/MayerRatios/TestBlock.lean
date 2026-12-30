module

public import MayerRatios.TestLabels
public import MayerRatios.Upward

@[expose] public section

namespace MayerRatios.Test

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {ι : Type} {f g : Space d → ℝ}

lemma hit_meas [Fintype ι] (hf : Repulsive f) (hg : Gate g) :
    Measurable (hit (ι := ι) f g) :=
  measurable_const.sub (Finset.measurable_prod _ fun j _ => measurable_const.sub
    ((hf.meas.comp (measurable_pi_apply j)).mul (hg.meas.comp (measurable_pi_apply j))))

lemma kernel_meas [Fintype ι] (hf : Repulsive f) (hg : Gate g) :
    Measurable (kernel (ι := ι) f g) := by
  have h (j : Sym2 (Option ι)) : Measurable (fun x => rootFactor g x j) := by
    unfold rootFactor
    cases hj : j.out with
    | mk a b =>
      cases a <;> cases b <;> first | exact measurable_const | exact hg.meas.comp (measurable_pi_apply _)
  unfold kernel
  refine measurable_const.mul (Finset.measurable_sum _ fun _ _ =>
    Finset.measurable_prod _ fun j _ => ?_)
  exact (hf.meas.comp ((pinned_meas _).sub (pinned_meas _))).neg.mul (h j)

lemma block_as [Fintype ι] (f g : Space d → ℝ) (x : Option ι → Space d) :
    block f g x =
      kernel f (fun _ => 1) (fun j => x (some j)-x none) * hit f g x := by
  rw [block,constant]

def translate (x : ι → Space d) (a : Space d) (v : Option ι) := pinned x v + a

lemma translate_preserves (ι : Type) [Fintype ι] (d : ℕ) :
    MeasurePreserving (fun z : (ι → Space d) × Space d => translate z.1 z.2)
      (volume.prod volume) volume := by
  have hp : MeasurePreserving (fun z : Space d × (ι → Space d) => (z.1,z.2 + fun _ => z.1))
      (volume.prod volume) (volume.prod volume) := by
    refine MeasurePreserving.skew_product (g := fun a x => x + fun _ => a)
      (MeasurePreserving.id _) ?_ (Eventually.of_forall fun a => ?_)
    · change Measurable fun z : Space d × (ι → Space d) => z.2 + fun _ => z.1
      exact measurable_snd.add (Measurable.of_eval fun _ => measurable_fst)
    exact (measurePreserving_add_right volume _).map_eq
  let e := (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => Space d)).symm
  have he : MeasurePreserving e (volume.prod volume) volume :=
    ⟨e.measurable,Measure.pi_map_piOptionEquivProd (fun _ => volume)⟩
  have h := he.comp (Measure.measurePreserving_swap.comp (hp.comp Measure.measurePreserving_swap))
  convert h using 1
  funext z v
  cases v with
  | some j => rfl
  | none =>
    change (0 : Space d)+z.2 = z.2
    exact zero_add _

variable [Fintype ι]

lemma hit_range (hf : Repulsive f) (hg : Gate g) (x : Option ι → Space d) :
    0 ≤ hit f g x ∧ hit f g x ≤ ∑ j, f (x j) := by
  have h (j : Option ι) := Tree.unit_mul ⟨hf.nonneg (x j),hf.le_one _⟩
    ⟨hg.nonneg (x j),hg.le_one _⟩
  have hu (s : Finset (Option ι)) :
      (∏ j ∈ s, (1-f (x j)*g (x j))) ≤ 1 := prod_le_one₀
    (fun j _ => sub_nonneg.mpr (h j).2) fun j _ => sub_le_self _ (h j).1
  unfold hit
  refine ⟨sub_nonneg.mpr (hu _),?_⟩
  generalize (univ : Finset (Option ι)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [prod_insert hj,sum_insert hj]
    have hh := mul_le_of_le_one_right (h j).1 (hu s)
    have h₁ := mul_le_of_le_one_right (hf.nonneg (x j)) (hg.le_one (x j))
    linarith only [hh,h₁,ih]


lemma block_meas (hf : Repulsive f) (hg : Gate g) :
    Measurable (block (ι := ι) f g) := by
  simp_rw [show block (ι := ι) f g = _ from funext (block_as f g)]
  refine ((kernel_meas hf unit_gate).comp (Measurable.of_eval fun j => ?_)).mul (hit_meas hf hg)
  exact (measurable_pi_apply _).sub (measurable_pi_apply _)

lemma hit_int (hf : Repulsive f) (hg : Gate g) (x : ι → Space d) :
    Integrable (fun a => hit f g (translate x a)) volume ∧
    (∫ a, hit f g (translate x a)) ≤ (Fintype.card ι + 1:ℝ) * mass f := by
  have hi (j : Option ι) := hf.integrable.comp_add_left (pinned x j)
  have hs := integrable_finsetSum univ fun j _ => hi j
  have hu (a : Space d) := (hit_range hf hg (translate x a)).2
  have ha : Integrable (fun a => hit f g (translate x a)) volume := by
    refine hs.mono_nonneg ((hit_meas hf hg).comp ?_).aestronglyMeasurable
      (Eventually.of_forall fun a => (hit_range hf hg _).1) (Eventually.of_forall hu)
    exact Measurable.of_eval fun j => measurable_const.add measurable_id
  refine ⟨ha,(integral_mono ha hs hu).trans ?_⟩
  rw [integral_finsetSum _ fun j _ => hi j]
  simp [integral_add_left_eq_self,mass]

lemma block_translated (f g : Space d → ℝ) (x : ι → Space d) (a : Space d) :
    block f g (translate x a) = kernel f (fun _ => 1) x * hit f g (translate x a) := by
  rw [block_as]
  congr 2
  funext j
  change x j + a - (0 + a) = x j
  simp

lemma block_int (ι : Type) [Fintype ι] (hf : Repulsive f) (hg : Gate g) :
    Integrable (block (ι := ι) f g) volume := by
  have he := translate_preserves ι d
  have hm := block_meas (ι := ι) hf hg
  rw [← he.integrable_comp hm.aestronglyMeasurable,
    integrable_prod_iff (hm.comp he.measurable).aestronglyMeasurable]
  let c := (Fintype.card ι + 1:ℝ) * mass f
  have hm' := (hm.comp he.measurable).norm.stronglyMeasurable.integral_prod_right' (ν := volume)
  constructor
  · exact Eventually.of_forall fun x => by
      simp only [Function.comp_apply,block_translated]
      exact (hit_int hf hg x).1.const_mul _
  refine ((kernel_integral ι hf unit_gate).1.mul_const c).mono_nonneg
    hm'.aestronglyMeasurable (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)
    (Eventually.of_forall fun x => ?_)
  have hh (a : Space d) := mul_nonneg (positive hf unit_gate x)
    (hit_range hf hg (translate x a)).1
  simp only [Function.comp_apply,block_translated,Real.norm_eq_abs,abs_of_nonneg (hh _)]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hit_int hf hg x).2 (positive hf unit_gate x)

def transMass (f g : Space d → ℝ) (x : ι → Space d) :=
  kernel f (fun _ => 1) x * ∫ a, hit f g (translate x a)

lemma integral_block (ι : Type) [Fintype ι] (hf : Repulsive f) (hg : Gate g) :
    Integrable (transMass (ι := ι) f g) volume ∧
    (∫ y : Option ι → Space d, block f g y) = ∫ x : ι → Space d, transMass f g x := by
  have he := translate_preserves ι d
  have hi := he.integrable_comp_of_integrable (block_int ι hf hg)
  have h (x : ι → Space d) : (∫ a, block f g (translate x a)) = transMass f g x := by
    simp only [block_translated,transMass,integral_const_mul]
  refine ⟨hi.integral_prod_left.congr (Eventually.of_forall h),?_⟩
  conv_lhs =>
    rw [← he.map_eq,integral_map he.measurable.aemeasurable
      (block_meas hf hg).aestronglyMeasurable]
  refine (integral_prod _ hi).trans ?_
  exact integral_congr_ae (Eventually.of_forall h)


open ShiftRoot

lemma lost (hf : Repulsive f) (i : Fin d) (x : ι → Space d) :
    (∫ a, hit f (gateHalf i) (translate x a)) + mass f / 2 ≤
      ∫ a, hit f (fun _ => 1) (translate x a) := by
  obtain ⟨j,hj,hm⟩ := exists_max_image univ (fun j => pinned x j i) univ_nonempty
  let H := fun a => half i f (-a)
  have hi : Integrable H volume :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable (half_int hf i)
  have ht : (∫ a, H (pinned x j + a)) = mass f / 2 := by
    rw [integral_add_left_eq_self]
    exact (integral_neg_eq_self _ volume).trans (half_mass hf i)
  rw [← ht,← integral_add (hit_int hf (half_gate i) x).1 (hi.comp_add_left _)]
  refine integral_mono ((hit_int hf (half_gate i) x).1.add (hi.comp_add_left _))
    (hit_int hf unit_gate x).1 ?_
  intro a
  change hit f (gateHalf i) (translate x a) + half i f (-translate x a j) ≤ _
  by_cases h : translate x a j i < 0
  · have he (k : Option ι) : gateHalf i (translate x a k) = 0 := by
      have hk : translate x a k i ≤ translate x a j i :=
        add_le_add_left (hm k (mem_univ _)) _
      exact ite_eq_right (not_lt_of_ge (hk.trans h.le))
    have hneg : 0 < (-translate x a j) i := neg_pos.mpr h
    simp only [hit,he,mul_zero,sub_zero,prod_const_one,sub_self,zero_add,half,
      ite_eq_left hneg,hf.even,mul_one]
    rw [← mul_prod_erase _ _ hj]
    have hu : (∏ k ∈ univ.erase j, (1-f (translate x a k))) ≤ 1 :=
      prod_le_one₀ (fun k _ => sub_nonneg.mpr (hf.le_one _))
        fun k _ => sub_le_self _ (hf.nonneg _)
    exact le_sub_comm.mpr (mul_le_of_le_one_right (sub_nonneg.mpr (hf.le_one _)) hu)
  have hn : ¬ 0 < (-translate x a j) i := fun he => h (neg_pos.mp he)
  simp only [half,ite_eq_right hn,add_zero,hit,mul_one]
  refine sub_le_sub_left (prod_le_prod₀ (fun k _ => sub_nonneg.mpr (hf.le_one _)) ?_) _
  exact fun k _ => sub_le_sub_left
    (mul_le_of_le_one_right (hf.nonneg _) ((half_gate i).le_one _)) _

def rate (f g : Space d → ℝ) (n : ℕ) :=
  (∫ y : Option (Fin n) → Space d, block f g y) / (mass f ^ (n+1) * n.factorial)

lemma rate_nonneg (hf : Repulsive f) (hg : Gate g) (n : ℕ) : 0 ≤ rate f g n := by
  have h : 0 < mass f := hf.pos
  refine div_nonneg (integral_nonneg fun y => ?_) (by positivity)
  rw [block_as]
  exact mul_nonneg (positive hf unit_gate _) (hit_range hf hg y).1

lemma rate_lower (hf : Repulsive f) (i : Fin d) (n : ℕ) :
    rate f (gateHalf i) n + rooted f n / 2 ≤ rate f (fun _ => 1) n := by
  obtain ⟨ha,ea⟩ := integral_block (Fin n) hf (half_gate i)
  obtain ⟨hb,eb⟩ := integral_block (Fin n) hf unit_gate
  have hm : 0 < mass f := hf.pos
  have hc := (kernel_integral (Fin n) hf unit_gate).1.mul_const (mass f / 2)
  have h := integral_mono (ha.add hc) hb (fun x =>
    show transMass f (gateHalf i) x + kernel f (fun _ => 1) x * (mass f / 2) ≤
      transMass f (fun _ => 1) x from by
      rw [transMass,transMass,← mul_add]
      exact mul_le_mul_of_nonneg_left (lost hf i x) (positive hf unit_gate x))
  simp only [Pi.add_apply,integral_add ha hc,integral_mul_const,norm_kernel (Fin n) hf unit_gate,
    Fintype.card_fin,gated_one] at h
  rw [rate,rate,ea,eb,add_comm,← le_sub_iff_add_le,← sub_div,le_div_iff₀ (by positivity),pow_succ]
  linarith only [h]

end
end MayerRatios.Test
