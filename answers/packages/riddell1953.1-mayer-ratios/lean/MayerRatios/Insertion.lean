module

public import MayerRatios.LeafSum

@[expose] public section

namespace MayerRatios.Tree

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {ι : Type} {d : ℕ} {f : Space d → ℝ}

def extend (z : ι → Draw d) (w : Draw d) (v : Option ι) := v.elim w z

@[simp] lemma extend_new (z : ι → Draw d) (w : Draw d) : extend z w none = w := rfl

@[simp] lemma extend_old (z : ι → Draw d) (w : Draw d) (i : ι) :
    extend z w (some i) = z i := rfl

lemma extend_meas {α : Type} [MeasurableSpace α] {z : α → ι → Draw d} {w : α → Draw d}
    (hz : Measurable z) (hw : Measurable w) : Measurable fun a => extend (z a) (w a) := by
  apply Measurable.of_eval
  rintro (_|i)
  · exact hw
  exact (measurable_pi_apply i).comp hz

@[simp] lemma tag_extend (z : ι → Draw d) (w : Draw d) (v : Option ι) :
    tag (extend z w) (v.map some) = tag z v := by cases v <;> rfl

@[simp] lemma point_attach (t : Tree ι) (z : ι → Draw d) (w : Draw d)
    (p v : Option ι) : (t.attach p).point (extend z w) (v.map some) = t.point z v := by
  unfold point
  rw [lift_level]
  generalize t.level v = n
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    cases v with
    | none => rfl
    | some j => simp only [Option.map_some,climb,attach_old,extend_old,ih]

@[simp] lemma point_old (t : Tree ι) (z : ι → Draw d) (w : Draw d)
    (p : Option ι) (i : ι) :
    (t.attach p).point (extend z w) (some (some i)) = t.point z (some i) :=
  point_attach t z w p (some i)

@[simp] lemma point_new (t : Tree ι) (z : ι → Draw d) (w : Draw d) (p : Option ι) :
    (t.attach p).point (extend z w) (some none) = t.point z p + w.1 := by
  rw [point_step,attach_new,point_attach,extend_new]

@[simp] lemma pair_self (t : Tree ι) (z : ι → Draw d) (i : ι) : t.pair f z i i = 1 := by
  simp [pair]

@[simp] lemma pair_old (t : Tree ι) (z : ι → Draw d) (w : Draw d)
    (p : Option ι) (i j : ι) :
    (t.attach p).pair f (extend z w) (some i) (some j) = t.pair f z i j := by
  simp [pair]

variable [Fintype ι]

/-- Extra factors for a single leaf, with the displacement law already on its edge. -/
def insertFactor (t : Tree ι) (f : Space d → ℝ) (z : ι → Draw d)
    (p : Option ι) (w : Draw d) :=
  ∏ i, ((t.attach p).pair f (extend z w) none (some i) *
    (t.attach p).pair f (extend z w) (some i) none)

lemma factor_range (t : Tree ι) (hf : Repulsive f) (z : ι → Draw d)
    (p : Option ι) (w : Draw d) :
    0 ≤ t.insertFactor f z p w ∧ t.insertFactor f z p w ≤ 1 := by
  have a := (t.attach p).pair_range hf (extend z w)
  have b (i : ι) : 0 ≤ (t.attach p).pair f (extend z w) none (some i) *
      (t.attach p).pair f (extend z w) (some i) none :=
    mul_nonneg (a _ _).1 (a _ _).1
  exact ⟨prod_nonneg (fun _ _ => b _), prod_le_one₀ (fun _ _ => b _) fun _ _ =>
    (mul_le_of_le_one_left (a _ _).1 (a _ _).2).trans (a _ _).2⟩

lemma factor_meas (t : Tree ι) (hf : Repulsive f) (p : Option ι)
    {α : Type} [MeasurableSpace α] {z : α → ι → Draw d} {w : α → Draw d}
    (hz : Measurable z) (hw : Measurable w) :
    Measurable fun a => t.insertFactor f (z a) p (w a) :=
  Finset.measurable_prod _ fun _ _ =>
    (((t.attach p).pair_meas hf _ _).comp (extend_meas hz hw)).mul
      (((t.attach p).pair_meas hf _ _).comp (extend_meas hz hw))

lemma weight_attach (t : Tree ι) (z : ι → Draw d) (w : Draw d) (p : Option ι) :
    (t.attach p).weight f (extend z w) = t.weight f z * t.insertFactor f z p w := by
  simp only [weight,insertFactor,Fintype.prod_option,pair_old,pair_self,one_mul,
    Finset.prod_mul_distrib]
  ring


/-- The loss from a clash of newly inserted leaves vanishes beyond adjacent levels. -/
def clash (t : Tree ι) (f : Space d → ℝ) (z : ι → Draw d)
    (p q : Option ι) (w y : Draw d) :=
  if t.level p ≤ t.level q + 1 ∧ t.level q ≤ t.level p + 1 then
    f (t.point z p + w.1 - (t.point z q + y.1))
  else 0

omit [Fintype ι] in
lemma clash_range (t : Tree ι) (hf : Repulsive f) (z : ι → Draw d) (p q : Option ι)
    (w y : Draw d) : 0 ≤ t.clash f z p q w y ∧ t.clash f z p q w y ≤ 1 := by
  unfold clash
  split
  · exact ⟨hf.nonneg _,hf.le_one _⟩
  norm_num

omit [Fintype ι] in
private lemma cross (t : Tree ι) (hf : Repulsive f) (z : ι → Draw d)
    (p q : Option ι) (w y : Draw d) (hwy : w.2 ≠ y.2) :
    1 - t.clash f z p q w y ≤
      (t.twice p q).pair f (extend (extend z w) y) none (some none) *
      (t.twice p q).pair f (extend (extend z w) y) (some none) none := by
  have a := hf.nonneg (t.point z p + w.1 - (t.point z q + y.1))
  have rev : f (t.point z q + y.1 - (t.point z p + w.1)) =
      f (t.point z p + w.1 - (t.point z q + y.1)) := by rw [← hf.even,neg_sub]
  simp only [twice,pair,height_new,height_old,extend_new,extend_old,hwy,hwy.symm,and_false,
    ite_false,point_new,point_old,point_attach,lift_level,rev,clash]
  split_ifs <;> simp <;> first | exact a | omega | grind


lemma two_factor (t : Tree ι) (hf : Repulsive f) (z : ι → Draw d) (p q : Option ι)
    (w y : Draw d) (hwy : w.2 ≠ y.2) :
    t.weight f z * (t.insertFactor f z p w * t.insertFactor f z q y) ≤
      (t.twice p q).weight f (extend (extend z w) y) +
      t.weight f z * (t.insertFactor f z p w * t.insertFactor f z q y *
        t.clash f z p q w y) := by
  have hh :
      (t.attach p).insertFactor f (extend z w) (q.map some) y =
       ((t.twice p q).pair f (extend (extend z w) y) none (some none) *
        (t.twice p q).pair f (extend (extend z w) y) (some none) none) *
          t.insertFactor f z q y := by
    unfold insertFactor
    rw [Fintype.prod_option]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    simp only [pair,height_new,height_old,lift_level,attach_old,attach_new,tag_extend,
      extend_new,extend_old,point_new,point_attach,point_old]
    simp
  have a := mul_le_mul_of_nonneg_left (cross t hf z p q w y hwy)
    (mul_nonneg (t.weight_range hf z).1
      (mul_nonneg (t.factor_range hf z p w).1 (t.factor_range hf z q y).1))
  rw [twice,weight_attach,weight_attach,hh]
  linarith only [a]

end
end MayerRatios.Tree
