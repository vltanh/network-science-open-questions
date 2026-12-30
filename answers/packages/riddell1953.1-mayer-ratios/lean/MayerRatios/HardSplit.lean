module

public import MayerRatios.CycleMixed
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

namespace MayerRatios

open MeasureTheory
noncomputable section

namespace HardSplit

open CycleMixed

variable {d : ℕ} {i : Fin d} {b : Space d → ℝ} {R s : ℝ} {v : Space d}

private def copies (b : Space d → ℝ) (v x : Space d) := b (v+x) + b (-v+x)

private lemma disjoint {x y : Space d}
    (hr : ∀ z : Space d, R < |z i| → b z = 0) (h : 2*R < x i - y i) :
    b x = 0 ∨ b y = 0 := by
  by_cases hx : R < |x i|
  · exact Or.inl (hr _ hx)
  have hx' := (abs_le.mp (le_of_not_gt hx)).2
  exact Or.inr (hr _ (lt_abs.mpr (Or.inr (by linarith))))

private lemma copies_hard (hR : 0 < R) (hv : v i = 4*R)
    (hr : ∀ x : Space d, R < |x i| → b x = 0) (he : ∀ x, b x = 0 ∨ b x = 1)
    (x : Space d) : copies b v x = 0 ∨ copies b v x = 1 := by
  have h : 2*R < (v+x) i - (-v+x) i := by
    simp only [Pi.add_apply,Pi.neg_apply,hv]
    linarith
  rcases disjoint hr h with h|h
  · simpa only [copies,h,zero_add] using he (-v+x)
  · simpa only [copies,h,add_zero] using he (v+x)

private lemma copies_bound (hR : 0 < R) (hv : v i = 4*R)
    (hr : ∀ x : Space d, R < |x i| → b x = 0)
    (x : Space d) (hx : 5*R < |x i|) : copies b v x = 0 := by
  have hp : R < |(v+x) i| := by
    rw [Pi.add_apply,hv]
    rcases lt_abs.mp hx with h|h
    · exact lt_abs.mpr (Or.inl (by linarith))
    · exact lt_abs.mpr (Or.inr (by linarith))
  have hn : R < |(-v+x) i| := by
    rw [Pi.add_apply,Pi.neg_apply,hv]
    rcases lt_abs.mp hx with h|h
    · exact lt_abs.mpr (Or.inl (by linarith))
    · exact lt_abs.mpr (Or.inr (by linarith))
  rw [copies,hr _ hp,hr _ hn,add_zero]

private lemma copies_repulsive (hb : Repulsive b)
    (he : ∀ x, copies b v x = 0 ∨ copies b v x = 1) :
    Repulsive (copies b v) ∧ mass (copies b v) = 2 * mass b := by
  have hi := hb.integrable.comp_add_left v
  have hj := hb.integrable.comp_add_left (-v)
  have hm : mass (copies b v) = 2 * mass b := by
    unfold mass copies
    rw [integral_add hi hj,integral_add_left_eq_self,integral_add_left_eq_self,two_mul]
  refine ⟨⟨?_,hi.add hj,?_,?_,?_,?_⟩,hm⟩
  · exact (hb.meas.comp (measurable_const.add measurable_id)).add
      (hb.meas.comp (measurable_const.add measurable_id))
  · exact fun x => add_nonneg (hb.nonneg _) (hb.nonneg _)
  · intro x
    rcases he x with h|h <;> simp [h]
  · intro x
    rw [copies,copies,show v + -x = -(-v+x) by abel,
      show -v + -x = -(v+x) by abel,hb.even,hb.even,add_comm]
  · exact (mul_pos (by norm_num) hb.pos).trans_eq hm.symm

private lemma overlap_bound (hr : ∀ x : Space d, R < |x i| → b x = 0)
    (x : Space d) (hx : 2*R < |x i|) : overlap b b x = 0 := by
  unfold overlap
  refine (integral_congr_ae (g := fun _ => 0) ?_).trans (integral_zero _ _)
  refine .of_forall fun y => mul_eq_zero.mpr ?_
  rcases lt_abs.mp hx with h|h
  · exact (disjoint hr (x := y+x) (y := y) (by rw [Pi.add_apply]; linarith)).symm
  · exact disjoint hr (by rw [Pi.add_apply]; linarith)

private def cross (b : Space d → ℝ) (v w x y : Space d) := b (v+y) * b (w+(y+x))

private lemma integral_cross (hb : Repulsive b) (v w x : Space d) :
    Integrable (cross b v w x) volume ∧
      (∫ y, cross b v w x y) = overlap b b (w-v+x) := by
  have hm : Measurable (cross b v w x) :=
    (hb.meas.comp (measurable_const.add measurable_id)).mul
      (hb.meas.comp (measurable_const.add (measurable_id.add_const _)))
  refine ⟨(hb.integrable.comp_add_left v).mono_nonneg hm.aestronglyMeasurable
    (.of_forall fun y => mul_nonneg (hb.nonneg _) (hb.nonneg _))
    (.of_forall fun y => mul_le_of_le_one_right (hb.nonneg _) (hb.le_one _)),?_⟩
  unfold overlap
  rw [← integral_add_left_eq_self (fun z => b z * b (z+(w-v+x))) v]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only [cross]
  rw [show w+(y+x) = v+y+(w-v+x) by abel]

private lemma copies_overlap (hb : Repulsive b) (v x : Space d) :
    overlap (copies b v) (copies b v) x =
      2*overlap b b x + overlap b b (v+v+x) + overlap b b (-(v+v)+x) := by
  obtain ⟨h₁,e₁⟩ := integral_cross hb v v x
  obtain ⟨h₂,e₂⟩ := integral_cross hb (-v) (-v) x
  obtain ⟨h₃,e₃⟩ := integral_cross hb (-v) v x
  obtain ⟨h₄,e₄⟩ := integral_cross hb v (-v) x
  change (∫ y, copies b v y * copies b v (y+x)) = _
  calc
    _ = ∫ y, (cross b v v x + cross b (-v) (-v) x + cross b (-v) v x +
        cross b v (-v) x) y := by
      refine integral_congr_ae (.of_forall fun y => ?_)
      dsimp only [Pi.add_apply,copies,cross]
      ring
    _ = _ := by
      rw [integral_add' ((h₁.add h₂).add h₃) h₄,integral_add' (h₁.add h₂) h₃,
        integral_add' h₁ h₂,e₁,e₂,e₃,e₄,sub_self,sub_self,zero_add,sub_neg_eq_add,
        show -v - v = -(v+v) by abel,two_mul]

private lemma copies_square (hb : Repulsive b) (hR : 0 < R) (hv : v i = 4*R)
    (hr : ∀ z : Space d, R < |z i| → b z = 0) (x : Space d) :
    overlap (copies b v) (copies b v) x ^ 2 =
      4 * overlap b b x ^ 2 + overlap b b (v+v+x) ^ 2 + overlap b b (-(v+v)+x) ^ 2 := by
  have hA := overlap_bound hr
  have h₁ : overlap b b (v+v+x) * overlap b b x = 0 := by
    apply mul_eq_zero.mpr
    apply disjoint hA
    simp only [Pi.add_apply,hv]
    linarith
  have h₂ : overlap b b x * overlap b b (-(v+v)+x) = 0 := by
    apply mul_eq_zero.mpr
    apply disjoint hA
    simp only [Pi.add_apply,Pi.neg_apply,hv]
    linarith
  have h₃ : overlap b b (v+v+x) * overlap b b (-(v+v)+x) = 0 := by
    apply mul_eq_zero.mpr
    apply disjoint hA
    simp only [Pi.add_apply,Pi.neg_apply,hv]
    linarith
  rw [copies_overlap hb]
  linarith only [h₁,h₂,h₃]

private lemma copies_energy (hb : Repulsive b) (hR : 0 < R) (hv : v i = 4*R)
    (hr : ∀ z : Space d, R < |z i| → b z = 0) :
    energy (copies b v) = 6 * energy b := by
  let w := v+v
  let B := fun x => overlap b b x ^ 2
  have hi : Integrable B volume := (overlap_square hb hb).1
  change (∫ x, overlap (copies b v) (copies b v) x ^ 2) = 6 * (∫ x, B x)
  calc
    _ = ∫ x, ((fun y => 4*B y) + (fun y => B (w+y)) + (fun y => B (-w+y))) x :=
      integral_congr_ae (.of_forall (copies_square hb hR hv hr))
    _ = _ := by
      rw [integral_add' ((hi.const_mul 4).add (hi.comp_add_left w)) (hi.comp_add_left (-w)),
        integral_add' (hi.const_mul 4) (hi.comp_add_left w),integral_const_mul,
        integral_add_left_eq_self,integral_add_left_eq_self]
      ring

private lemma shrink (F : Space d → ℝ) (hs : 0 < s) (hsd : s^d = 2) :
    (∫ x, F (s • x)) = (2:ℝ)⁻¹ * ∫ x, F x := by
  rw [Measure.integral_comp_smul_of_nonneg volume F s (hR := hs.le),
    show Module.finrank ℝ (Space d) = d by rw [Module.finrank_pi,Fintype.card_fin],
    hsd,smul_eq_mul]

private lemma shrink_energy (b : Space d → ℝ) (hs : 0 < s) (hsd : s^d = 2) :
    energy (fun x => b (s • x)) = 1/8 * energy b := by
  have h (x : Space d) :
      overlap (fun y => b (s • y)) (fun y => b (s • y)) x =
        (2:ℝ)⁻¹ * overlap b b (s • x) := by
    unfold overlap
    simp_rw [smul_add]
    exact shrink (fun y => b y * b (y + s • x)) hs hsd
  change (∫ x, overlap (fun y => b (s • y)) (fun y => b (s • y)) x ^ 2) =
    1/8 * ∫ x, overlap b b x ^ 2
  simp_rw [h,mul_pow]
  rw [integral_const_mul,shrink (fun x => overlap b b x ^ 2) hs hsd]
  ring

private lemma shrink_repulsive (hb : Repulsive b) (hs : 0 < s) (hsd : s^d = 2) :
    Repulsive (fun x => b (s • x)) := by
  refine ⟨hb.meas.comp (measurable_id.const_smul s),hb.integrable.comp_smul hs.ne',
    fun x => hb.nonneg _,fun x => hb.le_one _,?_,?_⟩
  · intro x
    rw [smul_neg,hb.even]
  · rw [shrink b hs hsd]
    exact mul_pos (by norm_num) hb.pos

end HardSplit

open HardSplit

/-- Replacing an exclusion by two separated translates of a contraction. -/
theorem splitExclusion {d : ℕ} (i : Fin d) {b : Space d → ℝ} (hb : Repulsive b)
    (he : ∀ x, b x = 0 ∨ b x = 1)
    {R : ℝ} (hR : 0 < R) (hr : ∀ x : Space d, R < |x i| → b x = 0) :
    ∃ c : Space d → ℝ, Repulsive c ∧ (∀ x, c x = 0 ∨ c x = 1) ∧
      (∀ x : Space d, 5*R < |x i| → c x = 0) ∧
      mass c = mass b ∧ energy c = 3/4 * energy b := by
  let s := (2:ℝ) ^ ((d:ℝ)⁻¹)
  have hs₁ : 1 ≤ s := Real.one_le_rpow (by norm_num) (by positivity)
  have hs : 0 < s := zero_lt_one.trans_le hs₁
  have hsd : s^d = 2 := Real.rpow_inv_natCast_pow (by norm_num) (Nat.ne_of_gt (Fin.pos i))
  let v : Space d := fun j => if j = i then 4*R else 0
  have hv : v i = 4*R := by simp [v]
  have he' := copies_hard hR hv hr he
  obtain ⟨ha,hm⟩ := copies_repulsive hb he'
  refine ⟨fun x => copies b v (s • x),shrink_repulsive ha hs hsd,fun x => he' _,?_,?_,?_⟩
  · intro x hx
    apply copies_bound hR hv hr
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hs]
    exact hx.trans_le (le_mul_of_one_le_left (abs_nonneg _) hs₁)
  · exact (shrink (copies b v) hs hsd).trans (by
      change (2:ℝ)⁻¹ * mass (copies b v) = mass b
      rw [hm]
      ring)
  · rw [shrink_energy (copies b v) hs hsd,copies_energy hb hR hv hr]
    ring

end

end MayerRatios
