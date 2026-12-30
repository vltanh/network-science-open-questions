module

public import MayerRatios.SoftVolumeBox

@[expose] public section

namespace MayerRatios.Soft.Ordered

open Filter Finset MeasureTheory Jacobi
open scoped Classical
noncomputable section

variable {f : Space 1 → ℝ} {p : ℝ → ℝ} {r : ℝ}

/-- The transform integrand, extended by zero to negative lengths. -/
def scaled (f : Space 1 → ℝ) (r : ℝ) (p : ℝ → ℝ) (n : ℕ) (L : ℝ) :=
  Gap.tailExp r 0 L * coeff f p n L

def slice (f : Space 1 → ℝ) (r : ℝ) (p : ℝ → ℝ) (n : ℕ) (y L : ℝ) :=
  Gap.tailExp r 0 y * p y * scaled f r (place f p y) n (L-y)

lemma tail_meas (r : ℝ) : Measurable (Gap.tailExp r 0) :=
  (measurable_const.mul measurable_id).exp.indicator measurableSet_Ici

lemma tail_nonneg (r y : ℝ) : 0 ≤ Gap.tailExp r 0 y :=
  Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _

lemma scaled_nonneg (hf : Law f) (hp : Boundary p) (r : ℝ) (n : ℕ) (L : ℝ) :
    0 ≤ scaled f r p n L := by
  refine mul_nonneg (tail_nonneg _ _) (div_nonneg (integral_nonneg fun x => ?_) (by positivity))
  exact mul_nonneg (mul_nonneg (Canon.inside_nonneg _ _) (Canon.boltzmann_range hf.toRepulsive x).1)
    (prod_nonneg fun _ _ => (hp.bounds _).1)

lemma slice_nonneg (hf : Law f) (hp : Boundary p) (r : ℝ) (n : ℕ) (y L : ℝ) :
    0 ≤ slice f r p n y L :=
  mul_nonneg (mul_nonneg (tail_nonneg _ _) (hp.bounds _).1)
    (scaled_nonneg hf (hp.next hf y) r n (L-y))

lemma coeff_after (hf : Law f) (hp : Boundary p) (n : ℕ) :
    Measurable (fun q : ℝ × ℝ => coeff f (place f p q.1) n (q.2-q.1)) := by
  have hj (i : Fin n) :
      Measurable (fun q : (ℝ × ℝ) × (Fin n → Space 1) => q.2 i 0) :=
    (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd)
  have hi : Measurable (fun q : (ℝ × ℝ) × (Fin n → Space 1) =>
      inside (sectionBox (q.1.2-q.1.1)) q.2) := by
    refine Finset.measurable_prod _ fun i _ => ?_
    simp only [Set.indicator, Gap.in_box, Set.mem_Icc]
    exact Measurable.ite ((measurableSet_le measurable_const (hj i)).inter
      (measurableSet_le (hj i) (measurable_fst.snd.sub measurable_fst.fst)))
      measurable_const measurable_const
  have hb : Measurable (boltzmann (ι := Fin n) f) :=
    Finset.measurable_prod _ fun _ _ => measurable_const.sub
      (hf.meas.comp ((measurable_pi_apply _).sub (measurable_pi_apply _)))
  have hm : Measurable (fun q : (ℝ × ℝ) × (Fin n → Space 1) =>
      base f (place f p q.1.1) (q.1.2-q.1.1) q.2) := by
    refine (hi.mul (hb.comp measurable_snd)).mul (Finset.measurable_prod _ fun i _ => ?_)
    exact ((gap_meas hf).comp (hj i)).mul (hp.meas.comp
      (measurable_fst.fst.add ((hj i).max measurable_const)))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.div_const _

lemma slice_meas (hf : Law f) (hp : Boundary p) (r : ℝ) (n : ℕ) :
    Measurable (Function.uncurry (slice f r p n)) :=
  (((tail_meas r).mul hp.meas).comp measurable_fst).mul
    (((tail_meas r).comp (measurable_snd.sub measurable_fst)).mul (coeff_after hf hp n))

lemma combine (f : Space 1 → ℝ) (p : ℝ → ℝ) (r : ℝ) (n : ℕ) (L y : ℝ) :
    Gap.tailExp r 0 L * (step p L y * coeff f (place f p y) n (L-y)) =
      slice f r p n y L := by
  rw [slice, scaled, Gap.tail_value, Gap.tail_value, Gap.tail_value, step]
  by_cases hy : 0 ≤ y
  · rw [ite_eq_left hy]
    by_cases hl : y ≤ L
    · rw [ite_eq_left (hy.trans hl), ite_eq_left (Set.mem_Icc.mpr ⟨hy,hl⟩),
        ite_eq_left (sub_nonneg.mpr hl), mul_mul_mul_comm, ← Real.exp_add]
      rw [show -r*y + -r*(L-y) = -r*L by ring]
    rw [ite_eq_right (show y ∉ Set.Icc (0:ℝ) L from fun q => hl q.2),
      ite_eq_right (mt sub_nonneg.mp hl)]
    simp
  rw [ite_eq_right hy, ite_eq_right (show y ∉ Set.Icc (0:ℝ) L from fun q => hy q.1)]
  simp

lemma split_first (hf : Law f) (hp : Boundary p) (r : ℝ) (n : ℕ) :
    scaled f r p (n+1) = fun L => ∫ y, slice f r p n y L := by
  funext L
  rw [scaled, recurrence hf hp, ← integral_const_mul]
  exact integral_congr_ae (.of_forall (combine f p r n L))

end
end MayerRatios.Soft.Ordered
