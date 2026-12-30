module

public import MayerRatios.Defs
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace CycleMixed

variable {d : ℕ} {F h : Space d → ℝ}

def overlap (h F : Space d → ℝ) (x : Space d) := ∫ b, h b * F (b+x)

lemma overlap_nonneg (hh : Repulsive h) (hF : Repulsive F) (x : Space d) :
    0 ≤ overlap h F x :=
  integral_nonneg fun _ => mul_nonneg (hh.nonneg _) (hF.nonneg _)

lemma overlap_le (hh : Repulsive h) (hF : Repulsive F) (x : Space d) :
    overlap h F x ≤ mass h := by
  have hm : Measurable (fun b => h b * F (b+x)) :=
    hh.meas.mul (hF.meas.comp (measurable_id.add_const _))
  have hb (b) : h b * F (b+x) ≤ h b :=
    mul_le_of_le_one_right (hh.nonneg b) (hF.le_one _)
  have hi := hh.integrable.mono_nonneg hm.aestronglyMeasurable
    (.of_forall fun b => mul_nonneg (hh.nonneg b) (hF.nonneg _)) (.of_forall hb)
  exact integral_mono hi hh.integrable hb

lemma overlap_meas (hh : Repulsive h) (hF : Repulsive F) :
    Measurable (overlap h F) := by
  have hm : Measurable (fun p : Space d × Space d => h p.2 * F (p.2+p.1)) :=
    (hh.meas.comp measurable_snd).mul (hF.meas.comp (measurable_snd.add measurable_fst))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- Total mass of a correlation by translation invariance and Fubini. -/
lemma overlap_int (hh : Repulsive h) (hF : Repulsive F) :
    Integrable (overlap h F) volume ∧ (∫ x, overlap h F x) = mass h * mass F := by
  let w (b x : Space d) := h b * F (b+x)
  have hm : Measurable (Function.uncurry w) :=
    (hh.meas.comp measurable_fst).mul (hF.meas.comp (measurable_fst.add measurable_snd))
  have he (b : Space d) : (∫ x, w b x) = h b * mass F := by
    unfold w mass
    rw [integral_const_mul,integral_add_left_eq_self]
  have hi : Integrable (Function.uncurry w) (volume.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · exact .of_forall fun b => (hF.integrable.comp_add_left b).const_mul (h b)
    refine (hh.integrable.mul_const (mass F)).congr (.of_forall fun b => ?_)
    refine (he b).symm.trans (integral_congr_ae (.of_forall fun x => ?_))
    exact (Real.norm_of_nonneg (mul_nonneg (hh.nonneg b) (hF.nonneg (b+x)))).symm
  refine ⟨hi.integral_prod_right,?_⟩
  change (∫ x, ∫ b, w b x) = _
  rw [← integral_integral_swap hi]
  simp_rw [he]
  exact integral_mul_const _ _

lemma bounded_square {f : Space d → ℝ} {M : ℝ} (hf : Integrable f volume)
    (hp : ∀ x, 0 ≤ f x) (hM : ∀ x, f x ≤ M) :
    Integrable (fun x => f x ^ 2) volume ∧ (∫ x, f x^2) ≤ M * (∫ x, f x) := by
  have h (x) : f x^2 ≤ M * f x := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hM x) (hp x)
  have hi := (hf.const_mul M).mono_nonneg (hf.aestronglyMeasurable.pow 2)
    (.of_forall fun x => sq_nonneg (f x)) (.of_forall h)
  exact ⟨hi,(integral_mono hi (hf.const_mul M) h).trans_eq (integral_const_mul _ _)⟩

lemma overlap_square (hh : Repulsive h) (hF : Repulsive F) :
    Integrable (fun x => overlap h F x ^ 2) volume ∧
      (∫ x, overlap h F x ^ 2) ≤ mass h * (mass h * mass F) := by
  obtain ⟨hi,he⟩ := overlap_int hh hF
  rw [← he]
  exact bounded_square hi (overlap_nonneg hh hF) (overlap_le hh hF)

private lemma two_mem {f : Space d → ℝ} (hf : Measurable f)
    (hs : Integrable (fun x => f x^2) volume) : MemLp f (ENNReal.ofReal 2) volume := by
  rw [← integrable_norm_rpow_iff hf.aestronglyMeasurable (by norm_num) (by simp)]
  simpa only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2),Real.rpow_two,
    Real.norm_eq_abs,sq_abs] using hs

lemma square_bound {f g : Space d → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    (hf₂ : Integrable (fun x => f x^2) volume) (hg₂ : Integrable (fun x => g x^2) volume) :
    (∫ x, f x * g x) ≤ Real.sqrt ((∫ x, f x^2)*(∫ x, g x^2)) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall hf₀) (.of_forall hg₀) (two_mem hf hf₂) (two_mem hg hg₂)
  rw [Real.sqrt_mul (integral_nonneg (fun _ => sq_nonneg _)),Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow]
  simpa only [Real.rpow_two] using h

end CycleMixed

open CycleMixed

/-- Additive energy is positive at positive mass. -/
theorem energyPos {d : ℕ} {h : Space d → ℝ} (hh : Repulsive h) :
    0 < energy h := by
  obtain ⟨_,he⟩ := overlap_int hh hh
  have hp : 0 < mass h := hh.pos
  have hn : 0 ≤ fun x => overlap h h x ^ 2 := fun _ => sq_nonneg _
  refine lt_of_le_of_ne (integral_nonneg hn) ?_
  intro hz
  have hs := (integral_eq_zero_iff_of_nonneg hn (overlap_square hh hh).1).mp hz.symm
  have he' : (∫ x, overlap h h x) = 0 := by
    refine (integral_congr_ae (g := fun _ => 0) ?_).trans (integral_zero _ _)
    filter_upwards [hs] with x hx
    exact sq_eq_zero_iff.mp hx
  exact (mul_pos hp hp).ne' (he.symm.trans he')

namespace CycleMixed

variable {d : ℕ} {F h : Space d → ℝ}

private lemma swap {f g L : Space d → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) (hL : Repulsive L)
    (p : Space d → Space d → Space d) (hp : Measurable (Function.uncurry p)) :
    (∫ x, f x * (∫ y, g y * L (p x y))) = ∫ y, g y * (∫ x, f x * L (p x y)) := by
  let w (x y : Space d) := f x * g y * L (p x y)
  have hi : Integrable (Function.uncurry w) (volume.prod volume) := by
    have hm := hf.mul_prod hg
    refine hm.mono (hm.aestronglyMeasurable.mul
      (hL.meas.comp hp).aestronglyMeasurable) (.of_forall fun z => ?_)
    change ‖f z.1 * g z.2 * L (p z.1 z.2)‖ ≤ ‖f z.1 * g z.2‖
    rw [norm_mul,Real.norm_of_nonneg (hL.nonneg _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (hL.le_one _)
  calc
    _ = ∫ x, ∫ y, w x y := by
      apply integral_congr_ae
      exact .of_forall fun x => by simp only [w,mul_assoc,integral_const_mul]
    _ = ∫ y, ∫ x, w x y := integral_integral_swap hi
    _ = _ := by
      refine integral_congr_ae (.of_forall fun y => ?_)
      dsimp only
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x => by unfold w; ring)

private lemma inner (hh : Repulsive h) (hF : Repulsive F) (b : Space d) :
    (∫ x, overlap h F x * F (b+x)) = ∫ t, overlap F F t * h (b+t) := by
  calc
    _ = ∫ x, F (b+x) * (∫ c, h c * F (c+x)) :=
      integral_congr_ae (.of_forall fun _ => mul_comm _ _)
    _ = ∫ c, h c * (∫ x, F (b+x) * F (c+x)) :=
      swap (hF.integrable.comp_add_left b) hh.integrable hF
        (fun x c => c+x) (measurable_snd.add measurable_fst)
    _ = _ := by
      rw [← integral_add_left_eq_self (fun c => h c * (∫ x, F (b+x) * F (c+x))) b]
      refine integral_congr_ae (.of_forall fun t => ?_)
      dsimp only
      rw [mul_comm (h (b+t))]
      refine congrArg (· * h (b+t)) ?_
      unfold overlap
      rw [← integral_add_left_eq_self (fun y => F y * F (y+t)) b]
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      rw [add_right_comm b t x]

/-- Squaring a mixed correlation integrates to the product of the autocorrelations. -/
lemma square_identity (hh : Repulsive h) (hF : Repulsive F) :
    (∫ x, overlap h F x ^ 2) = ∫ t, overlap h h t * overlap F F t := by
  calc
    _ = ∫ x, overlap h F x * (∫ b, h b * F (b+x)) :=
      integral_congr_ae (.of_forall fun _ => sq _)
    _ = ∫ b, h b * (∫ x, overlap h F x * F (b+x)) :=
      swap (overlap_int hh hF).1 hh.integrable hF
        (fun x b => b+x) (measurable_snd.add measurable_fst)
    _ = ∫ b, h b * (∫ t, overlap F F t * h (b+t)) := by simp_rw [inner hh hF]
    _ = ∫ t, overlap F F t * (∫ b, h b * h (b+t)) :=
      swap hh.integrable (overlap_int hF hF).1 hh
        (fun b t => b+t) (measurable_fst.add measurable_snd)
    _ = _ := integral_congr_ae (.of_forall fun _ => mul_comm _ _)

lemma square_energy (hh : Repulsive h) (hF : Repulsive F) {C : ℝ} (hc : mass F ≤ C) :
    (∫ x, overlap h F x ^ 2) ≤ Real.sqrt (energy h * C^3) := by
  obtain ⟨hi,hb⟩ := overlap_square hF hF
  have hm : 0 < mass F := hF.pos
  rw [square_identity hh hF]
  refine (square_bound (overlap_meas hh hh) (overlap_meas hF hF)
    (overlap_nonneg hh hh) (overlap_nonneg hF hF) (overlap_square hh hh).1 hi).trans ?_
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (energyPos hh).le)
  refine hb.trans ((le_of_eq ?_).trans (pow_le_pow_left₀ hm.le hc 3))
  ring

end CycleMixed

/-- Uniform bound on a mixed triangle, also after translation of a vertex. -/
theorem mixedTriangle {d : ℕ} {F h : Space d → ℝ} (hF : Repulsive F) (hh : Repulsive h)
    {C : ℝ} (hc : mass F ≤ C) (v : Space d) :
    (∫ u, F u * (∫ b, h b * F (u + v + b))) ≤
      Real.sqrt (C * Real.sqrt (energy h * C^3)) := by
  obtain ⟨hi,hb⟩ := bounded_square hF.integrable hF.nonneg hF.le_one
  have hF₂ : (∫ x, F x^2) ≤ C := by rw [one_mul] at hb; exact hb.trans hc
  have hc₀ : 0 < C := (show 0 < mass F from hF.pos).trans_le hc
  let g := fun u => overlap h F (u+v)
  have hg : Measurable g := (overlap_meas hh hF).comp (measurable_id.add_const v)
  have hg₀ (u) : 0 ≤ g u := overlap_nonneg hh hF _
  have hg₂ : Integrable (fun u => g u^2) volume :=
    (overlap_square hh hF).1.comp_add_right v
  have he : (∫ u, g u^2) ≤ Real.sqrt (energy h * C^3) := by
    exact (integral_add_right_eq_self (fun t => overlap h F t ^ 2) v).le.trans
      (square_energy hh hF hc)
  have eq (u : Space d) : (∫ b, h b * F (u+v+b)) = g u := by
    unfold g overlap
    simp_rw [add_comm (u+v)]
  simp_rw [eq]
  refine (square_bound hF.meas hg hF.nonneg hg₀ hi hg₂).trans ?_
  exact Real.sqrt_le_sqrt (mul_le_mul hF₂ he (integral_nonneg fun _ => sq_nonneg _) hc₀.le)

end
end MayerRatios
