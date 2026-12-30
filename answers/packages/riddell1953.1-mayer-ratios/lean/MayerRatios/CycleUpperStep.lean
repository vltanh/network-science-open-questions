module

public import MayerRatios.Vary

@[expose] public section

namespace MayerRatios.Variation.LastStep

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d k : ℕ} {ι : Type} {F h : Space d → ℝ} {D : ℝ}

def overlap (F h : Space d → ℝ) (v : Space d) := ∫ b, h b * F (v + b)

lemma measurable_overlap (hF : Repulsive F) (hh : Repulsive h) : Measurable (overlap F h) := by
  have h₁ : Measurable (fun p : Space d × Space d => h p.2 * F (p.1 + p.2)) :=
    (hh.meas.comp measurable_snd).mul (hF.meas.comp (measurable_fst.add measurable_snd))
  exact (h₁.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

lemma overlap_int (hF : Repulsive F) (hh : Repulsive h) (v : Space d) :
    Integrable (fun b => h b * F (v + b)) volume := by
  refine hh.integrable.mul_bdd (c := 1)
    (hF.meas.comp (measurable_const.add measurable_id)).aestronglyMeasurable
    (.of_forall fun b => ?_)
  rw [Real.norm_of_nonneg (hF.nonneg _)]
  exact hF.le_one _

lemma norm_overlap (hF : Repulsive F) (hh : Repulsive h) (v : Space d) :
    ‖overlap F h v‖ ≤ mass h := by
  have hp : 0 ≤ overlap F h v := integral_nonneg fun b => mul_nonneg (hh.nonneg b) (hF.nonneg _)
  rw [Real.norm_of_nonneg hp]
  exact integral_mono (overlap_int hF hh v) hh.integrable fun b =>
    mul_le_of_le_one_right (hh.nonneg b) (hF.le_one _)

def reach (t : Tree ι) (y : ι → Space d) (v : Option ι) :=
  t.point (fun j => (y j,0)) v

lemma reach_meas (t : Tree ι) (v : Option ι) :
    Measurable (fun y : ι → Space d => reach t y v) :=
  (t.point_meas v).comp (Measurable.of_eval fun j =>
    (measurable_pi_apply j).prodMk measurable_const)

lemma reach_step (t : Tree ι) (y : ι → Space d) (j : ι) :
    reach t y (some j) = y j + reach t y (t.parent j) :=
  (t.point_step _ j).trans (add_comm _ _)

/-- The displacement into a vertex does not affect the position of its parent. -/
lemma reach_parent (t : Tree ι) (j : ι) {x y : ι → Space d} (h : ∀ i, i ≠ j → x i = y i) :
    reach t x (t.parent j) = reach t y (t.parent j) := by
  suffices aux : ∀ n, n < t.depth j → ∀ v, t.level v = n → reach t x v = reach t y v from
    aux _ (by rw [t.level_step j]; omega) _ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn v hv
    cases v with
    | none => rfl
    | some i =>
      have hij : i ≠ j := by
        rintro rfl
        rw [Tree.level_some] at hv
        omega
      rw [Tree.level_some,t.level_step] at hv
      rw [reach_step,reach_step,h i hij,ih _ (by omega) (by omega) (t.parent i) rfl]

def marked (F h : Space d → ℝ) (t : Tree (Fin k)) (j : Fin k) (y : Fin k → Space d) :=
  (∏ i, F (y i)) * overlap F h (reach t y (some j))

lemma marked_int (hF : Repulsive F) (hh : Repulsive h) (t : Tree (Fin k)) (j : Fin k) :
    Integrable (marked F h t j) volume := by
  have hi : Integrable (fun y : Fin k → Space d => ∏ i, F (y i)) volume :=
    Integrable.fintype_prod (μ := fun _ => volume) (f := fun _ => F) (fun _ => hF.integrable)
  exact hi.mul_bdd (c := mass h)
    ((measurable_overlap hF hh).comp (reach_meas t (some j))).aestronglyMeasurable
    (.of_forall fun y => norm_overlap hF hh _)

private lemma split_mark (F h : Space d → ℝ) (t : Tree (Fin (k+1))) (j : Fin (k+1))
    (x : Fin k → Space d) (u : Space d) :
    let fill := fun v : Space d => j.insertNth (α := fun _ => Space d) v x
    marked F h t j (fill u) =
      (∏ i, F (x i)) * (F u * overlap F h (u + reach t (fill 0) (t.parent j))) := by
  intro fill
  have he : reach t (fill u) (t.parent j) = reach t (fill 0) (t.parent j) := by
    apply reach_parent
    intro i hi
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hi
    simp only [fill,Fin.insertNth_apply_succAbove]
  rw [marked,reach_step,he,Fin.prod_univ_succAbove _ j]
  simp only [fill,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  ring

private lemma integrate_last (hF : Repulsive F) (hh : Repulsive h)
    (hD : ∀ v, (∫ u, F u * overlap F h (u + v)) ≤ D)
    (t : Tree (Fin (k+1))) (j : Fin (k+1)) :
    (∫ y, marked F h t j y) ≤ (mass F)^k * D := by
  let E := (MeasurableEquiv.piFinSuccAbove (fun _ => Space d) j).symm
  have he : MeasurePreserving E (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ => Space d) j).symm
  have hi := he.integrable_comp_of_integrable (marked_int hF hh t j)
  have hr : Integrable (fun x : Fin k → Space d => ∏ i, F (x i)) volume :=
    Integrable.fintype_prod (μ := fun _ => volume) (f := fun _ => F) (fun _ => hF.integrable)
  have hm : (∫ x : Fin k → Space d, ∏ i, F (x i)) = (mass F)^k := by
    erw [integral_fintype_prod_eq_prod (μ := fun _ : Fin k => (volume : Measure (Space d)))
      (fun _ => F)]
    rw [prod_const,card_univ,Fintype.card_fin,mass]
  rw [← he.integral_comp' (marked F h t j),← hm,← integral_mul_const]
  refine le_trans (integral_prod_symm _ hi).le
    (integral_mono hi.integral_prod_right (hr.mul_const D) fun x => ?_)
  change (∫ u, marked F h t j (j.insertNth (α := fun _ => Space d) u x)) ≤ _
  simp_rw [split_mark]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hD _) (prod_nonneg fun _ _ => hF.nonneg _)

lemma cost (hF : Repulsive F) (hh : Repulsive h)
    (hD : ∀ v, (∫ u, F u * overlap F h (u + v)) ≤ D)
    (t : Tree (Fin k)) (j : Fin k) :
    (∫ y, marked F h t j y) ≤ (mass F)^(k-1) * D := by
  cases k with
  | zero => exact Fin.elim0 j
  | succ k => exact integrate_last hF hh hD t j

end
end MayerRatios.Variation.LastStep
