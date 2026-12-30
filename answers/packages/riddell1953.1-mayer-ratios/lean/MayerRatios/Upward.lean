module

public import MayerRatios.RootSymmetry

@[expose] public section

namespace MayerRatios.ShiftRoot

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {ι : Type} {d : ℕ} {f : Space d → ℝ}

def half (i : Fin d) (f : Space d → ℝ) (x : Space d) := if 0 < x i then f x else 0

lemma half_int (hf : Repulsive f) (i : Fin d) : Integrable (half i f) volume :=
  hf.integrable.indicator (measurableSet_lt measurable_const (measurable_pi_apply i))

lemma half_mass (hf : Repulsive f) (i : Fin d) :
    (∫ x, half i f x) = mass f / 2 := by
  have he := Measure.measurePreserving_neg (volume : Measure (Space d))
  have hi := half_int hf i
  have eq : (∫ x, half i f x + half i f (-x)) = mass f := by
    apply integral_congr_ae
    have hn : ∀ᵐ x : Space d, x i ≠ 0 :=
      compl_mem_ae_iff.2 (Measure.pi_hyperplane (α := fun _ : Fin d => ℝ) (fun _ => volume) i 0)
    filter_upwards [hn] with x hx
    rcases hx.lt_or_gt with a|a
    · simp [half,hf.even,a,not_lt.mpr a.le]
    simp [half,a,not_lt.mpr a.le]
  erw [integral_add hi (he.integrable_comp_of_integrable hi),integral_neg_eq_self] at eq
  linarith

variable [Fintype ι]

def score (i : Fin d) (f : Space d → ℝ) (x : ι → Space d) :=
  ∑ t : Tree ι, ∏ j, half i f (t.increments x j)

lemma score_int (hf : Repulsive f) (i : Fin d) : Integrable (score (ι := ι) i f) volume := by
  have h : Integrable (fun y : ι → Space d => ∏ j, half i f (y j)) volume :=
    Integrable.fintype_prod (μ := fun _ : ι => volume) (f := fun _ => half i f)
      (fun _ => half_int hf i)
  exact integrable_finsetSum _ fun t _ => (incrementsPreserve t d).integrable_comp_of_integrable h

lemma score_mass (ι : Type) [Fintype ι] (hf : Repulsive f) (i : Fin d) :
    (∫ x : ι → Space d, score i f x) =
      (∑' _t : Tree ι, (1:ℝ))*(mass f / 2)^Fintype.card ι := by
  let g := fun y : ι → Space d => ∏ j, half i f (y j)
  have h : Integrable g volume :=
    Integrable.fintype_prod (μ := fun _ : ι => volume) (f := fun _ => half i f)
      (fun _ => half_int hf i)
  have hei (t : Tree ι) : (∫ x : ι → Space d, g (t.increments x)) = (mass f/2)^Fintype.card ι := by
    have he := incrementsPreserve t d
    rw [← integral_map he.measurable.aemeasurable (by rw [he.map_eq]; exact h.aestronglyMeasurable),
      he.map_eq]
    unfold g
    erw [integral_fintype_prod_eq_prod (μ := fun _ : ι => (volume : Measure (Space d))) (fun _ => half i f)]
    simp [half_mass hf,div_pow]
  rw [tsum_fintype,sum_mul]
  unfold score
  erw [integral_finsetSum _ fun t _ => (incrementsPreserve t d).integrable_comp_of_integrable h]
  exact sum_congr rfl fun t _ => (hei t).trans (one_mul _).symm


omit [Fintype ι] in
private lemma path_above (i : Fin d) (x : ι → Space d) (t : Tree ι)
    (ht : ∀ j, 0 < t.increments x j i) (j : ι) : 0 < x j i := by
  have h (k : ℕ) (j : ι) (hk : t.depth j = k) : 0 < x j i := by
    induction k using Nat.strong_induction_on generalizing j with
    | ind k ih =>
      have hs := ht j
      simp only [Tree.increments,Pi.sub_apply,sub_pos] at hs
      cases he : t.parent j with
      | none => simpa [he,pinned] using hs
      | some l =>
        have hh := t.level_step j
        rw [he,Tree.level_some] at hh
        exact (ih _ (by omega : t.depth l < k) l rfl).trans (by simpa [pinned,he] using hs)
  exact h _ j rfl

lemma score_vanish (i : Fin d) (x : ι → Space d) (h : ¬ ∀ j, 0 < x j i) :
    score i f x = 0 := by
  refine sum_eq_zero fun t _ => ?_
  have h' : ¬ ∀ j, 0 < t.increments x j i := fun ht => h (path_above i x t ht)
  obtain ⟨j,hj⟩ := not_forall.mp h'
  exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

lemma least_sum (i : Fin d) (x : ι → Space d) (hx : Function.Injective fun v => pinned x v i) :
    ∃ y : ι → Space d, Function.Injective (fun v => pinned y v i) ∧ (∀ j, 0 < y j i) ∧
      (∑ p : Option ι, score i f (reroot p d x)) = score i f y ∧
      ∀ g : Space d → ℝ, Repulsive g → connectedKernel ι g y = connectedKernel ι g x := by
  obtain ⟨p,_,hp⟩ := exists_min_image univ (fun v => pinned x v i) univ_nonempty
  refine ⟨reroot p d x,?_,?_,?_,fun g hg => kernel_swap hg p x⟩
  · intro a b he
    simp only [pinned_reroot,Pi.sub_apply,sub_left_inj] at he
    exact (Equiv.swap none p).injective (hx he)
  · intro j
    change 0 < pinned (reroot p d x) (some j) i
    rw [pinned_reroot,Pi.sub_apply,sub_pos]
    exact lt_of_le_of_ne (hp _ (mem_univ _)) (fun e =>
      (show (none : Option ι) ≠ some j by simp) ((Equiv.swap none p).injective
        ((Equiv.swap_apply_left none p).trans (hx e))))
  · refine sum_eq_single_of_mem p (mem_univ _) fun q _ hn => score_vanish _ _ ?_
    intro h
    obtain ⟨j,hj⟩ : ∃ j, Equiv.swap none q (some j) = p := by
      cases he : Equiv.swap none q p with
      | none => exact (hn (by simpa using congrArg (Equiv.swap none q) he.symm)).elim
      | some j => exact ⟨j,by rw [← he,Equiv.swap_apply_self]⟩
    have he : 0 < pinned (reroot q d x) (some j) i := h j
    rw [pinned_reroot,hj,Pi.sub_apply,sub_pos] at he
    exact (hp q (mem_univ _)).not_gt he

lemma total_int (ι : Type) [Fintype ι] (hf : Repulsive f) (i : Fin d) :
    Integrable (fun x : ι → Space d => ∑ p, score i f (reroot p d x)) volume :=
  integrable_finsetSum _ fun p _ => (preserves p d).integrable_comp_of_integrable (score_int hf i)

lemma total_mass (ι : Type) [Fintype ι] (hf : Repulsive f) (i : Fin d) :
    (∫ x : ι → Space d, ∑ p, score i f (reroot p d x)) =
      ((∑' _t : Tree ι, (1:ℝ))*(Fintype.card ι+1:ℝ))*(mass f/2)^Fintype.card ι := by
  have hi := score_int (ι := ι) hf i
  have hh (p : Option ι) : (∫ x, score i f (reroot p d x)) = ∫ x : ι → Space d, score i f x := by
    have he := preserves p d
    rw [← integral_map he.measurable.aemeasurable (by rw [he.map_eq]; exact hi.aestronglyMeasurable),
      he.map_eq]
  erw [integral_finsetSum _ fun p _ => (preserves p d).integrable_comp_of_integrable hi]
  simp only [Function.comp_apply,hh,sum_const,card_univ,nsmul_eq_mul,Fintype.card_option,
    Nat.cast_add,Nat.cast_one,score_mass ι hf i]
  ring

end
end MayerRatios.ShiftRoot
