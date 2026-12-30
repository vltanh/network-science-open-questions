module

public import MayerRatios.FrontGrand
public import MayerRatios.FrontBasic
public import MayerRatios.RootSymmetry
public import MayerRatios.Canon

@[expose] public section

namespace MayerRatios.Front

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d n m : ℕ} {f a b v : Space d → ℝ} {M s t : ℝ} {A B : Set (Space d)}

open Shore

abbrev Sites (d n : ℕ) := Option (Fin n) → Space d

def everywhere (f : Space d → ℝ) (X : Sites d n) :=
  pinnedK f (X none) (fun j => X (some j))

def marked (f a b : Space d → ℝ) (i : Option (Fin n)) (X : Sites d n) :=
  everywhere f X * ∏ j, if j = i then b (X j) else a (X j)

lemma everywhere_swap (hf : Repulsive f) (i : Option (Fin n)) (X : Sites d n) :
    everywhere f (X ∘ Equiv.swap none i) = everywhere f X := by
  have h (j) : pinned (fun j => X (some j) - X none) j = X j - X none := by
    cases j <;> simp [pinned]
  have he : (fun j => X (Equiv.swap none i (some j)) - X (Equiv.swap none i none)) =
      ShiftRoot.reroot i d (fun j => X (some j) - X none) := by
    funext j
    rw [← show pinned (ShiftRoot.reroot i d (fun j => X (some j) - X none)) (some j) =
      ShiftRoot.reroot i d (fun j => X (some j) - X none) j from rfl,
      ShiftRoot.pinned_reroot,h,h,Equiv.swap_apply_left,sub_sub_sub_cancel_right]
    congr! 4
  simp only [everywhere,pinnedK,Function.comp_apply,he,ShiftRoot.kernel_swap hf]

lemma same_mark (hf : Repulsive f) (a b : Space d → ℝ) (i : Option (Fin n)) :
    (∫ X, marked f a b i X) = ∫ X, marked (n:=n) f a b none X := by
  let e := Equiv.swap none i
  refine Canon.relabel e _ _ fun X Y he => ?_
  have he' : Y ∘ e = X := funext he
  have hk : everywhere f Y = everywhere f X := by rw [← he',everywhere_swap hf]
  rw [marked,marked,hk]
  congr 1
  refine (Fintype.prod_equiv e _ _ fun j => ?_).symm
  have hi : e j = none ↔ j = i := by rw [← show e i = none from Equiv.swap_apply_right _ _,e.injective.eq_iff]
  simp only [he,hi]

lemma marked_all (f a : Space d → ℝ) (i : Option (Fin n)) (X : Sites d n) :
    marked f a a i X = (-1:ℝ)^n * Activity.cluster f a X := by
  simp only [marked,everywhere,pinnedK,ite_self,Activity.cluster,Activity.inside]
  ring

lemma marked_int (hf : Repulsive f) (ha : Field a) (hb : Field b) (hle : b ≤ a)
    (i : Option (Fin n)) : Integrable (marked f a b i) := by
  refine ((Activity.cluster_int (Fin n) hf ha.int).const_mul ((-1:ℝ)^n)).mono' ?_ (.of_forall fun X => ?_)
  · have h : Measurable (fun X : Sites d n => everywhere f X) :=
      measurable_const.mul ((Box.measurable_kernel hf).comp (Measurable.of_eval fun j =>
        (measurable_pi_apply (some j)).sub (measurable_pi_apply none)))
    refine (h.mul (Finset.measurable_prod _ fun j _ => ?_)).aestronglyMeasurable
    by_cases hj : j = i
    · simp only [hj,↓reduceIte]
      exact hb.meas.comp (measurable_pi_apply i)
    · simp only [hj,↓reduceIte]
      exact ha.meas.comp (measurable_pi_apply j)
  change ‖_‖ ≤ (-1:ℝ)^n * Activity.cluster f a X
  rw [← marked_all f a i X,marked,marked,Real.norm_of_nonneg]
  · refine mul_le_mul_of_nonneg_left (prod_le_prod₀ ?_ ?_) (k_nonneg hf _ _)
    · intro j _
      split <;> first | apply ha.nonneg | apply hb.nonneg
    · intro j _
      simp only [ite_self]
      split
      · apply hle
      · exact le_rfl
  exact mul_nonneg (k_nonneg hf _ _) (prod_nonneg fun j _ => by
    split <;> first | apply ha.nonneg | apply hb.nonneg)

lemma pin_mark (hf : Repulsive f) (ha : Field a) (hb : Field b) (hle : b ≤ a) (n : ℕ) :
    (∫ X, marked (n:=n) f a b none X) = n.factorial * ∫ x, b x * atRoot f a x n := by
  let e := (MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin n) => Space d)).symm
  have he : MeasurePreserving e (volume.prod volume) volume :=
    ⟨e.measurable,Measure.pi_map_piOptionEquivProd (fun _ => volume)⟩
  have hi := (he.integrable_comp_emb e.measurableEmbedding).mpr
    (marked_int (n:=n) hf ha hb hle none)
  change Integrable (fun p => marked f a b none (e p)) (volume.prod volume) at hi
  rw [← he.integral_comp e.measurableEmbedding,integral_prod_symm _ hi,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [atRoot,← mul_div_assoc,mul_div_cancel₀ _ (by positivity),← integral_const_mul]
  refine integral_congr_ae (.of_forall fun Y => ?_)
  dsimp only
  simp only [marked,everywhere,Fintype.prod_option,↓reduceIte,reduceCtorEq]
  change pinnedK f x Y * (b x * ∏ i, a (Y i)) = _
  ring

lemma all_mark (hf : Repulsive f) (ha : Field a) (n : ℕ) :
    (∫ X, marked (n:=n) f a a none X) = (n+1).factorial * linked f a (n+1) := by
  rw [pin_mark hf ha ha le_rfl,linked,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

lemma signed_eq (hf : Repulsive f) (ha : Field a) :
    signed f a = Activity.connected f a := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    have hm := all_mark hf ha n
    simp only [marked_all,integral_const_mul] at hm
    rw [signed,Activity.connected,eq_div_iff (by positivity)]
    calc
      _ = (-1:ℝ)^n * ((n+1).factorial * linked f a (n+1)) := by ring
      _ = _ := by rw [← hm,← mul_assoc,← mul_pow]; norm_num

lemma rates (hf : Repulsive f) (ha : Field a) :
    LogRates (Fields.coeff f a) (fun j => (j+1:ℝ) * signed f a (j+1)) := by
  rw [signed_eq hf ha]
  exact Activity.gas_logRates hf ha.int

end
end MayerRatios.Front
