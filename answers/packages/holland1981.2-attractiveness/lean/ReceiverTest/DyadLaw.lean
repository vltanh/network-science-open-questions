module

public import ReceiverTest.DirectedDraw

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Matching

variable {n : ℕ}

private lemma binary_law {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → Bool) (p : ℝ)
    (h : μ.real {c | f c = true} = p) (u : Bool) :
    μ.real {c | f c = u} = if u then p else 1-p := by
  cases u with
  | true => exact h
  | false =>
    have he : {c | f c = false} = {c | f c = true}ᶜ := by ext; simp
    rw [he,measureReal_compl (Set.to_countable _).measurableSet,h,probReal_univ]
    rfl

private lemma split_mass (x y b : ℝ) (hx : 0 < x) (hy : 0 < y) (hb : 0 < b)
    (u v : Bool) :
    let p := arcProb x y b
    let q := if u then b*y/(1+b*y) else arcProb y 0 b
    (if u then p else 1-p) * (if v then q else 1-q) = dyadWeight x y b u v := by
  cases u <;> cases v <;> simp [arcProb,dyadWeight] <;> field_simp <;> ring

lemma swapped_weight (x y b : ℝ) (u v : Bool) :
    dyadWeight x y b u v = dyadWeight y x b v u := by
  unfold dyadWeight
  cases u <;> cases v <;> simp <;> ring

variable (x : Fin n → ℝ) (b : ℝ) (hx : ∀ i, 0 < x i ∧ 0 < b)
include hx

private lemma ordered_law (i j : Fin n) (h : i < j) (u v : Bool) :
    (experiment x b).real {w | observation x b w i j = u ∧ observation x b w j i = v} =
      dyadWeight (x i) (x j) b u v := by
  let Y : Cell → Bool := fun c => if u then c.2.2 else baseBit x b j i c
  let q := if u then mutualRate x b j else baseRate x b j i
  have hY : (laws x b (j,i)).real {c | Y c = true} = q := by
    cases u
    · exact (base_event x b hx j i).1
    · exact rare_event x b hx j i
  have he : {w | observation x b w i j = u ∧ observation x b w j i = v} =
      {w | w (i,j) ∈ {c | baseBit x b i j c = u} ∧ w (j,i) ∈ {c | Y c = v}} := by
    ext w
    simp only [Set.mem_ofPred_eq,observation,h,h.not_gt,false_and,true_and,
      ite_false,Y]
    exact and_congr_right fun hu => by rw [hu]
  rw [he,experiment,eval_pair (laws x b) _ _ (directed_ne i j h.ne),
    binary_law _ _ _ (base_event x b hx i j).1,binary_law _ _ _ hY]
  simpa only [baseRate,h,h.not_gt,ite_true,ite_false,q,mutualRate] using
    split_mass (x i) (x j) b (hx i).1 (hx j).1 (hx i).2 u v

lemma cell_dyad (i j : Fin n) (h : i ≠ j) (u v : Bool) :
    (experiment x b).real {w | observation x b w i j = u ∧ observation x b w j i = v} =
      dyadWeight (x i) (x j) b u v := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ordered_law x b hx i j h u v
  rw [swapped_weight,← ordered_law x b hx j i h v u]
  congr 1
  ext; simp [and_comm]

lemma cell_arc (i j : Fin n) (h : i ≠ j) :
    (experiment x b).real {w | observation x b w i j = true} = arcProb (x i) (x j) b := by
  let s := {w | observation x b w i j = true}
  let t := {w | observation x b w j i = true}
  have h₁ : (experiment x b).real (s ∩ t) = dyadWeight (x i) (x j) b true true :=
    cell_dyad x b hx i j h _ _
  have h₂ : (experiment x b).real (s \ t) = dyadWeight (x i) (x j) b true false := by
    rw [← cell_dyad x b hx i j h]
    congr 1
    ext; simp [s,t]
  rw [← show s = {w | observation x b w i j = true} from rfl,
      ← measureReal_inter_add_sdiff (μ := experiment x b) (Set.to_countable t).measurableSet,
      h₁,h₂]
  simp [dyadWeight,arcProb]
  ring

lemma extra_arc (i j : Fin n) (h : i ≠ j) :
    (experiment x b).real {w | observation x b w i j = true ∧ counts w (i,j) = 0} ≤
      max 0 (baseRate x b i j - chance (x i)) + mutualRate x b i * baseRate x b j i := by
  let U := {c : Cell | baseBit x b i j c = true ∧ c.1 = 0}
  let V := {c : Cell | c.2.2 = true}
  let W := {c : Cell | baseBit x b j i c = true}
  let s := {w : Draws n | w (i,j) ∈ U}
  let t := {w : Draws n | w (i,j) ∈ V ∧ w (j,i) ∈ W}
  refine le_trans (measureReal_mono (μ := experiment x b) (s₂ := s ∪ t) ?_) ((measureReal_union_le s t).trans_eq ?_)
  · rintro w ⟨ho,hc⟩
    unfold observation at ho
    split at ho
    next hp => exact Or.inr ⟨ho,hp.2⟩
    · exact Or.inl ⟨ho,hc⟩
  · unfold s t experiment
    rw [eval_event,eval_pair (laws x b) _ _ (directed_ne i j h)]
    exact congrArg₂ (·+·) (base_event x b hx i j).2
      (congrArg₂ (·*·) (rare_event x b hx i j) (base_event x b hx j i).1)

end Matching

end ReceiverTest
