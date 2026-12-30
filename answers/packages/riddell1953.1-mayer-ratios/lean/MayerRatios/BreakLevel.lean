module

public import MayerRatios.Cavity
public import MayerRatios.Graft

@[expose] public section

namespace MayerRatios.Break

open Filter Topology Finset MeasureTheory MayerRatios.Tree MayerRatios.Graft
open scoped Classical
noncomputable section

variable {ι κ : Type} {d : ℕ}

/-- At a splittable level one vertex has maximum priority and receives all edges
from the next level. The terminal level is splittable. -/
def Stop (t : Tree ι) (z : ι → Draw d) (l : ℕ) : Prop :=
  ∃ v, (t.depth v = l ∧ ∀ i, t.depth i = l+1 → t.parent i = some v) ∧
    ∀ i, t.depth i = l → (z i).2 ≤ (z v).2

def First (t : Tree ι) (z : ι → Draw d) (l : ℕ) : Prop :=
  Stop t z l ∧ ∀ k, k < l → ¬ Stop t z k

/-- An irreducible block has no split before its last level. -/
def Irred (t : Tree ι) (z : ι → Draw d) : Prop :=
  ∀ i, ∀ k, k < t.depth i → ¬ Stop t z k

lemma first_unique {t : Tree ι} {z : ι → Draw d} {k l : ℕ}
    (hk : First t z k) (hl : First t z l) : k = l :=
  le_antisymm (le_of_not_gt fun h => hk.2 _ h hl.1) (le_of_not_gt fun h => hl.2 _ h hk.1)

lemma first_exists [Fintype ι] [Nonempty ι] (t : Tree ι) (z : ι → Draw d) :
    ∃ l, First t z l := by
  obtain ⟨v,_,hv⟩ := exists_max_image univ t.depth univ_nonempty
  let W := univ.filter fun i => t.depth i = t.depth v
  obtain ⟨r,hr,h⟩ := exists_max_image W (fun i => (z i).2)
    ⟨v,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have he : ∃ l, Stop t z l := by
    refine ⟨t.depth v,r,⟨(mem_filter.mp hr).2,fun i hi => ?_⟩,fun i hi =>
      h i (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩
    have := hv i (mem_univ _)
    omega
  exact ⟨Nat.find he,Nat.find_spec he,fun _ hk => Nat.find_min he hk⟩

lemma stop_relabel (e : ι ≃ κ) (t : Tree ι) (z : ι → Draw d) (w : κ → Draw d)
    (hz : ∀ i, w (e i) = z i) (l : ℕ) :
    Stop (relabel e t) w l ↔ Stop t z l := by
  refine (e.exists_congr fun v => ?_).symm
  simp only [depth_relabel]
  refine and_congr (and_congr_right fun _ => e.forall_congr fun i => ?_)
    (e.forall_congr fun i => ?_)
  · have h : (t.parent i).map e = some (e v) ↔ t.parent i = some v :=
      by simp [Option.map_eq_some_iff]
    simp only [depth_relabel,parent_relabel,h]
  · simp only [depth_relabel,hz]

lemma irred_relabel (e : ι ≃ κ) (t : Tree ι) (z : ι → Draw d) (w : κ → Draw d)
    (hz : ∀ i, w (e i) = z i) :
    Irred (relabel e t) w ↔ Irred t z := by
  refine (e.forall_congr fun i => ?_).symm
  simp only [depth_relabel,stop_relabel e t z w hz]

lemma stop_meas [Fintype ι] (t : Tree ι) (l : ℕ) :
    MeasurableSet {z : ι → Draw d | Stop t z l} := by
  have mc (p : Prop) : MeasurableSet {_z : ι → Draw d | p} := by
    by_cases h : p <;> simp [h]
  unfold Stop
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun v => ?_
  rw [Set.ofPred_and,Set.ofPred_forall]
  refine (mc _).inter (MeasurableSet.iInter fun i => ?_)
  by_cases h : t.depth i = l
  · simp only [h,true_implies]
    exact measurableSet_le (measurable_pi_apply i).snd (measurable_pi_apply v).snd
  · simp [h]

lemma irred_meas [Fintype ι] (t : Tree ι) :
    MeasurableSet {z : ι → Draw d | Irred t z} := by
  unfold Irred
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun k => ?_
  by_cases h : k < t.depth i
  · simp only [h,true_implies]
    exact (stop_meas t k).compl
  · simp [h]

end
end MayerRatios.Break
