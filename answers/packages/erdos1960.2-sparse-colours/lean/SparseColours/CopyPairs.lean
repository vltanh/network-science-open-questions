module

public import SparseColours.Planted

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V] {n m k l : ℕ} {S T U : Pattern V} {z : Word V}

lemma test_sum {I : Type} (s : Finset I) (f : Word V → I → ℝ) (m : ℕ) :
    testMean m (fun z => ∑ i ∈ s, f z i) = ∑ i ∈ s, testMean m (fun z => f z i) :=
  draws_sum s (fun x i => f (x.map key) i) _ _

lemma copy_mean (hv : validEdges S) (hn : 2 ≤ Fintype.card V) (hm : S.card ≤ m) :
    testMean m (copyWeight S) = edgeMean V m S.card := by
  have := pair_nonempty hn
  simpa only [mul_one,testMean,draws_const] using plant hv (fun _ => 1) hm

omit [Fintype V] in
lemma old_weight (T S : Pattern V) :
    copyWeight T S.val = if T ⊆ S then 1 else 0 := by
  by_cases ht : T ⊆ S
  · rw [ite_eq_left ht]
    exact prod_eq_one fun a ha => by
      rw [Multiset.count_eq_one_of_mem S.nodup (ht ha),Nat.cast_one]
  rw [ite_eq_right ht]
  obtain ⟨a,ha,hb⟩ := not_subset.mp ht
  exact prod_eq_zero ha (by rw [Multiset.count_eq_zero.mpr hb,Nat.cast_zero])

omit [Fintype V] in
lemma old_split (T S : Pattern V) (z : Word V) :
    copyWeight T (S.val+z) =
      ∑ U ∈ S.powerset, (if U ⊆ T then (1:ℝ) else 0) * copyWeight (T \ U) z := by
  unfold copyWeight
  simp only [Multiset.count_add,Nat.cast_add]
  rw [Finset.prod_add]
  change ∑ U ∈ T.powerset, copyWeight U S.val * copyWeight (T \ U) z = _
  simp only [old_weight,ite_mul,one_mul,zero_mul,← sum_filter]
  have he : {U ∈ T.powerset | U ⊆ S} = {U ∈ S.powerset | U ⊆ T} := by
    ext U; simp [and_comm]
  rw [he]
  rfl

lemma pair_mean (hs : validEdges S) (ht : validEdges T) (hn : 2 ≤ Fintype.card V)
    (hm : S.card+T.card ≤ m) :
    testMean m (fun z => copyWeight S z * copyWeight T z) =
      edgeMean V m S.card * ∑ U ∈ S.powerset, (if U ⊆ T then (1:ℝ) else 0) *
        edgeMean V (m-S.card) (T.card-U.card) := by
  rw [plant hs _ (by omega)]
  simp only [old_split,test_sum]
  congr 1
  apply sum_congr rfl
  intro U _
  have hh : validEdges (T \ U) := fun b hb => ht b (mem_sdiff.mp hb).1
  have hc : (T \ U).card ≤ m-S.card :=
    le_trans (card_le_card sdiff_subset) (by omega)
  unfold testMean
  rw [draws_mul]
  change _ * testMean (m-S.card) (copyWeight (T \ U)) = _
  rw [copy_mean hh hn hc]
  split
  · rw [card_sdiff_of_subset (by assumption)]
  · simp

end SparseColours.Occ
