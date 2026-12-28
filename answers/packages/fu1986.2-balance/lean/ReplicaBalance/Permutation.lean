module

public import ReplicaBalance.Trace

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace ReplicaBalance


variable {n m : ℕ}

lemma target_nonempty (x : Spin (2*m)) : (targets x).Nonempty := by
  rcases le_total m (minus x).card with h|h
  · obtain ⟨t, ht, hc⟩ := Finset.exists_subset_card_eq h
    exact ⟨mask t, by simp [targets, balanced, hc, ht]⟩
  · obtain ⟨t, ht, hc⟩ := Finset.exists_superset_card_eq h
      (by simp only [Fintype.card_fin]; omega)
    exact ⟨mask t, by simp [targets, balanced, hc, ht]⟩

lemma row_sum (x : Spin (2*m)) : ∑ y, channel x y = 1 := by
  have hc : (0 : ℝ) < (targets x).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (target_nonempty x))
  unfold channel
  rw [Finset.sum_ite_mem univ (targets x) (fun _ => 1 / ((targets x).card : ℝ)),
    univ_inter, sum_const, nsmul_eq_mul]
  field_simp

def reindex (e : Equiv.Perm (Fin n)) : Equiv.Perm (Spin n) where
  toFun x i := x (e i)
  invFun x i := x (e.symm i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

lemma transitive {s t : Spin n} (hs : balanced s) (ht : balanced t) :
    ∃ e : Equiv.Perm (Fin n), reindex e s = t := by
  let p := fun i => t i = true
  let q := fun i => s i = true
  have h : Fintype.card {i // p i} = Fintype.card {i // q i} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    change (minus t).card = (minus s).card
    unfold balanced at *
    omega
  let e : {i // p i} ≃ {i // q i} := Fintype.equivOfCardEq h
  let f : {i // ¬ p i} ≃ {i // ¬ q i} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h])
  refine ⟨Equiv.subtypeCongr e f, ?_⟩
  funext i
  change s (Equiv.subtypeCongr e f i) = t i
  by_cases hi : p i
  · rw [show t i = true from hi]
    simpa [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos hi] using
      (show s (e ⟨i, hi⟩).val = true from (e ⟨i, hi⟩).property)
  · have hf : t i = false := Bool.eq_false_iff.mpr hi
    rw [hf]
    simpa [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_neg hi] using
      (show s (f ⟨i, hi⟩).val = false from Bool.eq_false_iff.mpr (f ⟨i, hi⟩).property)

lemma reindex_card (e : Equiv.Perm (Fin n)) (x : Spin n) :
    (minus (reindex e x)).card = (minus x).card := by
  refine Finset.card_bij' (fun i _ => e i) (fun i _ => e.symm i) ?_ ?_
    (fun i _ => e.symm_apply_apply i) (fun i _ => e.apply_symm_apply i)
  · intro i hi
    simpa [reindex] using hi
  · intro i hi
    simpa [reindex] using hi

lemma reindex_subset (e : Equiv.Perm (Fin n)) (x y : Spin n) :
    minus (reindex e x) ⊆ minus (reindex e y) ↔ minus x ⊆ minus y := by
  simp only [Finset.subset_iff, mem_minus]
  constructor
  · intro h i
    simpa [reindex] using @h (e.symm i)
  · intro h i
    exact @h (e i)

lemma reindex_target (e : Equiv.Perm (Fin n)) (x y : Spin n) :
    reindex e y ∈ targets (reindex e x) ↔ y ∈ targets x := by
  rw [targets, targets, Finset.mem_filter, Finset.mem_filter]
  simp [balanced, reindex_subset, reindex_card]

lemma reindex_channel (e : Equiv.Perm (Fin n)) (x y : Spin n) :
    channel (reindex e x) (reindex e y) = channel x y := by
  have hc : (targets x).card = (targets (reindex e x)).card := by
    refine Finset.card_bij' (fun i _ => reindex e i) (fun i _ => (reindex e).symm i)
      (fun i h => (reindex_target e x i).mpr h) ?_
      (fun i _ => (reindex e).symm_apply_apply i) (fun i _ => (reindex e).apply_symm_apply i)
    intro i hi
    rw [← reindex_target e, Equiv.apply_symm_apply]
    exact hi
  simp [channel, reindex_target, hc]

end ReplicaBalance
