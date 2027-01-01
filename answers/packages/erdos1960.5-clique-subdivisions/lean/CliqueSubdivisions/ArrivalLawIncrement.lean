module

public import CliqueSubdivisions.ArrivalLawBase
public import CliqueSubdivisions.HistogramProduct

@[expose] public section

namespace CliqueSubdivisions.Arrival

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Histogram

variable {m : ℕ} {D : Fin (m+1) → ℕ} {j i : Fin (m+1)}

lemma mem_group : i ∈ group D j ↔ D i = D j := by simp [group]

lemma last_jump (hj : Last D j) (hi : i ∈ group D j) : jumpAt D i j = 1 :=
  ite_eq_left ⟨mem_group.mp hi,hj i (mem_group.mp hi)⟩

lemma total_in_group (hj : Last D j) (z : Fin (m+1) → ℕ) :
    cumulative D z j = ∑ i ∈ group D j, z i := by
  rw [group,sum_filter,cumulative]
  apply sum_congr rfl
  intro i _
  by_cases hi : D i = D j
  · rw [last_jump hj (mem_group.mpr hi),mul_one,ite_eq_left hi]
  simp [jumpAt,hi]

lemma coordinate_le (hj : Last D j) (hi : i ∈ group D j) (z : Fin (m+1) → ℕ) :
    z i ≤ cumulative D z j := by
  rw [total_in_group hj]
  exact single_le_sum (f := z) (fun _ _ => Nat.zero_le _) hi

lemma cumulative_mono (z : Fin (m+1) → ℕ) (hij : i ≤ j) (h : D i = D j) :
    cumulative D z i ≤ cumulative D z j := by
  apply sum_le_sum
  intro k _
  apply Nat.mul_le_mul_left
  by_cases hk : D k = D i ∧ k ≤ i
  · rw [jumpAt,ite_eq_left hk,jumpAt,ite_eq_left ⟨hk.1.trans h,hk.2.trans hij⟩]
  rw [jumpAt,ite_eq_right hk]
  exact Nat.zero_le _

/-- Insert one increment into a specified time bin. -/
def increase (i : Fin (m+1)) (z : Fin (m+1) → ℕ) (k : Fin (m+1)) :=
  z k + if k = i then 1 else 0

lemma increase_injective (i : Fin (m+1)) : Function.Injective (increase i) := by
  intro z z' he
  funext k
  exact Nat.add_right_cancel (congrFun he k)

lemma increase_range {z : Fin (m+1) → ℕ} (hz : z i ≠ 0) :
    z ∈ Set.range (increase i) := by
  refine ⟨fun k => if k = i then z k - 1 else z k,?_⟩
  funext k
  by_cases hk : k = i
  · subst k
    simp [increase,Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)]
  simp [increase,hk]

lemma increase_counts (D z : Fin (m+1) → ℕ) (i : Fin (m+1)) :
    cumulative D (increase i z) = cumulative D z + jumpAt D i := by
  funext k
  simp [cumulative,increase,add_mul,sum_add_distrib,ite_mul]

lemma increase_mask (hi : i ∈ group D j) (z : Fin (m+1) → ℕ) :
    truncate D (D j) (cumulative D (increase i z)) =
      truncate D (D j) (cumulative D z) + jumpAt D i := by
  rw [increase_counts]
  funext k
  by_cases hd : D k ≤ D j
  · simp [truncate,hd]
  have hn : D i ≠ D k := fun he => hd ((he.symm.trans (mem_group.mp hi)).le)
  simp [truncate,hd,jumpAt,hn]

lemma atom_step (l : ℝ) (b : ℕ) :
    (b+1:ℝ) * poissonAtom l (b+1) = l * poissonAtom l b := by
  rw [poissonAtom,poissonAtom,Nat.factorial_succ,pow_succ]
  push_cast
  field_simp

lemma vector_step (a : Fin (m+1) → ℝ) (i : Fin (m+1)) (z : Fin (m+1) → ℕ) :
    ((increase i z i:ℕ):ℝ) * poissonVector a (increase i z) = a i * poissonVector a z := by
  rw [poissonVector,poissonVector,← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ (fun k => poissonAtom (a k) (z k)) (mem_univ i)]
  rw [← mul_assoc,← mul_assoc (a i)]
  congr 1
  · simpa only [increase,ite_true,Nat.cast_add,Nat.cast_one] using atom_step (a i) (z i)
  apply prod_congr rfl
  intro k hk
  simp [increase,(mem_erase.mp hk).1]

end

end CliqueSubdivisions.Arrival
