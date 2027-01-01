module

public import Pendant.Tag
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma scale_pos (r : ℕ) (hr : 0 < r) (hn : r < Fintype.card V) :
    0 < projectionScale V r := by
  have h : (r:ℝ) < Fintype.card V := by exact_mod_cast hn
  have h' : (1:ℝ) ≤ r := by exact_mod_cast hr
  exact div_pos (sub_pos.mpr h) (sub_pos.mpr (h'.trans_lt h))

omit [DecidableEq V] in
lemma siteCount_pos (r : ℕ) (hn : r < Fintype.card V) : 0 < siteCount V r := by
  unfold siteCount
  exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hn.le 1)

omit [DecidableEq V] in
lemma siteCount_identity (r : ℕ) (hr : 0 < r) (hn : r < Fintype.card V) :
    (Fintype.card V : ℝ) * siteCount V r = (r:ℝ) * (layer V r).card := by
  have h := (layers (Fintype.card V) (r-1) (by omega)).1
  rw [Nat.sub_add_cancel hr,Nat.cast_sub hr,Nat.cast_one,sub_add_cancel] at h
  rw [layer,card_powersetCard,card_univ,siteCount,mul_comm (r:ℝ)]
  exact h.symm

lemma site_card (r : ℕ) (hr : 0 < r) (i : V) :
    (((layer V r).filter (fun A => i ∈ A)).card : ℝ) = siteCount V r := by
  have h := card_filter_powersetCard_subset {i} (univ : Finset V) r
    (subset_univ _) (by simpa)
  simpa [layer,siteCount] using congrArg (Nat.cast : ℕ → ℝ) h

lemma moving_card (r : ℕ) (hr : 0 < r) (hn : r < Fintype.card V) (i j : V) (hij : i ≠ j) :
    (((layer V r).filter (fun A => i ∈ A ∧ j ∉ A)).card : ℝ) =
      projectionScale V r * siteCount V r := by
  have hset : (layer V r).filter (fun A => i ∈ A ∧ j ∉ A) =
      ((univ.erase j).powersetCard r).filter (fun A => ({i} : Finset V) ⊆ A) := by
    ext A
    simp only [mem_filter,mem_layer,mem_powersetCard,singleton_subset_iff]
    constructor
    · rintro ⟨ha,hi,hj⟩
      exact ⟨⟨fun x hx => mem_erase.mpr ⟨fun he => hj (he ▸ hx),mem_univ _⟩,ha⟩,hi⟩
    · rintro ⟨⟨ha,hc⟩,hi⟩
      exact ⟨hc,hi,fun hj => notMem_erase _ _ (ha hj)⟩
  rw [hset,card_filter_powersetCard_subset {i} _ _ (by simp [hij]) (by simpa),
    card_erase_of_mem (mem_univ j),card_univ,card_singleton]
  have h := (layers (Fintype.card V - 1) (r-1) (by omega)).2
  rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_sub hr, Nat.cast_one] at h
  have hp : (0:ℝ) < (Fintype.card V : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast show 1 < Fintype.card V by omega)
  rw [projectionScale,siteCount,div_mul_eq_mul_div]
  apply (eq_div_iff hp.ne').mpr
  linarith only [h]

lemma site_sum (r : ℕ) (f : Finset V → ℝ) (d : V → ℝ) :
    (∑ i, d i * siteTotal r f i) = ∑ A ∈ layer V r, (∑ i ∈ A, d i) * f A := by
  simp_rw [siteTotal,sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  simp_rw [mul_ite,mul_zero,Fintype.sum_ite_mem,sum_mul]

lemma total_sum (r : ℕ) (f : Finset V → ℝ) :
    (∑ i, siteTotal r f i) = (r:ℝ) * ∑ A ∈ layer V r, f A := by
  have h := site_sum r f (fun _ => 1)
  simp only [one_mul,sum_const,nsmul_eq_mul,mul_one] at h
  rw [h,mul_sum]
  exact sum_congr rfl fun A hA => by rw [mem_layer.mp hA]

lemma reverse_sum (r : ℕ) (f : Finset V → ℝ) (i j : V) :
    (∑ A ∈ (layer V r).filter (fun A => i ∈ A ∧ j ∉ A), f (insert j (A.erase i))) =
    ∑ A ∈ (layer V r).filter (fun A => j ∈ A ∧ i ∉ A), f A := by
  have aux (x y : V) (A : Finset V)
      (ha : A ∈ (layer V r).filter (fun A => x ∈ A ∧ y ∉ A)) :
      insert y (A.erase x) ∈ (layer V r).filter (fun A => y ∈ A ∧ x ∉ A) ∧
        insert x ((insert y (A.erase x)).erase y) = A := by
    obtain ⟨hA,hx,hy⟩ := mem_filter.mp ha
    have hxy : x ≠ y := fun e => hy (e ▸ hx)
    have hye : y ∉ A.erase x := fun h => hy (mem_of_mem_erase h)
    have hp : 0 < r := (mem_layer.mp hA) ▸ card_pos.mpr ⟨x,hx⟩
    simp [mem_layer,hxy,hye,card_erase_of_mem hx,Nat.sub_add_cancel hp,
      insert_erase hx,mem_layer.mp hA]
  exact sum_nbij' (fun A => insert j (A.erase i)) (fun A => insert i (A.erase j))
    (fun A ha => (aux i j A ha).1) (fun A ha => (aux j i A ha).1)
    (fun A ha => (aux i j A ha).2) (fun A ha => (aux j i A ha).2) fun _ _ => rfl

lemma site_difference (r : ℕ) (f : Finset V → ℝ) (i j : V) :
    siteTotal r f i - siteTotal r f j =
      ∑ A ∈ (layer V r).filter (fun A => i ∈ A ∧ j ∉ A),
        (f A - f (insert j (A.erase i))) := by
  rw [sum_sub_distrib,reverse_sum]
  simp only [siteTotal,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro A _
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp [hi,hj]

lemma mark_sum (k : ℕ) (F : Finset V → V → ℝ) :
    (∑ B ∈ layer V k, ∑ x ∈ Bᶜ, F B x) =
      ∑ A ∈ layer V (k+1), ∑ x ∈ A, F (A.erase x) x := by
  have h₁ (B : Finset V) : (∑ x ∈ Bᶜ, F B x) =
      ∑ x, if x ∈ Bᶜ then F B x else 0 := (Fintype.sum_ite_mem _ _).symm
  have h₂ (A : Finset V) : (∑ x ∈ A, F (A.erase x) x) =
      ∑ x, if x ∈ A then F (A.erase x) x else 0 := (Fintype.sum_ite_mem _ _).symm
  simp_rw [h₁,h₂]
  rw [sum_comm,sum_comm (s := layer V (k+1))]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter,← sum_filter]
  apply sum_nbij' (insert i) (fun A => A.erase i)
  · intro A hA
    obtain ⟨ha,hi⟩ := mem_filter.mp hA
    simp [mem_layer,card_insert_of_notMem (mem_compl.mp hi),mem_layer.mp ha]
  · intro A hA
    obtain ⟨ha,hi⟩ := mem_filter.mp hA
    simp [mem_layer,card_erase_of_mem hi,mem_layer.mp ha]
  · exact fun A ha => erase_insert (mem_compl.mp (mem_filter.mp ha).2)
  · exact fun A ha => insert_erase (mem_filter.mp ha).2
  · intro A ha
    rw [erase_insert (mem_compl.mp (mem_filter.mp ha).2)]

end Pendant
