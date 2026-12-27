module

public import HakimiCircuits.Extrema
public import HakimiCircuits.PathGap

@[expose] public section

open Finset
open scoped Classical

namespace HakimiCircuits

variable {A B : Adj} {V U : Finset ℕ} {s t v i j x y k m : ℕ}

theorem peak_super (x y : ℕ) : peak x * peak y ≤ peak (x+y) := by
  obtain ⟨K,hk,pk,_⟩ := peak_partition x
  obtain ⟨L,hl,pl,_⟩ := peak_partition y
  simpa only [List.sum_append,List.prod_append,hk,hl,pk,pl] using (peak_list (K++L)).1

theorem double_digon (m : ℕ) : 2*digon m + m = m*m := by
  induction m with
  | zero => rfl
  | succ i ih => rw [digon_succ]; nlinarith

theorem digon_add (x y : ℕ) :
    digon (x+y) = digon x + digon y + x*y := by
  nlinarith [double_digon x,double_digon y,double_digon (x+y)]

theorem digon_bound (m : ℕ) : digon m + 2 ≤ 2 * peak m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m ≤ 6
    · interval_cases m <;> decide
    let d := m-3
    have hk : m = d+3 := by unfold d;omega
    have hd : 4 ≤ d := by omega
    have h₁ := ih d (by omega)
    have hb : 3*d+3 ≤ 2*(digon d+2) := by
      nlinarith [double_digon d]
    rw [hk,digon_add,show digon 3=3 by rfl,peak_three (by omega)]
    omega

def precedes : Adj := fun i j => if i<j then 1 else 0

theorem pair_count (V : Finset ℕ) (w : ℕ → ℕ) :
    (∑ i ∈ V, digon (w i)) + quadratic precedes V w = digon (V.sum w) := by
  induction V using Finset.induction_on with
  | empty => simp [quadratic,digon]
  | @insert i V hi ih =>
    have hd : precedes i i = 0 := by simp [precedes]
    have he : linear precedes V w i = ∑ j ∈ V, w j := by
      apply sum_congr rfl
      intro j hj
      have hj' := ne_of_mem_of_not_mem hj hi
      rcases lt_or_gt_of_ne hj' with h | h
      · simp [precedes,h,not_lt_of_ge h.le]
      · simp [precedes,h,not_lt_of_ge h.le]
    change _ = digon (∑ x ∈ V, w x) at ih
    rw [sum_insert hi,sum_insert hi,quadratic_split _ _ (mem_insert_self i V) hd,
      erase_insert hi,he,digon_add,mul_comm (w i)]
    omega

theorem vertex_peak (hg : Undirected A) (V : Finset ℕ) (w : ℕ → ℕ) :
    around A V w ≤ digon (V.sum w) * peak (mass A V) := by
  rw [← pair_count V w,add_mul]
  refine Nat.add_le_add (Nat.le_mul_of_pos_right _ (peak_positive _)) ?_
  unfold quadratic
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  unfold ordered precedes
  by_cases h : i < j
  · simp only [h,ite_true,one_mul]
    rw [mul_comm _ (peak _),mul_assoc]
    exact Nat.mul_le_mul_right _ (paths_peak hg hi hj)
  · simp [h]

theorem circuit_peak (hg : Undirected A) (V : Finset ℕ) :
    circuits A V + 2 ≤ 2 * peak (mass A V) := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with h | h
    · subst V; simp [circuits,countAux,mass,total,peak]
    let v := V.max' h
    have hv : v ∈ V := V.max'_mem h
    have htop : ∀ i ∈ V.erase v, i < v := fun i hi =>
      lt_of_le_of_ne (le_max' V i (mem_of_mem_erase hi)) (ne_of_mem_erase hi)
    have hs := ih _ (erase_ssubset hv)
    have ha := vertex_peak hg (V.erase v) (A v)
    change around A (V.erase v) (A v) ≤ digon (row A (V.erase v) v) * _ at ha
    rw [hg.own hv] at ha
    have hq := Nat.mul_le_mul_right (peak (mass A (V.erase v))) (digon_bound (row A V v))
    rw [add_mul,mul_assoc] at hq
    have hj := Nat.mul_le_mul_left 2 (peak_super (row A V v) (mass A (V.erase v)))
    rw [hg.cost hv] at hj
    have he := circuits_insert A htop
    rw [insert_erase hv] at he
    omega

end HakimiCircuits
