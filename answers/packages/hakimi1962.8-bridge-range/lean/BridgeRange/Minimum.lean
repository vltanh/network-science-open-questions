module

public import BridgeRange.Assembly

public section

namespace BridgeRange

open Finset
variable {V : Type*} [DecidableEq V] {d : V → ℕ} {S A B : Finset V}
  {E F : List (V × V)} {x y : V} {b p k : ℕ}

omit [DecidableEq V] in
private theorem Good.bounds (g : Good d A b) :
    leaves d A ≤ b ∧ 2*peak d A + 2*leaves d A ≤ (∑ x ∈ A, d x) + b := by
  rcases g with ⟨x,rfl,rfl⟩|⟨_,lo,e,sum,_,cap⟩
  · unfold leaves peak
    simp only [filter_singleton]
    by_cases h : d x = 1
    · simp [h]
    by_cases n : 2 ≤ d x
    · simp [h,n]; omega
    · simp [h,n]
  · have z : leaves d A = 0 := by
      unfold leaves
      rw [card_eq_zero]
      ext x
      simp only [mem_filter,notMem_empty,iff_false]
      exact fun h ↦ by have := lo x h.1; omega
    have t : peak d A ≤ e+b := Finset.sup_le fun x hx ↦ cap x (mem_filter.mp hx).1
    omega

private theorem Plan.bounds (m : Plan (Good d) A b p) :
    leaves d A ≤ b ∧ 2*peak d A + 2*leaves d A ≤ (∑ x ∈ A, d x) + b := by
  induction m with
  | nil => simp [leaves,peak]
  | @cons T U u v z dis g _ ih =>
    have t : leaves d (T ∪ U) = leaves d T + leaves d U := by
      unfold leaves
      rw [filter_union]
      exact card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))
    have h : peak d (T ∪ U) = max (peak d T) (peak d U) := by
      unfold peak
      rw [filter_union,sup_union]
    have l := g.bounds
    rw [sum_union dis,t,h]
    omega

private theorem leaves_plan (h : ∀ x ∈ A, d x = 1) : Plan (Good d) A A.card A.card := by
  induction A using Finset.induction_on with
  | empty => exact .nil
  | @insert x S n ih =>
    have g : Good d {x} 1 := .inl ⟨x,rfl,h x (mem_insert_self _ _)⟩
    have m := Plan.cons (disjoint_singleton_left.mpr n) g
      (ih (fun v hv ↦ h _ (mem_insert_of_mem hv)))
    simpa [card_insert_of_notMem n,nz,add_comm] using m

omit [DecidableEq V] in
private theorem peak_bound (d : V → ℕ) (A : Finset V) :
    A.sup d ≤ ∑ x ∈ A, d x :=
  Finset.sup_le fun _ hx ↦ single_le_sum (f := d) (fun _ _ ↦ Nat.zero_le _) hx

private theorem least_high {m l : ℕ} (sum : (∑ v ∈ A, d v) + l = 2*m)
    (lo : ∀ v ∈ A, 2 ≤ d v) (count : k = max ((l+1)/2) (A.sup d + l - m)) :
    Plan (Good d) A (2*k-l) (nz (2*k-l)) := by
  have lg := peak_bound d A
  by_cases zero : A.card = 0
  · obtain rfl := card_eq_zero.mp zero
    have s : (∅ : Finset V).sup d = 0 := rfl
    rw [s] at count
    simp only [sum_empty] at sum
    rw [show 2*k-l = 0 by omega]
    exact .nil
  apply Plan.one
  by_cases one : A.card = 1
  · obtain ⟨x,rfl⟩ := card_eq_one.mp one
    rw [sum_singleton] at sum
    rw [sup_singleton] at count
    exact .inl ⟨x,rfl,by omega⟩
  have size : 2 ≤ A.card := by omega
  have many : 2*A.card ≤ ∑ z ∈ A, d z := by simpa [mul_comm] using sum_le_sum lo
  have cap : A.sup d ≤ (∑ z ∈ A, d z) - A.card := by
    refine Finset.sup_le fun z hz ↦ ?_
    have t := sum_erase_add A d hz
    have q := card_erase_of_mem hz
    have r : 2*(A.erase z).card ≤ ∑ v ∈ A.erase z, d v := by
      simpa [mul_comm] using sum_le_sum (s := A.erase z)
        (fun v hv ↦ lo v (mem_of_mem_erase hv))
    omega
  refine .inr ⟨size,lo,m-k,by omega,by omega,?_⟩
  intro v hv
  have u : d v ≤ A.sup d := le_sup hv
  omega

theorem minimum_count (bal : Balanced d S) :
    Attains d S (minimumCount d S) ∧ ∀ j, Attains d S j → minimumCount d S ≤ j := by
  obtain ⟨_,pos,sum,le⟩ := bal
  constructor
  · let A := S.filter fun v ↦ 2 ≤ d v
    let L := S.filter fun v ↦ d v = 1
    let k := minimumCount d S
    have lo : ∀ v ∈ A, 2 ≤ d v := fun _ hx ↦ (mem_filter.mp hx).2
    have one : ∀ v ∈ L, d v = 1 := fun _ hx ↦ (mem_filter.mp hx).2
    have h : S = A ∪ L := by
      ext v
      simp only [A,L,mem_union,mem_filter]
      by_cases hv : v ∈ S
      · have := pos v hv
        simp [hv]; omega
      · simp [hv]
    have dis : Disjoint A L := by
      refine disjoint_left.mpr fun v hv ht ↦ ?_
      have u := lo v hv
      rw [one v ht] at u
      omega
    have t : (∑ v ∈ A, d v) + L.card = 2 * edges d S := by
      have z := sum_union (f := d) dis
      rw [← h,sum,sum_const_nat one,mul_one] at z
      exact z.symm
    have c : k = max ((L.card+1)/2) (A.sup d + L.card - edges d S) := rfl
    have x := least_high t lo c
    have m := x.append (leaves_plan one) dis
    rw [← h,show 2*k-L.card+L.card = 2*k by omega] at m
    have cap : A.sup d ≤ edges d S := Finset.sup_le fun v hv ↦ le v (mem_filter.mp hv).1
    change Attains d S k
    refine spectrum.mpr ⟨_,m,?_⟩
    unfold nz
    split_ifs <;> omega
  · intro j a
    obtain ⟨p,h,_⟩ := decompose a
    have u := h.bounds
    unfold minimumCount
    omega

end BridgeRange
