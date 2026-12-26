module

public import ParallelElements.TripleBound

public section

namespace ParallelElements

open Finset
variable {V : Type*} [DecidableEq V] {d : V → ℕ} {S A B : Finset V}
  {g f : Net V} {x y : V} {b p k m : ℕ}

private theorem leaf_lower (h : Layer d S m) (few : FewSingles d S k) :
    floorCount d S m ≤ k := by
  obtain ⟨a,b,c,i,j,t,r,s,u,tk,eq⟩ := layers.mp few
  have total : 2*i + 3*j + t = m := by
    have z := h.1
    rw [sum_congr rfl eq,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
      r.1,s.1,u.1] at z
    omega
  let L := S.filter fun v ↦ d v = 1
  have onL (v) (hv : v ∈ L) : c v = 1 := by
    obtain ⟨vS,e⟩ := mem_filter.mp hv
    have := eq v vS
    omega
  have sum : (∑ v ∈ L, c v) = L.card := by rw [sum_const_nat onL,mul_one]
  have bound : (∑ v ∈ L, c v) ≤ ∑ v ∈ S, c v :=
    sum_le_sum_of_subset (filter_subset _ _)
  rw [sum,u.1] at bound
  have bd : peak d S ≤ m + t - L.card := by
    apply Finset.sup_le
    intro x hx
    obtain ⟨xS,dx⟩ := mem_filter.mp hx
    have nx : x ∉ L := fun z ↦ by have e := (mem_filter.mp z).2; omega
    have less : L ⊆ S.erase x := by
      intro v hv
      exact mem_erase.mpr ⟨fun e ↦ nx (e ▸ hv),(mem_filter.mp hv).1⟩
    have y := sum_le_sum_of_subset (f := c) less
    rw [sum] at y
    have csum := sum_erase_add S c xS
    rw [u.1] at csum
    have a1 := r.2 x xS
    have b1 := s.2 x xS
    have q := eq x xS
    omega
  unfold floorCount
  change max ((L.card+1)/2) (peak d S+L.card-m) ≤ k
  omega

private theorem split_degrees (h : Layer d S m) (pos : ∀ x ∈ S, 0 < d x)
    (u : 2 ≤ d x) (hx : x ∈ S) (max : ∀ y ∈ S, d y ≤ d x)
    (n : k = Max.max ((leaves d S+1)/2) (d x + leaves d S - m)) :
    ∃ c r : V → ℕ, Layer c S k ∧ Layer r S (m-k) ∧ (∀ v ∈ S, r v ≠ 1) ∧
      ∀ v ∈ S, d v = c v + r v := by
  let L := S.filter fun v ↦ d v = 1
  let H := S.filter fun v ↦ 2 ≤ d v
  change k = Max.max ((L.card+1)/2) (d x + L.card - m) at n
  have partition : S = L ∪ H := by
    ext v
    by_cases mem : v ∈ S
    · have := pos v mem
      simp [L,H,mem]
      omega
    · simp [L,H,mem]
  have dis : Disjoint L H := by
    apply disjoint_left.mpr
    intro v hv ht
    have a : d v = 1 := (mem_filter.mp hv).2
    have b : 2 ≤ d v := (mem_filter.mp ht).2
    omega
  have hsum : L.card + (∑ v ∈ H, d v) = 2*m := by
    have q := h.1
    rw [partition,sum_union dis,sum_const_nat (m := 1)
      (fun v hv ↦ (mem_filter.mp hv).2),mul_one] at q
    exact q
  have high : x ∈ H := mem_filter.mpr ⟨hx,u⟩
  have sx := sum_erase_add H d high
  have mx := h.2 x hx
  let a := 2*k-L.card
  have bound : a ≤ k ∧ a ≤ d x ∧ k ≤ m ∧ L.card+a = 2*k := by unfold a; omega
  let c v := (if d v = 1 then 1 else 0) + (if x = v then a else 0)
  let r v := d v - c v
  have value : c x = a := by simp [c,show d x ≠ 1 by omega]
  have cle (v) (hv : v ∈ S) : c v ≤ d v ∧ c v ≤ k := by
    by_cases e : x = v
    · subst v
      rw [value]
      omega
    by_cases one : d v = 1
    · have p : 0 < L.card := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,one⟩⟩
      simp [c,e,one]
      omega
    simp [c,e,one]
  have cl : Layer c S k := by
    refine ⟨?_,fun v hv ↦ (cle v hv).2⟩
    simp only [c,sum_add_distrib,sum_ite_eq,ite_eq_left hx]
    rw [← sum_filter]
    simpa [L] using bound.2.2.2

  have eq (v) (hv : v ∈ S) : d v = c v + r v := (Nat.add_sub_of_le (cle v hv).1).symm
  have rx : r x ≠ 1 := by
    by_contra one
    have t := eq x hx
    rw [value] at t
    have even : d x ≠ 2 := by
      intro two
      have same (v) (hv : v ∈ H) : d v = 2 := by
        obtain ⟨ht,lo⟩ := mem_filter.mp hv
        have := max v ht
        omega
      rw [sum_const_nat same] at hsum
      omega
    have gap : (∑ v ∈ H.erase x, d v) = 1 := by omega
    have lower : 2*(H.erase x).card ≤ ∑ v ∈ H.erase x, d v := by
      simpa [mul_comm] using sum_le_sum (s := H.erase x) (f := fun _ ↦ 2) (g := d)
        (fun v hv ↦ (mem_filter.mp (mem_of_mem_erase hv)).2)
    have emp := card_eq_zero.mp (show (H.erase x).card = 0 by omega)
    simp [emp] at gap
  have point (v) (hv : v ∈ S) : r v ≤ m-k ∧ r v ≠ 1 := by
    have z := eq v hv
    by_cases e : x = v
    · subst v
      rw [value] at z
      omega
    by_cases one : d v = 1
    · have cv : c v = 1 := by simp [c,one,e]
      omega
    have cv : c v = 0 := by simp [c,one,e]
    have dv := pos v hv
    have high : v ∈ H := mem_filter.mpr ⟨hv,by omega⟩
    have q := single_le_sum (f := d) (fun _ _ ↦ Nat.zero_le _)
      (mem_erase.mpr ⟨Ne.symm e,high⟩)
    have t := max v hv
    omega
  refine ⟨c,r,cl,⟨?_,fun v hv ↦ (point v hv).1⟩,fun v hv ↦ (point v hv).2,eq⟩
  have total := h.1
  rw [sum_congr rfl eq,sum_add_distrib,cl.1] at total
  omega

theorem singleton_bounds (h : Layer d S m) (pos : ∀ x ∈ S, 0 < d x) :
    FewSingles d S (floorCount d S m + 3) ∧
      ∀ t, FewSingles d S t → floorCount d S m ≤ t := by
  refine ⟨?_,fun _ a ↦ leaf_lower h a⟩
  by_cases any : ∃ x ∈ S, 2 ≤ d x
  · obtain ⟨v,hv,u⟩ := any
    obtain ⟨x,hx,cap⟩ := S.exists_max_image d ⟨v,hv⟩
    have big := u.trans (cap _ hv)
    have e : peak d S = d x := le_antisymm
      (Finset.sup_le fun y hy ↦ cap y (mem_filter.mp hy).1)
      (le_sup (mem_filter.mpr ⟨hx,big⟩))
    obtain ⟨c,r,l,k,t,q⟩ := split_degrees (k := floorCount d S m) h pos big hx cap
      (by unfold floorCount; rw [e])
    exact l.units.overlay (no_leaves k t) q
  · push Not at any
    have one (v) (hv : v ∈ S) : d v = 1 := by have := pos _ hv; have := any _ hv; omega
    have s := h.1
    rw [sum_const_nat one,mul_one] at s
    have a : leaves d S = S.card := by unfold leaves; rw [filter_true_of_mem one]
    obtain ⟨g,r,t⟩ := h.units
    exact ⟨g,r,by unfold floorCount; omega⟩

end ParallelElements
