module

public import ComponentRange.Spectrum

public section

namespace ComponentRange

open Finset
variable {T A : Finset ℕ} {P : Finset ℕ → Prop} {k : ℕ}

/-- Equality in a sum of blockwise lower bounds forces each block to be tight. -/
private theorem tight (p : Packed P T k) (f g : ℕ → ℕ) (m : ℕ)
    (h : ∀ A, P A → (∑ x ∈ A, g x) + m ≤ ∑ x ∈ A, f x) :
    (∑ x ∈ T, g x) + k*m ≤ (∑ x ∈ T, f x) ∧
      (((∑ x ∈ T, g x) + k*m = ∑ x ∈ T, f x) →
        Packed (fun A ↦ P A ∧ (∑ x ∈ A, g x) + m = ∑ x ∈ A, f x) T k) := by
  induction k generalizing T with
  | zero =>
    rw [Packed] at p
    simp [p,Packed]
  | succ k ih =>
    rw [Packed] at p
    obtain ⟨A,B,rfl,dis,a,b⟩ := p
    obtain ⟨lo,eq⟩ := ih b
    have bd := h A a
    rw [sum_union dis,sum_union dis,Nat.succ_mul]
    exact ⟨by omega,fun _ ↦ .add ⟨a,by omega⟩ dis (eq (by omega))⟩

private theorem minimum (a : Balanced id A) : 3 ≤ A.card := by
  have := a.size
  by_contra h
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (show A.card = 2 by omega)
  have s := a.2.2.1
  rw [sum_pair ne] at s
  have u := a.2.2.2 x (by simp)
  have v := a.2.2.2 y (by simp)
  simp only [id_eq] at s u v
  omega

private def evenCount (x : ℕ) := if x % 2 = 0 then 1 else 0
private def evenMass (x : ℕ) := if x % 2 = 0 then 2*x else 0
private def Triple (A : Finset ℕ) := Balanced id A ∧ A.card = 3

private theorem has_even (a : Triple A) : 1 ≤ ∑ x ∈ A, evenCount x := by
  obtain ⟨b,c⟩ := a
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp c
  have s := b.2.2.1
  rw [sum_insert (by simp [xy,xz]),sum_pair yz] at s ⊢
  simp only [id_eq] at s
  unfold evenCount
  split_ifs <;> omega

private theorem targeted (a : Triple A) (one : (∑ x ∈ A, evenCount x) = 1) :
    (∑ x ∈ A, evenMass x) ≤ (∑ x ∈ A, x) ∧
      (((∑ x ∈ A, evenMass x) = ∑ x ∈ A, x) → SumTriple A) := by
  obtain ⟨b,c⟩ := a
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp c
  have s := b.2.2.1
  have u := b.2.2.2 x (by simp)
  have v := b.2.2.2 y (by simp)
  have w := b.2.2.2 z (by simp)
  rw [sum_insert (by simp [xy,xz]),sum_pair yz] at s one ⊢
  rw [sum_insert (by simp [xy,xz]),sum_pair yz]
  simp only [id_eq] at s u v w
  unfold evenCount at one
  unfold evenMass
  by_cases xe : x % 2 = 0
  · have yo : y % 2 ≠ 0 := by split_ifs at one <;> omega
    have zo : z % 2 ≠ 0 := by split_ifs at one <;> omega
    simp only [ite_eq_left xe,ite_eq_right yo,ite_eq_right zo]
    refine ⟨by omega,fun h ↦ ⟨y,z,by omega,by omega,yz,?_⟩⟩
    rw [show x = y+z by omega]
    ext
    simp only [mem_insert,mem_singleton]
    tauto
  by_cases ye : y % 2 = 0
  · have zo : z % 2 ≠ 0 := by split_ifs at one <;> omega
    simp only [ite_eq_right xe,ite_eq_left ye,ite_eq_right zo]
    refine ⟨by omega,fun h ↦ ⟨x,z,by omega,by omega,xz,?_⟩⟩
    rw [show y = x+z by omega]
    ext
    simp only [mem_insert,mem_singleton]
    tauto
  have ze : z % 2 = 0 := by split_ifs at one; omega
  simp only [ite_eq_right xe,ite_eq_right ye,ite_eq_left ze]
  exact ⟨by omega,fun h ↦ ⟨x,y,by omega,by omega,xy,by rw [show z = x+y by omega]⟩⟩

private theorem triples (p : Packed (Balanced id) T k) (cnt : T.card = 3*k)
    (targets : (T.filter fun x ↦ x % 2 = 0).card = k)
    (sum : (∑ x ∈ T, x) = 2 * ∑ x ∈ T.filter (fun x ↦ x % 2 = 0), x) :
    Packed SumTriple T k := by
  have t : Packed Triple T k := by
    have h := (tight p (fun _ ↦ 1) (fun _ ↦ 0) 3
      (fun A a ↦ by simpa using minimum a)).2 (by simp [cnt,Nat.mul_comm])
    exact h.change fun _ _ a ↦ ⟨a.1,by simpa using a.2.symm⟩
  have e : Packed (fun A ↦ Triple A ∧ (∑ x ∈ A, evenCount x) = 1) T k := by
    have h := (tight t evenCount (fun _ ↦ 0) 1
      (fun A a ↦ by simpa using has_even a)).2
    have v : (∑ x ∈ T, evenCount x) = k := by
      unfold evenCount
      rw [←sum_filter]
      simpa using targets
    exact (h (by simp [v])).change fun _ _ a ↦ ⟨a.1,by simpa using a.2.symm⟩
  have total : (∑ x ∈ T, evenMass x) = ∑ x ∈ T, x := by
    unfold evenMass
    rw [←sum_filter,←mul_sum]
    exact sum.symm
  have h := (tight e id evenMass 0
    (fun _ a ↦ by simpa using (targeted a.1 a.2).1)).2 (by simp [total])
  exact h.change fun _ _ a ↦ (targeted a.1.1 a.1.2).2 (by simpa using a.2)

private theorem triangle (a : SumTriple A) : Balanced id A := by
  obtain ⟨x,y,xo,yo,ne,rfl⟩ := a
  have s : (∑ z ∈ ({x,y,x+y} : Finset ℕ), id z) = 2*(x+y) := by
    rw [sum_insert (by simp [ne]; omega),sum_pair (by omega)]
    simp only [id_eq]
    omega
  refine make_balanced (by simp) ?_ s ?_
  all_goals
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    simp only [id_eq]
    omega

theorem matching (pos : ∀ x ∈ T, 0 < x) (cnt : T.card = 3*k)
    (targets : (T.filter fun x ↦ x % 2 = 0).card = k)
    (sum : (∑ x ∈ T, x) = 2 * ∑ x ∈ T.filter (fun x ↦ x % 2 = 0), x) :
    (∃ t, k ≤ t ∧ Attains id T t) ↔ Packed SumTriple T k := by
  by_cases z : k = 0
  · rw [z] at cnt ⊢
    have emp : T = ∅ := card_eq_zero.mp (by omega)
    have p : Packed SumTriple T 0 := by rw [Packed]; exact emp
    exact ⟨fun _ ↦ p,fun _ ↦ ⟨0,le_rfl,(spectrum (d:=id) pos).mpr
      ⟨by rw [Packed]; exact emp,by simp [emp]⟩⟩⟩
  rw [at_least (d:=id) pos (by omega)]
  exact ⟨fun p ↦ triples p cnt targets sum,fun p ↦ p.change fun _ _ a ↦ triangle a⟩

end ComponentRange
