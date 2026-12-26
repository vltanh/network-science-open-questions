module

public import BridgeRange.Minimum

public section

namespace BridgeRange

open Finset
variable {T S A B : Finset ℕ} {k p b u : ℕ}

private theorem nonempty (h : Good id A b) : 0 < A.card := by
  rcases h with ⟨x,rfl,_⟩ | ⟨t,_⟩
  · simp
  · omega

private theorem cardinality (h : Plan (Good id) S b p) : p ≤ S.card := by
  induction h with
  | nil => simp
  | cons dis g _ ih =>
    rw [card_union_of_disjoint dis]
    have := nonempty g
    unfold nz
    split <;> omega

private theorem take (h : Plan (Good id) S b p) (hx : k ∈ S) :
    ∃ A B u v q, S = A ∪ B ∧ Disjoint A B ∧ k ∈ A ∧ Good id A u ∧
      Plan (Good id) B v q ∧ b = u+v ∧ p = nz u+q := by
  induction h with
  | nil => simp at hx
  | @cons A B u v q dis g t ih =>
    rcases mem_union.mp hx with h | h
    · exact ⟨A,B,u,v,q,rfl,dis,h,g,t,rfl,rfl⟩
    obtain ⟨C,D,s,m,z,rfl,cd,member,f,N,rfl,rfl⟩ := ih h
    obtain ⟨ac,ad⟩ := disjoint_union_right.mp dis
    exact ⟨C,A ∪ D,s,u+m,nz u+z,union_left_comm _ _ _,
      disjoint_union_right.mpr ⟨ac.symm,cd⟩,member,f,.cons ad g N,add_left_comm _ _ _,
      add_left_comm _ _ _⟩

private theorem at_least_three (g : Good id A b) (ub : b ≤ 6*k)
    (large : ∀ x ∈ A, 8*k < x) (gap : ∀ x ∈ A, ∀ y ∈ A, x < y → x + 8*k < y) :
    3 ≤ A.card := by
  rcases g with ⟨x,rfl,rfl⟩|⟨n,_,e,s,_,c⟩
  · have := large x (by simp)
    simp only [id_eq] at ub
    omega
  by_contra h
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (show A.card = 2 by omega)
  rw [sum_pair ne] at s
  have a := c x (by simp)
  have t := c y (by simp)
  have v := gap x (by simp) y (by simp)
  have u := gap y (by simp) x (by simp)
  simp only [id_eq] at s a t
  omega

private def oddCount (x : ℕ) := if x % 2 = 1 then 1 else 0
private def oddMass (x : ℕ) := if x % 2 = 1 then 2*x else 0

private theorem target (g : Good id A 1) (len : A.card = 3) :
    1 ≤ ∑ x ∈ A, oddCount x ∧
    ((∑ x ∈ A, oddCount x) = 1 →
      ((∑ x ∈ A, oddMass x) ≤ (∑ x ∈ A, x)+1 ∧
        ((∑ x ∈ A, oddMass x) = (∑ x ∈ A, x)+1 → Triple A))) := by
  rcases g with ⟨x,rfl,_⟩|⟨_,_,e,s,_,cap⟩
  · simp at len
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp len
  have u := cap x (by simp)
  have v := cap y (by simp)
  have w := cap z (by simp)
  simp only [sum_insert (by simp [xy,xz] : x ∉ ({y,z} : Finset ℕ)),sum_pair yz,id_eq] at s ⊢
  simp only [id_eq] at u v w
  unfold oddCount oddMass
  constructor
  · split_ifs <;> omega
  intro one
  by_cases xo : x % 2 = 1
  · have ye : y % 2 ≠ 1 := by split_ifs at one <;> omega
    have ze : z % 2 ≠ 1 := by split_ifs at one <;> omega
    simp only [ite_eq_left xo,ite_eq_right ye,ite_eq_right ze]
    refine ⟨by omega,fun h ↦ ⟨y,z,by omega,by omega,yz,?_⟩⟩
    rw [show x = y+z+1 by omega]
    ext
    simp only [mem_insert,mem_singleton]
    tauto
  by_cases yo : y % 2 = 1
  · have ze : z % 2 ≠ 1 := by split_ifs at one <;> omega
    simp only [ite_eq_right xo,ite_eq_left yo,ite_eq_right ze]
    refine ⟨by omega,fun h ↦ ⟨x,z,by omega,by omega,xz,?_⟩⟩
    rw [show y = x+z+1 by omega]
    ext
    simp only [mem_insert,mem_singleton]
    tauto
  have zo : z % 2 = 1 := by split_ifs at one; omega
  simp only [ite_eq_right xo,ite_eq_right yo,ite_eq_left zo]
  exact ⟨by omega,fun h ↦ ⟨x,y,by omega,by omega,xy,by rw [show z = x+y+1 by omega]⟩⟩


private theorem separated (h : Plan (Good id) T b p) (ub : b ≤ 6*k)
    (large : ∀ x ∈ T, 8*k < x) (gap : ∀ x ∈ T, ∀ y ∈ T, x < y → x + 8*k < y) :
    3*p ≤ T.card ∧ p ≤ b ∧ (T.card = 3*p → b = p →
      p ≤ ∑ x ∈ T, oddCount x ∧ ((∑ x ∈ T, oddCount x) = p →
        (∑ x ∈ T, oddMass x) ≤ (∑ x ∈ T, x)+p ∧
        ((∑ x ∈ T, oddMass x) = (∑ x ∈ T, x)+p → Groups T p))) := by
  induction h with
  | nil => simp [Groups]
  | @cons A B u v q dis g r ih =>
    have left : 3 ≤ A.card := at_least_three g (k := k) (by omega)
      (fun x hx ↦ large x (mem_union_left _ hx))
      (fun x hx y hy ↦ gap x (mem_union_left _ hx) y (mem_union_left _ hy))
    obtain ⟨right,mass,more⟩ := ih (by omega)
      (fun x hx ↦ large x (mem_union_right _ hx))
      (fun x hx y hy ↦ gap x (mem_union_right _ hx) y (mem_union_right _ hy))
    rw [card_union_of_disjoint dis,sum_union dis,sum_union dis,sum_union dis]
    have z : nz u ≤ 1 ∧ nz u ≤ u := by unfold nz; split <;> omega
    refine ⟨by omega,by omega,?_⟩
    intro size bound
    have one : nz u = 1 := by omega
    have eu : u = 1 := by omega
    subst u
    rw [one,add_comm 1 q]
    obtain ⟨a,t⟩ := target g (by omega)
    obtain ⟨b,s⟩ := more (by omega) (by omega)
    refine ⟨by omega,?_⟩
    intro count
    obtain ⟨c,f⟩ := t (by omega)
    obtain ⟨d,m⟩ := s (by omega)
    refine ⟨by omega,?_⟩
    intro cases
    rw [Groups]
    exact ⟨A,B,rfl,dis,f (by omega),m (by omega)⟩

private theorem of_groups (g : Groups T k) (lo : ∀ x ∈ T, 2 ≤ x) :
    Plan (Good id) T k k := by
  induction k generalizing T with
  | zero =>
    rw [Groups] at g
    subst T
    exact .nil
  | succ k ih =>
    rw [Groups] at g
    obtain ⟨A,B,rfl,dis,⟨x,y,_,_,ne,rfl⟩,r⟩ := g
    have hx := lo x (by simp)
    have hy := lo y (by simp)
    have g : Good id {x,y,x+y+1} 1 := by
      have len : ({x,y,x+y+1} : Finset ℕ).card = 3 :=
        card_eq_three.mpr ⟨x,y,x+y+1,ne,by omega,by omega,rfl⟩
      refine .inr ⟨by omega,fun v hv ↦ lo _ (mem_union_left _ hv),x+y,?_,by omega,?_⟩
      · rw [sum_insert (by simp [ne]; omega),sum_pair (by omega)]
        simp only [id_eq]
        omega
      · intro v hv
        simp only [mem_insert,mem_singleton] at hv
        simp only [id_eq]
        omega
    exact by simpa [nz,add_comm] using
      Plan.cons dis g (ih r (fun v hv ↦ lo v (mem_union_right _ hv)))

theorem matching (pos : 0 < k) (cnt : T.card = 3*k)
    (large : ∀ x ∈ T, 8*k < x)
    (gap : ∀ x ∈ T, ∀ y ∈ T, x < y → x + 8*k < y)
    (targets : (T.filter fun x ↦ x % 2 = 1).card = k)
    (sum : (∑ x ∈ T, x) + k = 2 * ∑ x ∈ T.filter (fun x ↦ x % 2 = 1), x) :
    (∃ t, k ≤ t ∧ Attains id (insert k T) t) ↔ Groups T k := by
  have miss : k ∉ T := fun h ↦ by have := large k h; omega
  constructor
  · rintro ⟨t,kt,h⟩
    obtain ⟨p,l,c⟩ := decompose h
    have lim := cardinality l
    rw [card_insert_of_notMem miss] at lim
    have z : nz t = 1 := by unfold nz; split <;> omega
    obtain ⟨A,B,u,v,q,eq,dis,m,g,r,s,a⟩ := take l (mem_insert_self k T)
    have no := disjoint_left.mp dis m
    have sub : B ⊆ T := by
      intro x hx
      have hm : x ∈ insert k T := eq.symm ▸ mem_union_right A hx
      rcases mem_insert.mp hm with rfl | w
      · exact False.elim (no hx)
      · exact w
    have cap : nz u ≤ 1 := by unfold nz; split <;> omega
    obtain ⟨size,_,more⟩ := separated r (k := k) (by omega)
      (fun x hx ↦ large x (sub hx)) (fun x hx y hy ↦ gap x (sub hx) y (sub hy))
    have n := card_le_card sub
    obtain rfl := eq_of_subset_of_card_le sub (by omega)
    have a1 := congrArg Finset.card eq
    rw [card_insert_of_notMem miss,card_union_of_disjoint dis] at a1
    obtain ⟨x,rfl⟩ := card_eq_one.mp (show A.card = 1 by omega)
    obtain rfl := mem_singleton.mp m
    have single : u = k := by
      rcases g with ⟨y,f,rfl⟩ | ⟨bad,_⟩
      · simpa using (singleton_injective f).symm
      · simp at bad
    have qk : q = k := by omega
    subst q
    obtain ⟨_,yes⟩ := more cnt (by omega)
    have count : (∑ x ∈ B, oddCount x) = k := by
      unfold oddCount
      rw [← sum_filter]
      simpa using targets
    apply (yes count).2
    unfold oddMass
    rw [← sum_filter,← mul_sum,sum]
  · intro g
    have f := of_groups g (fun v hv ↦ by have := large v hv; omega)
    have single : Good id {k} k := .inl ⟨k,rfl,rfl⟩
    have m := Plan.cons (disjoint_singleton_left.mpr miss) single f
    rw [singleton_union,← two_mul] at m
    exact ⟨k,le_rfl,spectrum.mpr ⟨_,m,by omega⟩⟩

end BridgeRange
