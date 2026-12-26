module

public import BridgeRange.Robust
public import BridgeRange.Split

public section

namespace BridgeRange

open Finset
variable {V : Type*} [DecidableEq V] {d : V → ℕ} {S A B : Finset V}
  {E F : List (V × V)} {x y : V} {b p k : ℕ}

private theorem fill (u : V → ℕ) (lo : ∀ x ∈ A, 2 ≤ u x)
    (base : 2*A.card ≤ k) (top : k ≤ ∑ x ∈ A, u x) :
    ∃ r : V → ℕ, (∑ x ∈ A, r x) = k ∧ ∀ x ∈ A, 2 ≤ r x ∧ r x ≤ u x := by
  induction k,base using Nat.le_induction with
  | base => exact ⟨fun _ ↦ 2,by simp [mul_comm],fun x hx ↦ ⟨le_rfl,lo x hx⟩⟩
  | succ k _ ih =>
    obtain ⟨r,h,m⟩ := ih (by omega)
    have missing : ∃ x ∈ A, r x < u x := by
      by_contra! c
      have q : ∑ x ∈ A, u x ≤ ∑ x ∈ A, r x := sum_le_sum c
      omega
    obtain ⟨x,hx,e⟩ := missing
    refine ⟨fun z ↦ r z + if x = z then 1 else 0,?_,?_⟩
    · simp [sum_add_distrib,h,hx]
    · intro z hz
      have t := m z hz
      by_cases eq : x = z
      · subst z
        simp only [↓reduceIte]
        omega
      · simp [eq,t]

private theorem cap_sum (sum : (∑ x ∈ A, d x) = 2*k+b)
    (cap : ∀ x ∈ A, d x ≤ k+b) :
    2*k ≤ ∑ x ∈ A, min (d x) k := by
  have clip (T : Finset V) : (∀ x ∈ T, d x ≤ k) →
      (∑ x ∈ T, min (d x) k) = ∑ x ∈ T, d x :=
    fun h ↦ sum_congr rfl fun v hv ↦ min_eq_left (h v hv)
  by_cases h : ∀ x ∈ A, d x ≤ k
  · rw [clip A h,sum]
    omega
  push Not at h
  obtain ⟨x,hx,lt⟩ := h
  rw [← sum_erase_add A _ hx,min_eq_right lt.le]
  have rem : k ≤ ∑ v ∈ A.erase x, min (d v) k := by
    by_cases m : ∀ v ∈ A.erase x, d v ≤ k
    · rw [clip _ m]
      have := cap x hx
      rw [← sum_erase_add A _ hx] at sum
      omega
    push Not at m
    obtain ⟨v,hv,r⟩ := m
    exact (min_eq_right r.le).symm.le.trans (single_le_sum (f := fun w ↦ min (d w) k)
      (fun _ _ ↦ Nat.zero_le _) hv)
  omega

/-- Internal edges realize part of the degrees. The remaining demand is b. -/
@[expose] def Partial (d : V → ℕ) (A : Finset V) (b k : ℕ) : Prop :=
  ∃ E, Within E A ∧ (∀ x ∈ A, degree E x ≤ d x) ∧
    (∑ x ∈ A, d x) = 2*E.length + b ∧ bridges E = k

theorem Good.partial (g : Good d A b) : Partial d A b 0 := by
  rcases g with ⟨x,rfl,rfl⟩|⟨size,lo,k,sum,base,cap⟩
  · exact ⟨[],by simp [Within],by simp [degree],by simp,rfl⟩
  obtain ⟨r,t,s⟩ := fill (fun x ↦ min (d x) k) (A := A)
    (fun x hx ↦ le_min (lo x hx) (size.trans base)) (by omega) (cap_sum sum cap)
  obtain ⟨E,⟨w,e⟩,h⟩ := construct size t (fun x hx ↦ (s x hx).1)
    (fun x hx ↦ ((s x hx).2.trans (min_le_right _ _)))
  refine ⟨E,w,?_,?_,h.noBridges w⟩
  · intro x hx
    rw [e _ hx]
    exact (s x hx).2.trans (min_le_left _ _)
  · rw [← mass w,sum_congr rfl (fun v hv ↦ e v hv),t,sum]

theorem Partial.witness (m : Partial d A b k) (pos : 0 < b) :
    ∃ E, Within E A ∧ (∀ x ∈ A, degree E x ≤ d x) ∧ (∑ x ∈ A, d x) = 2*E.length + b ∧
      bridges E = k ∧ ∃ x ∈ A, degree E x < d x := by
  obtain ⟨E,w,lo,h,s⟩ := m
  refine ⟨E,w,lo,h,s,?_⟩
  by_contra! u
  have t : ∑ x ∈ A, d x ≤ ∑ x ∈ A, degree E x := sum_le_sum u
  rw [h,mass w] at t
  omega

theorem Partial.exact (m : Partial d S 0 k) : Attains d S k := by
  obtain ⟨E,w,lo,h,s⟩ := m
  refine ⟨E,⟨w,?_⟩,s⟩
  intro x hx
  by_contra q
  have t := sum_lt_sum lo ⟨x,hx,lt_of_le_of_ne (lo _ hx) q⟩
  rw [h,mass w] at t
  omega


theorem Partial.append {j q : ℕ} (m : Partial d A b k) (n : Partial d B j q)
    (dis : Disjoint A B) : Partial d (A ∪ B) (b+j) (k+q) := by
  obtain ⟨E,w,lo,h,rfl⟩ := m
  obtain ⟨F,t,le,s,rfl⟩ := n
  refine ⟨E ++ F,w.append t,?_,?_,?_⟩
  · intro x hx
    rw [degree_append]
    rcases mem_union.mp hx with hx | hx
    · simpa [outside t (disjoint_left.mp dis hx)] using lo x hx
    · simpa [outside w (disjoint_right.mp dis hx)] using le x hx
  · rw [sum_union dis,h,s,List.length_append]
    omega
  · simpa using bridges_join w t dis (by simp [Link] : Link [] A B)

theorem Partial.attach {j q : ℕ} (m : Partial d A b k) (n : Partial d B j q)
    (dis : Disjoint A B) (p : 0 < b) (r : 0 < j) :
    Partial d (A ∪ B) (b+j-2) (k+q+1) := by
  obtain ⟨E,w,lo,h,rfl,x,hx,lx⟩ := m.witness p
  obtain ⟨F,t,le,s,rfl,y,hy,ly⟩ := n.witness r
  have ne : x ≠ y := fun e ↦ disjoint_left.mp dis hx (e.symm ▸ hy)
  refine ⟨_,(w.append t).cons (mem_union_left _ hx) (mem_union_right _ hy) ne,?_,?_,?_⟩
  · intro z hz
    rw [degree_cons,degree_append]
    rcases mem_union.mp hz with hz | hz
    · have out := disjoint_left.mp dis hz
      have n : y ≠ z := fun e ↦ out (e ▸ hy)
      simp only [n,↓reduceIte,outside t out]
      split
      · subst z
        omega
      · simpa using lo z hz
    · have out := disjoint_right.mp dis hz
      have n : x ≠ z := fun e ↦ out (e ▸ hx)
      simp only [n,↓reduceIte,outside w out]
      split
      · subst z
        omega
      · simpa using le z hz
  · rw [sum_union dis,h,s,List.length_cons,List.length_append]
    omega
  · have e := bridges_join w t dis (H := [(x,y)]) (by simp [Link,hx,hy])
    simpa [add_comm,add_left_comm,add_assoc] using e

theorem exchange (good : Good d A k) (hx : x ∈ A)
    (hy : y ∉ A) (le : d x ≤ d y) :
    Good d (insert y (A.erase x)) (k + (d y - d x)) := by
  rcases good with ⟨z,rfl,rfl⟩ | ⟨size,lo,e,sum,n,cap⟩
  · obtain rfl := mem_singleton.mp hx
    exact .inl ⟨y,by simp,by omega⟩
  have miss : y ∉ A.erase x := fun h ↦ hy (mem_of_mem_erase h)
  have len : (insert y (A.erase x)).card = A.card := by
    rw [card_insert_of_notMem miss,card_erase_of_mem hx]
    omega
  refine .inr ⟨by omega,?_,e,?_,by omega,?_⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl|h
    · exact (lo x hx).trans le
    · exact lo z (mem_of_mem_erase h)
  · rw [sum_insert miss]
    have := sum_erase_add A d hx
    omega
  · intro z hz
    rcases mem_insert.mp hz with rfl|h
    · have := cap x hx
      omega
    · have := cap z (mem_of_mem_erase h)
      omega

end BridgeRange
