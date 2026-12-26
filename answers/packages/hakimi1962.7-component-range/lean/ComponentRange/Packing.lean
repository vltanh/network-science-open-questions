module

public import ComponentRange.Defs

public section

namespace ComponentRange

open Finset
variable {V : Type*} [DecidableEq V] {P Q : Finset V → Prop} {d : V → ℕ}
  {A B S : Finset V} {x y : V} {k l : ℕ}

theorem Packed.add (p : P A) (hd : Disjoint A B) (tail : Packed P B k) :
    Packed P (A ∪ B) (k+1) := by
  rw [Packed]
  exact ⟨A, B, rfl, hd, p, tail⟩

theorem Packed.one (p : P A) : Packed P A 1 := by
  rw [Packed]
  exact ⟨A, ∅, (union_empty _).symm, by simp, p, by rw [Packed]⟩

theorem Packed.both (pa : Packed P A k) (pb : Packed P B l) (hd : Disjoint A B) :
    Packed P (A ∪ B) (k+l) := by
  induction k generalizing A with
  | zero =>
    rw [Packed] at pa
    simpa [pa] using pb
  | succ k ih =>
    rw [Packed] at pa
    obtain ⟨U,T,rfl,dis,pu,pt⟩ := pa
    obtain ⟨ub,tb⟩ := disjoint_union_left.mp hd
    rw [union_assoc, Nat.succ_add]
    exact .add pu (disjoint_union_right.mpr ⟨dis,ub⟩) (ih pt tb)

theorem Packed.change (p : Packed P S k) (f : ∀ A ⊆ S, P A → Q A) :
    Packed Q S k := by
  induction k generalizing S with
  | zero => rw [Packed] at *; assumption
  | succ k ih =>
    rw [Packed] at p
    obtain ⟨A,B,rfl,dis,a,b⟩ := p
    exact .add (f A subset_union_left a) dis (ih b fun C sub ↦ f C (sub.trans subset_union_right))

theorem Packed.bound (p : Packed P S k) (f : ∀ A, P A → A.Nonempty) :
    k ≤ S.card := by
  induction k generalizing S with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [Packed] at p
    obtain ⟨A,B,rfl,dis,a,b⟩ := p
    rw [card_union_of_disjoint dis]
    have := ih b
    have := card_pos.mpr (f A a)
    omega

theorem Packed.split (p : Packed P S (k+1)) {x : V} (hx : x ∈ S) :
    ∃ A B, S = A ∪ B ∧ Disjoint A B ∧ x ∈ A ∧ P A ∧ Packed P B k := by
  induction k generalizing S with
  | zero =>
    rw [Packed] at p
    obtain ⟨A,B,rfl,dis,a,b⟩ := p
    have := b
    rw [Packed] at this
    exact ⟨A,B,rfl,dis,by simpa [this] using hx,a,b⟩
  | succ k ih =>
    rw [Packed] at p
    obtain ⟨A,B,rfl,dis,a,b⟩ := p
    rcases mem_union.mp hx with h | h
    · exact ⟨A,B,rfl,dis,h,a,b⟩
    obtain ⟨U,T,rfl,ut,xu,u,t⟩ := ih b h
    obtain ⟨au,at'⟩ := disjoint_union_right.mp dis
    refine ⟨U,A∪T,?_,disjoint_union_right.mpr ⟨au.symm,ut⟩,xu,u,.add a at' t⟩
    rw [← union_assoc, union_comm A, union_assoc]

theorem peel {x : V} (hx : x ∈ S) :
    Packed (Balanced d) S (k+1) ↔
      ∃ A ⊆ S, x ∈ A ∧ Balanced d A ∧ Packed (Balanced d) (S \ A) k := by
  constructor
  · intro h
    obtain ⟨A,B,rfl,dis,xa,a,b⟩ := h.split hx
    exact ⟨A,subset_union_left,xa,a,by rwa [union_sdiff_cancel_left dis]⟩
  · rintro ⟨A,sub,_,a,b⟩
    rw [← union_sdiff_of_subset sub]
    exact .add a disjoint_sdiff b

omit [DecidableEq V] in
theorem make_balanced {m : ℕ} (ne : S.Nonempty) (pos : ∀ v ∈ S, 0 < d v)
    (sum : (∑ v ∈ S, d v) = 2*m) (mx : ∀ v ∈ S, d v ≤ m) : Balanced d S := by
  have e : edges d S = m := by unfold edges; omega
  exact ⟨ne,pos,by rwa [e],by rwa [e]⟩

omit [DecidableEq V] in
theorem Balanced.size (a : Balanced d A) : 1 < A.card := by
  have n := card_pos.mpr a.1
  by_contra le
  obtain ⟨v, rfl⟩ := card_eq_one.mp (show A.card = 1 by omega)
  have s := a.2.2.1
  rw [sum_singleton] at s
  have := a.2.1 v (by simp)
  have := a.2.2.2 v (by simp)
  omega

theorem combine (a : Balanced d A) (b : Balanced d B) (dis : Disjoint A B) :
    Balanced d (A ∪ B) ∧ edges d (A ∪ B) = edges d A + edges d B := by
  have eq : (∑ v ∈ A ∪ B, d v) = 2*(edges d A + edges d B) := by
    rw [sum_union dis,a.2.2.1,b.2.2.1,Nat.left_distrib]
  refine ⟨make_balanced (a.1.mono subset_union_left) ?_ eq ?_, by unfold edges at *; omega⟩
  · intro v hv
    exact (mem_union.mp hv).elim (a.2.1 v) (b.2.1 v)
  · intro v hv
    rcases mem_union.mp hv with h | h
    · exact (a.2.2.2 v h).trans (Nat.le_add_right ..)
    · exact (b.2.2.2 v h).trans (Nat.le_add_left ..)

theorem equal_pair (ne : x ≠ y) (pos : 0 < d x) (eq : d x = d y) :
    Full d {x,y} := by
  have sum : (∑ v ∈ ({x,y} : Finset V), d v) = 2*d x := by
    rw [sum_pair ne, ←eq, two_mul]
  have e : edges d {x,y} = d x := by unfold edges; omega
  refine ⟨make_balanced (by simp) ?_ sum ?_, ?_⟩
  · simp [eq] at pos ⊢
    exact pos
  · intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl <;> omega
  · rw [e]
    simp [ne]
    exact pos

theorem exchange (ha : Balanced d A) (hb : Balanced d B)
    (dis : Disjoint A B) (hx : x ∈ A) (hy : y ∈ B) (eq : d x = d y) :
    Balanced d {x,y} ∧ Balanced d (A.erase x ∪ B.erase y) := by
  have ne : x ≠ y := by rintro rfl; exact disjoint_left.mp dis hx hy
  have sub : Disjoint (A.erase x) (B.erase y) :=
    dis.mono (erase_subset ..) (erase_subset ..)
  have xa := ha.2.2.2 x hx
  have yb := hb.2.2.2 y hy
  have sum : (∑ v ∈ A.erase x ∪ B.erase y, d v) =
      2 * (edges d A + edges d B - d x) := by
    rw [sum_union sub]
    have s := add_sum_erase A d hx
    have t := add_sum_erase B d hy
    rw [ha.2.2.1] at s
    rw [hb.2.2.1] at t
    omega
  have pos : (A.erase x).Nonempty := card_pos.mp (by
    have := ha.size
    have := card_erase_add_one hx
    omega)
  refine ⟨(equal_pair ne (ha.2.1 x hx) eq).1, make_balanced (pos.mono subset_union_left) ?_ sum ?_⟩
  · intro v hv
    rcases mem_union.mp hv with h | h
    · exact ha.2.1 v (mem_of_mem_erase h)
    · exact hb.2.1 v (mem_of_mem_erase h)
  · intro v hv
    rcases mem_union.mp hv with h | h
    · have := ha.2.2.2 v (mem_of_mem_erase h)
      omega
    · have := hb.2.2.2 v (mem_of_mem_erase h)
      omega

end ComponentRange
