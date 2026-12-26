module

public import BridgeRange.Matching

public section

namespace BridgeRange

open Finset
variable {V : Type*} [DecidableEq V] {d : V → ℕ} {S A B : Finset V}
  {E F : List (V × V)} {x y : V} {b p k : ℕ}

private theorem Plan.leaf_or (h : Plan (Good d) S b p) :
    (∃ A B v q, S = A ∪ B ∧ Disjoint A B ∧ Good d A 1 ∧ Plan (Good d) B v q ∧
      b = 1+v ∧ p = 1+q) ∨ 2*p ≤ b := by
  induction h with
  | nil => exact .inr le_rfl
  | @cons A B u v q dis g t ih =>
    by_cases n : u = 1
    · subst u
      exact .inl ⟨A,B,v,q,rfl,dis,g,t,rfl,rfl⟩
    rcases ih with ⟨C,D,s,z,rfl,cd,f,N,rfl,rfl⟩ | e
    · obtain ⟨ac,ad⟩ := disjoint_union_right.mp dis
      exact .inl ⟨C,A ∪ D,u+s,nz u+z,union_left_comm _ _ _,
        disjoint_union_right.mpr ⟨ac.symm,cd⟩,f,.cons ad g N,add_left_comm _ _ _,
        add_left_comm _ _ _⟩
    · right
      unfold nz
      split <;> omega

omit [DecidableEq V] in
theorem Good.account (g : Good d A b) :
    ∃ r, (∑ v ∈ A, d v) = 2*r+b ∧ ∀ v ∈ A, d v ≤ r+b := by
  rcases g with ⟨x,rfl,rfl⟩ | ⟨_,_,r,sum,_,cap⟩
  · exact ⟨0,by simp,by simp⟩
  · exact ⟨r,sum,cap⟩

theorem Plan.account (h : Plan (Good d) S b p) :
    p ≤ b ∧ ∃ r, (∑ v ∈ S, d v) = 2*r+b := by
  induction h with
  | nil => exact ⟨le_rfl,0,by simp⟩
  | cons dis g _ ih =>
    obtain ⟨n,r,m⟩ := ih
    obtain ⟨t,q,_⟩ := g.account
    exact ⟨by unfold nz; split <;> omega,t+r,by rw [sum_union dis,q,m]; omega⟩

private theorem Plan.odd (h : Plan (Good d) S b p) (small : b < 2*p)
    (odd : b%2=1) : Side d S := by
  obtain ⟨_,r,sum⟩ := h.account
  refine ⟨r+b/2,by omega,?_⟩
  intro x hx
  obtain ⟨A,B,u,v,q,rfl,dis,t,g,m,rfl,rfl⟩ := h.extract hx
  obtain ⟨i,a,c⟩ := g.account
  obtain ⟨qv,j,l⟩ := m.account
  have := c x t
  rw [sum_union dis,a,l] at sum
  unfold nz at small
  split at small <;> omega

private theorem Side.build (h : Side d S) (pos : ∀ x ∈ S, 0 < d x) :
    ∃ k, Partial d S 1 k := by
  obtain ⟨r,sum,cap⟩ := h
  have n : S.Nonempty := by
    by_contra! t
    simp [t] at sum
  obtain ⟨x,hx,big⟩ := S.exists_max_image d n
  by_cases two : 2 ≤ d x
  · let f (v : V) := if x = v then d v - 1 else d v
    have low (v) (hv : v ∈ S) : 0 < f v := by
      by_cases e : x = v
      · subst v
        simp [f]; omega
      · simp [f,e,pos _ hv]
    have hi (v) (hv : v ∈ S) : f v ≤ r := by
      by_cases e : x = v
      · subst v
        have := cap x hx
        simp [f]; omega
      · have t := single_le_sum (f := d) (fun _ _ ↦ Nat.zero_le _)
          (mem_erase.mpr ⟨Ne.symm e,hv⟩)
        have u := sum_erase_add S d hx
        have l := big v hv
        simp [f,e]
        omega
    have total : (∑ v ∈ S, f v) = 2*r := by
      have t : (∑ v ∈ S.erase x, f v) = ∑ v ∈ S.erase x, d v :=
        sum_congr rfl fun v hv ↦ by simp [f,Ne.symm (mem_erase.mp hv).1]
      rw [← sum_erase_add S _ hx,t]
      have u := sum_erase_add S d hx
      simp [f]
      omega
    have e : edges f S = r := by unfold edges; omega
    have bal : Balanced f S := ⟨n,low,by rw [e,total],fun v hv ↦ e.symm ▸ hi v hv⟩
    obtain ⟨E,⟨w,eq⟩,_⟩ := (minimum_count bal).1
    refine ⟨_,E,w,?_,?_,rfl⟩
    · intro v hv
      rw [eq v hv]
      unfold f
      split <;> omega
    · rw [← mass w,sum_congr rfl (fun v hv ↦ eq v hv),total,sum]
  · have one (v) (hv : v ∈ S) : d v = 1 := by
      have := big v hv
      have g := pos _ hv
      omega
    rw [sum_const_nat one,mul_one] at sum
    let A := S.erase x
    have len : A.card = 2*r := by unfold A; rw [card_erase_of_mem hx]; omega
    have m := leaves_plan (A := A) (d := d) (fun w hw ↦ one w (mem_of_mem_erase hw))
    rw [len] at m
    have z : Attains d A r := spectrum.mpr ⟨_,m,by unfold nz; split <;> omega⟩
    obtain ⟨E,⟨w,eq⟩,t⟩ := z
    have t0 : Partial d A 0 r := by
      refine ⟨E,w,fun v hv ↦ (eq v hv).le,?_,t⟩
      rw [add_zero,← mass w,sum_congr rfl (fun v hv ↦ eq v hv)]
    have g : Good d {x} 1 := .inl ⟨x,rfl,one x hx⟩
    have out := g.partial.append t0 (disjoint_singleton_left.mpr (notMem_erase x S))
    exact ⟨r,by simpa [A,insert_erase hx] using out⟩

theorem some_bridge (pos : ∀ x ∈ S, 0 < d x) :
    (∃ t, 0 < t ∧ Attains d S t) ↔
      ∃ A B, S = A ∪ B ∧ Disjoint A B ∧ Side d A ∧ Side d B := by
  constructor
  · rintro ⟨t,gt,h⟩
    obtain ⟨p,m,c⟩ := decompose h
    rw [show nz t = 1 by simp [nz,gt.ne']] at c
    obtain ⟨A,B,v,q,rfl,dis,g,L,a,b⟩ := m.leaf_or.resolve_right (by omega)
    exact ⟨A,B,rfl,dis,g.account,L.odd (by omega) (by omega)⟩
  · rintro ⟨A,B,rfl,dis,l,r⟩
    obtain ⟨k,m⟩ := l.build (fun v hv ↦ pos v (mem_union_left _ hv))
    obtain ⟨j,n⟩ := r.build (fun v hv ↦ pos v (mem_union_right _ hv))
    exact ⟨k+j+1,by omega,(m.attach n dis (by decide) (by decide)).exact⟩

end BridgeRange
