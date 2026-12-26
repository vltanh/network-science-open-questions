module

public import BridgeRange.Blocks

public section

namespace BridgeRange

open Finset
variable {V : Type*} [DecidableEq V] {d : V → ℕ} {S A B : Finset V}
  {E F : List (V × V)} {x y : V} {b p k : ℕ}

/-- Partial realizations with a total of b free ends, p positive demands
and k bridges inside the pieces. -/
private inductive Pool (d : V → ℕ) : Finset V → ℕ → ℕ → ℕ → Prop where
  | nil : Pool d ∅ 0 0 0
  | cons {A B : Finset V} {u v p j k : ℕ} (dis : Disjoint A B)
      (head : Partial d A u j) (tail : Pool d B v p k) :
      Pool d (A ∪ B) (u+v) (nz u+p) (j+k)

private theorem pool_of_plan (h : Plan (Good d) S b p) : Pool d S b p 0 := by
  induction h with
  | nil => exact .nil
  | cons a b _ ih => exact .cons a b.partial ih

private theorem Pool.merge (h : Pool d S b p k) : Partial d S b k := by
  induction h with
  | nil => exact ⟨[],by simp [Within],by simp,by simp,rfl⟩
  | cons dis t _ ih => exact t.append ih dis

private theorem Pool.count (h : Pool d S b p k) : p ≤ b := by
  induction h with
  | nil => omega
  | cons _ _ _ ih => unfold nz; split <;> omega

private def Pick (d : V → ℕ) (S : Finset V) (b p k : ℕ) (Q : ℕ → Prop) : Prop :=
  ∃ A B u v q i j, S = A ∪ B ∧ Disjoint A B ∧ b = u+v ∧ p = nz u+q ∧ k = i+j ∧
    Q u ∧ Partial d A u i ∧ Pool d B v q j

private theorem Pool.pick_or (h : Pool d S b p k) (Q : ℕ → Prop) (R : ℕ → ℕ → Prop)
    (zero : R 0 0) (step : ∀ u v z, ¬Q u → R v z → R (u+v) (nz u+z)) :
    Pick d S b p k Q ∨ R b p := by
  induction h with
  | nil => exact .inr zero
  | @cons A B u v z i j dis L H ih =>
    by_cases found : Q u
    · exact .inl ⟨A,B,u,v,z,i,j,rfl,dis,rfl,rfl,rfl,found,L,H⟩
    rcases ih with ⟨C,D,s,t,r,a,m,rfl,cd,rfl,rfl,rfl,q,N,W⟩ | ih
    · obtain ⟨ac,ad⟩ := disjoint_union_right.mp dis
      exact .inl ⟨C,A ∪ D,s,u+t,nz u+r,a,i+m,union_left_comm _ _ _,
        disjoint_union_right.mpr ⟨ac.symm,cd⟩,add_left_comm _ _ _,add_left_comm _ _ _,
        add_left_comm _ _ _,q,N,.cons ad L W⟩
    · exact .inr (step u v z found ih)

private theorem Pool.leaf (h : Pool d S b p k) (lt : b < 2*p) :
    Pick d S b p k (fun u ↦ u = 1) := by
  refine (h.pick_or _ (fun v z ↦ 2*z ≤ v) le_rfl ?_).resolve_right (by omega)
  intro u v z n r
  unfold nz
  split <;> omega

private theorem Pool.partner (h : Pool d S b p k) (lt : 0 < b) :
    Pick d S b p k (fun u ↦ 0 < u ∧ (p < b → 1 < u)) := by
  by_cases gap : p < b
  · refine (h.pick_or _ (fun v z ↦ v ≤ z) le_rfl ?_).resolve_right (by omega)
    intro u v z n r
    unfold nz
    split <;> omega
  · refine (h.pick_or _ (fun v _ ↦ v = 0) rfl ?_).resolve_right (by omega)
    intro u v z n r
    have : u = 0 := by
      by_contra g
      exact n ⟨by omega,fun i ↦ False.elim (gap i)⟩
    omega

private theorem assemble (m : ℕ) (h : Pool d S b p k) (sum : b = 2*m)
    (bound : m + nz m ≤ p) : Attains d S (k+m) := by
  induction m generalizing S b p k with
  | zero =>
    rw [sum] at h
    exact h.merge.exact
  | succ m ih =>
    have n : nz (m+1) = 1 := by simp [nz]
    obtain ⟨A,B,u,v,q,i,j,rfl,dis,rfl,rfl,rfl,rfl,L,H⟩ := h.leaf (by omega)
    have one : nz 1 = 1 := rfl
    obtain ⟨C,D,u,v,r,a,t,rfl,cd,rfl,rfl,rfl,⟨pos,gap⟩,N,W⟩ := H.partner (by omega)
    obtain ⟨ac,ad⟩ := disjoint_union_right.mp dis
    have new := Pool.cons (disjoint_union_left.mpr ⟨ad,cd⟩) (L.attach N ac (by decide) pos) W
    have val : nz u = 1 := by simp [nz,pos.ne']
    have upper := W.count
    have count : m + nz m ≤ nz (1+u-2)+r := by
      by_cases high : 1 < u
      · have x : nz (1+u-2) = 1 := by unfold nz; split <;> omega
        unfold nz at *
        split_ifs at * <;> omega
      · have z : nz u+r ≥ u+v := le_of_not_gt (fun a ↦ high (gap a))
        unfold nz at *
        split_ifs at * <;> omega
    rw [← union_assoc,show i+(a+t)+(m+1) = i+a+1+t+m by omega]
    exact ih new (by omega) count

theorem spectrum :
    Attains d S k ↔ ∃ p, Plan (Good d) S (2*k) p ∧ k + nz k ≤ p := by
  refine ⟨decompose,?_⟩
  rintro ⟨p,h,c⟩
  simpa using assemble k (pool_of_plan h) rfl c

end BridgeRange
