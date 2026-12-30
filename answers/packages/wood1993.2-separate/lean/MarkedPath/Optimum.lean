module

public import MarkedPath.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace MarkedPath
open Node

variable {V : Type}


private theorem outZ (H : Core V) (j : V) (h : aug H H.z j) : j = H.x := by
  rcases h with h|⟨_,h,_⟩|⟨h,_⟩
  · exact (H.out _).mp h
  · contradiction
  · exact (H.az h.symm).elim

private theorem row (H : Core V) (i j : Node V) (h : link H i j) :
    (test H).a j - (test H).a i ≤ (test H).b (i,j) + (test H).g (i,j) := by
  cases i <;> cases j <;> simp only [link] at h
  all_goals try subst_vars
  all_goals norm_num [test, marks, exits, H.dz, H.az]
  rename_i i j
  by_cases hi : i = H.z
  · subst i
    have hx := outZ H j h
    subst j
    norm_num [H.zx.symm]
  · by_cases hj : j = H.z <;> norm_num [hi,hj]

/-- The fractional assignment satisfies the LP and has value one. See `lem:point`. -/
theorem admissible (V : Type) [Fintype V] (H : Core V) :
    Feasible H (test H) ∧ (∑ e, (test H).b e) = 1 ∧ (test H).a U = 1/3 := by
  have sb : ∑ e, (test H).b e = 1 := by
    rw [← sum_subset (subset_univ (marks H)) (f := (test H).b) (by
      intro e _ he; simp [test,he])]
    norm_num [marks,test]
  have sg : ∑ e, (test H).g e = 2 := by
    rw [← sum_subset (subset_univ (exits H)) (f := (test H).g) (by
      intro e _ he; simp [test,he])]
    norm_num [exits,test]
  refine ⟨⟨?_,?_,?_,by simp [test],by simp [test],row H,?_,sg.le⟩, sb, by simp [test]⟩
  · intro i
    simp only [test,box]
    split_ifs <;> norm_num
  · intro e
    simp only [test,box]
    split_ifs <;> norm_num
  · intro e
    simp only [test,box]
    split_ifs <;> norm_num
  · intro i j h
    have ok : (i,j) ∉ marks H ∧ (i,j) ∉ exits H := by
      constructor <;> intro he <;> simp only [marks,exits,mem_insert,mem_singleton,
        Prod.mk.injEq] at he <;> rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        exact h (by simp [link,aug,H.out])
    simp [test,ok]

private def lanes (H : Core V) : Finset (Edge V) :=
  {(S,U),(U,T),(S,K),(K,U),(U,W),(W,T),(S,O H.z),(O H.z,O H.x),
    (O H.x,O H.a),(O H.a,O H.d),(O H.d,T)}

private theorem evalLanes (H : Core V) (f : Edge V → ℝ) :
    ∑ e ∈ lanes H, f e =
      f (S,U) + (f (U,T) + (f (S,K) + (f (K,U) + (f (U,W) + (f (W,T) +
      (f (S,O H.z) + (f (O H.z,O H.x) + (f (O H.x,O H.a) +
      (f (O H.a,O H.d) + f (O H.d,T)))))))))) := by
  simp [lanes,H.az.symm,H.ax.symm,H.zx]

/-- Three disjoint source paths certify the LP lower bound. See `lem:minimum`. -/
theorem minimum (V : Type) [Fintype V] (H : Core V) (p : Point V) (h : Feasible H p) :
    1 ≤ ∑ e, p.b e := by
  have small : 3 ≤ ∑ e ∈ lanes H, (p.b e + p.g e) := by
    rw [evalLanes]
    linarith only [h.src,h.snk,h.row S U trivial,h.row U T trivial,
      h.row S K trivial,h.row K U trivial,h.row U W trivial,h.row W T trivial,
      h.row S (O H.z) rfl,h.row (O H.z) (O H.x) (Or.inl ((H.out _).mpr rfl)),
      h.row (O H.x) (O H.a) (Or.inr (.inl ⟨H.ax.symm,H.zx.symm,rfl⟩)),
      h.row (O H.a) (O H.d) (Or.inr (.inr ⟨rfl,rfl⟩)), h.row (O H.d) T rfl]
  have total := small.trans (sum_le_univ_sum_of_nonneg
    fun e => add_nonneg (h.cost e).1 (h.spend e).1)
  rw [sum_add_distrib] at total
  linarith [h.budget]

end MarkedPath
