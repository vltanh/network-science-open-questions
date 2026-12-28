module

public import KernelParity.Degree

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace KernelParity


variable {n : ℕ} (G : Graph n) (x : Fin n) (y : Fin (n+1))

@[simp] lemma expand_yy : expand G x y y y = 0 := by
  simp [expand]

@[simp] lemma expand_yj (j : Fin n) :
    expand G x y y (y.succAbove j) = G x j := by
  simp [expand]

@[simp] lemma expand_iy (i : Fin n) :
    expand G x y (y.succAbove i) y = if i = x then 1 else 0 := by
  simp [expand]

@[simp] lemma expand_ij (i j : Fin n) :
    expand G x y (y.succAbove i) (y.succAbove j) = if i = x then 0 else G i j := by
  simp [expand]

@[simp] lemma indeg_new : indeg (expand G x y) y = 1 := by
  unfold indeg
  rw [Fin.sum_univ_succAbove _ y]
  simp

@[simp] lemma outdeg_new : outdeg (expand G x y) y = outdeg G x := by
  unfold outdeg
  rw [Fin.sum_univ_succAbove _ y]
  simp

@[simp] lemma indeg_old (j : Fin n) : indeg (expand G x y) (y.succAbove j) = indeg G j := by
  unfold indeg
  rw [Fin.sum_univ_succAbove _ y,expand_yj]
  simp only [expand_ij]
  rw [← add_sum_erase univ (fun i => G i j) (mem_univ x)]
  congr 1
  rw [← add_sum_erase univ (fun i => if i = x then 0 else G i j) (mem_univ x)]
  rw [ite_eq_left rfl,zero_add]
  exact sum_congr rfl (fun _ hi => ite_eq_right (mem_erase.mp hi).1)

@[simp] lemma outdeg_old (i : Fin n) :
    outdeg (expand G x y) (y.succAbove i) = if i = x then 1 else outdeg G i := by
  unfold outdeg
  rw [Fin.sum_univ_succAbove _ y]
  by_cases hx : i = x <;> simp [hx]

@[simp] lemma arcs_expand : arcs (expand G x y) = arcs G + 1 := by
  unfold arcs
  rw [Fin.sum_univ_succAbove _ y,outdeg_new]
  simp only [outdeg_old]
  rw [← add_sum_erase univ (outdeg G) (mem_univ x),
    ← add_sum_erase univ (fun i => if i = x then 1 else outdeg G i) (mem_univ x)]
  have he : (∑ i ∈ univ.erase x, if i = x then 1 else outdeg G i) =
      ∑ i ∈ univ.erase x, outdeg G i :=
    sum_congr rfl (fun _ hi => ite_eq_right (mem_erase.mp hi).1)
  rw [he,ite_eq_left rfl]
  omega

lemma reduced_iff :
    Reduced (expand G x y) ↔ Reduced G ∧ Mixed G x := by
  constructor
  · intro h
    have ha := h y
    have hb := h (y.succAbove x)
    simp only [indeg_new,outdeg_new,indeg_old,outdeg_old,ite_true] at ha hb
    refine ⟨fun i => ?_,by unfold Mixed; omega⟩
    by_cases hi : i = x
    · subst i
      omega
    have ht := h (y.succAbove i)
    simpa only [indeg_old,outdeg_old,ite_eq_right hi] using ht
  · rintro ⟨h,ha,hb⟩
    refine Fin.succAboveCases y ?_ ?_
    · rw [indeg_new,outdeg_new]
      omega
    · intro i
      rw [indeg_old,outdeg_old]
      by_cases hi : i = x
      · subst i
        rw [ite_eq_left rfl]
        omega
      · rw [ite_eq_right hi]
        exact h i

end KernelParity
