module

public import KernelParity.Insertion

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace KernelParity


variable {n : ℕ} (G : Graph n) (x : Fin n) (y : Fin (n+1))

lemma strong_contract (h : Strong (expand G x y)) : Strong G := by
  intro P hp a b ha
  let Q := y.insertNth (α := fun _ => Prop) (P x) P
  have hq : ∀ i j, 0 < expand G x y i j → Q i → Q j := by
    refine Fin.succAboveCases y ?_ ?_
    · refine Fin.succAboveCases y ?_ ?_
      · simp
      · intro j
        simp only [expand_yj,Q,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
        exact hp x j
    · intro i
      refine Fin.succAboveCases y ?_ ?_
      · by_cases hx : i = x <;> simp [Q,hx]
      · intro j
        by_cases hx : i = x
        · simp [hx]
        simp only [Q,Fin.insertNth_apply_succAbove,expand_ij,ite_eq_right hx]
        exact hp i j
  have hm := h Q hq (y.succAbove a) (y.succAbove b)
  simp only [Q,Fin.insertNth_apply_succAbove] at hm
  exact hm ha

lemma strong_expand (h : Strong G) (hx : 0 < outdeg G x) : Strong (expand G x y) := by
  intro P hp
  let Q := fun i => P (y.succAbove i)
  have hxy : Q x → P y := hp _ _ (by simp)
  have hc : ∀ i j, 0 < G i j → Q i → Q j := by
    intro i j he hi
    by_cases hix : i = x
    · subst i
      exact hp _ _ (by simpa using he) (hxy hi)
    · exact hp _ _ (by simpa [hix] using he) hi
  have hold : ∀ i, Q i → ∀ j, P j := by
    intro i hi
    exact Fin.succAboveCases y (hxy (h Q hc i x hi)) (fun j => h Q hc i j hi)
  obtain ⟨t,_,ht⟩ := exists_ne_zero_of_sum_ne_zero (f := G x) (Nat.ne_of_gt hx)
  refine Fin.succAboveCases y ?_ ?_
  · intro j hy
    exact hold t (hp _ _ (by simpa using Nat.pos_of_ne_zero ht) hy) j
  · exact fun i j hi => hold i hi j

/-- Insertion at a mixed vertex preserves reduction, connectivity and excess. See `lem:split`. -/
theorem split_kernel {n r : ℕ} (G : Graph n) (x : Fin n) (y : Fin (n+1)) :
    Kernel r (expand G x y) ↔ Kernel r G ∧ Mixed G x := by
  constructor
  · rintro ⟨hr,hs,ha⟩
    obtain ⟨h,hx⟩ := (reduced_iff G x y).mp hr
    rw [arcs_expand] at ha
    exact ⟨⟨h,strong_contract G x y hs,by omega⟩,hx⟩
  · rintro ⟨⟨hr,hs,ha⟩,hx⟩
    refine ⟨(reduced_iff G x y).mpr ⟨hr,hx⟩,
      strong_expand G x y hs (hr x).2.1,?_⟩
    rw [arcs_expand]
    omega

end KernelParity
