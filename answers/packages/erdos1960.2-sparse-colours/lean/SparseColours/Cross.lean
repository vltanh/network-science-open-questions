module

public import SparseColours.Tests

/-! Mixed rising moments for two ranks in the same retained set. -/

@[expose] public section

namespace SparseColours

open scoped BigOperators Classical

noncomputable section

theorem rank_cross (M l k r : ℕ) :
    ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range j,
      (i+1) * (j+2) * (i.choose l * (j-(i+1)).choose k * (M-(j+1)).choose r) =
        (l+1) * (l+k+3) * (M+2).choose (l+k+r+4) := by
  have hinner (j : ℕ) : ∑ i ∈ Finset.range j,
      (i+1) * (j+2) * (i.choose l * (j-(i+1)).choose k * (M-(j+1)).choose r) =
      (j+2) * ((l+1) * (j+1).choose (l+k+2)) * (M-(j+1)).choose r := by
    rw [← rank_first j l k, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hmiddle (j : ℕ) :
      (l+k+2) * ((j+2) * ((l+1) * (j+1).choose (l+k+2)) * (M-(j+1)).choose r) =
      (l+1) * ((j+2) * (j+1) * (j.choose (l+k+1) * (M-(j+1)).choose r)) := by
    have h : (l+k+2) * (j+1).choose (l+k+2) = (j+1) * j.choose (l+k+1) := by
      rw [mul_comm]
      exact (Nat.add_one_mul_choose_eq j (l+k+1)).symm
    calc
      _ = (j+2) * (l+1) * ((l+k+2) * (j+1).choose (l+k+2)) * (M-(j+1)).choose r := by ring
      _ = _ := by rw [h]; ring
  simp_rw [hinner]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < l+k+2 by omega)
  rw [Finset.mul_sum]
  simp_rw [hmiddle]
  rw [← Finset.mul_sum, rank_second, show l+k+1+r+3 = l+k+r+4 by omega]
  ring

end

end SparseColours
