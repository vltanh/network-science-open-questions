module

public import SparseColours.Ranks

/-! Normalisation and rising moments of the retained order statistic. -/

@[expose] public section

namespace SparseColours

open scoped BigOperators Classical

noncomputable section

theorem rank_mass (M l r : ℕ) :
    ∑ m ∈ Finset.range M, m.choose l * (M - (m+1)).choose r =
      M.choose (l+r+1) := by
  induction M generalizing r with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    cases r with
    | zero =>
      have h := ih 0
      simp only [Nat.choose_zero_right, mul_one, Nat.add_zero] at h ⊢
      rw [h, Nat.choose_succ_succ, add_comm]
    | succ r =>
      rw [Nat.sub_self, Nat.choose_zero_succ, mul_zero, add_zero]
      have h :
          ∀ m ∈ Finset.range M, m.choose l * (M+1 - (m+1)).choose (r+1) =
          m.choose l * (M - (m+1)).choose r +
          m.choose l * (M - (m+1)).choose (r+1) := by
        intro m hm
        have := Finset.mem_range.mp hm
        rw [show M+1 - (m+1) = (M - (m+1))+1 by omega, Nat.choose_succ_succ, mul_add]
      rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, ih, ih, Nat.choose_succ_succ]
      simp only [Nat.succ_eq_add_one, ← Nat.add_assoc]

theorem rank_shift (M l r : ℕ) (f : ℕ → ℕ) :
    ∑ m ∈ Finset.range M, f (m+2) * (m+1) * (m.choose l * (M-(m+1)).choose r) =
      (l+1) * ∑ m ∈ Finset.range (M+1), f (m+1) *
        (m.choose (l+1) * (M+1-(m+1)).choose r) := by
  conv_rhs => rw [Finset.sum_range_succ', Nat.choose_zero_succ, zero_mul, mul_zero, add_zero,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [show M+1 - (m+1+1) = M - (m+1) by omega]
  calc
    _ = f (m+2) * ((m+1) * m.choose l) * (M-(m+1)).choose r := by ring
    _ = _ := by rw [Nat.add_one_mul_choose_eq]; ring

theorem rank_first (M l r : ℕ) :
    ∑ m ∈ Finset.range M, (m+1) * (m.choose l * (M-(m+1)).choose r) =
      (l+1) * (M+1).choose (l+r+2) := by
  have h := rank_shift M l r (fun _ => 1)
  simp only [one_mul, rank_mass, show l+1+r+1 = l+r+2 by omega] at h
  exact h

theorem rank_second (M l r : ℕ) :
    ∑ m ∈ Finset.range M, (m+2) * (m+1) * (m.choose l * (M-(m+1)).choose r) =
      (l+1) * (l+2) * (M+2).choose (l+r+3) := by
  have h := rank_shift M l r id
  simp only [id_eq, rank_first, show l+1+r+2 = l+r+3 by omega] at h
  rw [h]
  ring

end

end SparseColours
