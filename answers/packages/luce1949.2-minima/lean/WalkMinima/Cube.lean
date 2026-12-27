module

public import WalkMinima.Wedge

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace WalkMinima

variable {V : Type} [Fintype V]

theorem weight_bound {G : SimpleGraph V} {i : V} {e : ℤ}
    (h : ∀ z ∈ part G i, z ≠ i → size G z ≤ e) :
    weight G i ≤ size G i + (size G i - 1) * e := by
  have a := sum_le_card_nsmul ((part G i).erase i) (size G) e
    (fun z hz => h z (mem_erase.mp hz).2 (mem_erase.mp hz).1)
  have mem : i ∈ part G i := by simp
  have c : (#((part G i).erase i) : ℤ) = size G i - 1 := by
    rw [card_erase_of_mem mem, Nat.cast_sub (card_pos.mpr ⟨i, mem⟩)]
    simp [size]
  rw [nsmul_eq_mul, c] at a
  rw [weight, ← add_sum_erase _ _ mem]
  exact add_le_add_right a _

theorem overlap_bound {G : SimpleGraph V} {i j : V} (ne : i ≠ j) (miss : ¬ G.Adj i j) :
    size G i + size G j ≤ ∑ z ∈ part G i, overlap G z j := by
  have mem : j ∈ part G i := (mem_part G i j).mpr miss
  have rev := (part_symm G i j).mpr mem
  have lo (z : V) (hz : z ∈ part G i) :
      1 + (if z = i then (1 : ℤ) else 0) + (if z = j then size G j - 1 else 0)
      ≤ overlap G z j := by
    by_cases a : z = j
    · subst z
      simp [ne.symm, overlap, size]
    rw [ite_eq_right a, add_zero]
    by_cases b : z = i
    · rw [b, ite_eq_left rfl]
      have sub : ({i, j} : Finset V) ⊆ part G i ∩ part G j := by
        simp [insert_subset_iff, rev, mem]
      have h := card_le_card sub
      rw [card_pair ne] at h
      unfold overlap
      omega
    rw [ite_eq_right b, add_zero]
    have h : 0 < #(part G z ∩ part G j) := card_pos.mpr
      ⟨i, mem_inter.mpr ⟨(part_symm G i z).mpr hz, rev⟩⟩
    unfold overlap
    omega
  have h := sum_le_sum lo
  have mi : i ∈ part G i := by simp
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq', sum_ite_eq',
    ite_eq_left mi, ite_eq_left mem] at h
  unfold size at *
  omega

theorem cube_floor (v m : ℕ) :
    floorCount v m 3 = (v : ℤ) ^ 2 - 5 * v - 2 * m + 8 := by
  norm_num [floorCount, base, gap]
  ring

theorem cube_margin {a b v : ℤ} (ha : 1 ≤ a) (hb : 0 ≤ b)
    (sum : 2 * (a + b) ≤ v - 2) (big : 10 ≤ v) :
    3 * a * b ≤ (a + b - 1) * (v - 5) := by
  by_cases h : a + b = 1
  · rw [show b = 0 by omega, add_zero, show a = 1 by omega]
    simp
  have e : 2 ≤ a + b := by omega
  have q : 4 * a * b ≤ (a + b - 1) * (a + b + 2) := by
    nlinarith only [e, sq_nonneg (a - b)]
  have d : 3 * (a + b + 2) ≤ 4 * (v - 5) := by omega
  linarith only [q, mul_le_mul_of_nonneg_left d (show 0 ≤ a + b - 1 by omega)]

/-- A pair of incident deletions forces a cubic deficit. See `lem:cube`. -/
theorem cube_obstruction (G : SimpleGraph V) {m : ℕ} (b : Budget G m)
    (fit : 2 * m ≤ Fintype.card V) (order : 10 ≤ Fintype.card V) (bad : ¬ Paired G) :
    ∃ i j, i ≠ j ∧ walks G 3 i j ≤
      floorCount (Fintype.card V) m 3 - ((Fintype.card V : ℤ) - 5) := by
  obtain ⟨i, j, ne, miss, hi, cap, best⟩ := corner bad
  have hj := size_two ne.symm (show ¬G.Adj j i from fun a => miss a.symm)
  have a := weight_bound best
  have c := weight_bound (i := j) (G := G) (fun z _ _ => cap z)
  have d := overlap_bound ne miss
  have e := incident b ne
  have f := cube_margin (a := size G i - 2) (b := size G j - 2)
    (v := Fintype.card V) (by omega) (by omega) (by omega) (by omega)
  refine ⟨i, j, ne, ?_⟩
  rw [cube_value, (budget_iff G m).mp b, cube_floor]
  linarith only [a, c, d, f]

theorem cube_mixed (G : SimpleGraph V) {m : ℕ} (b : Budget G m) (p : Paired G)
    (order : 10 ≤ Fintype.card V) {i j : V} (ne : i ≠ j) (h : size G i + size G j < 4) :
    floorCount (Fintype.card V) m 3 + gap 3 < walks G 3 i j := by
  have a : G.Adj i j := by
    by_contra miss
    have := size_two ne miss
    have := size_two ne.symm (show ¬G.Adj j i from fun a => miss a.symm)
    omega
  have hi := one_le G i
  have hj := one_le G j
  have cases : (size G i = 1 ∧ size G j = 1) ∨ (size G i = 1 ∧ size G j = 2) ∨
      (size G i = 2 ∧ size G j = 1) := by omega
  rw [show (3 : ℕ) = 2 + 1 from rfl, paired_walks G b p, ite_eq_left a]
  rcases cases with ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩ <;>
    rw [u, v] <;> norm_num [base, floorCount, gap] <;>
    linarith only [show (10 : ℤ) ≤ Fintype.card V by omega]

end WalkMinima
