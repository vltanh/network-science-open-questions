module

public import CriticalSlope.Decision
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

public section

open Real

namespace CriticalSlope


theorem increment {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (k : ℕ) :
    b * ((k:ℝ)+1) ^ (b-1) ≤ ((k:ℝ)+1)^b - (k:ℝ)^b := by
  have h : 0 < (k:ℝ)+1 := by positivity
  have t : -1 ≤ -1 / ((k:ℝ)+1) := by
    rw [le_div_iff₀ h]
    linarith [(Nat.cast_nonneg (α := ℝ) k)]
  have j := rpow_one_add_le_one_add_mul_self t hb.le hb'
  have idn : 1 + -1 / ((k:ℝ)+1) = (k:ℝ) / (k+1) := by field_simp; ring
  rw [idn, Real.div_rpow (by positivity) h.le] at j
  have h' : 0 < ((k:ℝ)+1)^b := by positivity
  have e := (div_le_iff₀ h').mp j
  rw [Real.rpow_sub_one h.ne']
  linarith [show (1 + b * (-1 / ((k:ℝ)+1))) * ((k:ℝ)+1)^b =
      ((k:ℝ)+1)^b - b * (((k:ℝ)+1)^b / (k+1)) by ring]

/-- The bound includes the cells meeting a seam. -/
theorem power_sum {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (n : ℕ) :
    (∑ k : Fin n, ((k.val:ℝ)+1) ^ (b-1)) ≤ (n:ℝ)^b / b := by
  rw [le_div_iff₀ hb, mul_comm,
    Fin.sum_univ_eq_sum_range (fun j => ((j:ℝ)+1)^(b-1)) n, Finset.mul_sum]
  have s := Finset.sum_le_sum (s := Finset.range n) fun k _ => increment hb hb' k
  have aux := Finset.sum_range_sub (fun k => (k:ℝ)^b) n
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, Real.zero_rpow hb.ne',
    sub_zero] at aux
  exact s.trans_eq aux

/-- Each distance to the union of two periodic seams is attained in one
of the four oriented directions. Each direction runs through all residues. -/
theorem shift_bound {n : ℕ} (hn : 0 < n) {q : Fin n → ℝ}
    {a R : ℝ} (ha : 0 < a) (ha' : a < 1/2) (hr : 0 ≤ R)
    (shift : Fin 4 → Equiv.Perm (Fin n))
    (point : ∀ j, ∃ u, q j ≤ R * (n:ℝ)^(1/2:ℝ) *
      (((shift u j).val:ℝ)+1)^(-1/2-a)) :
    ∑ j, q j ≤ n * (4 * R / (1/2-a) * (n:ℝ)^(-a)) := by
  let b := 1/2-a
  let w := fun j : Fin n => ((j.val:ℝ)+1) ^ (b-1)
  let c := R * (n:ℝ)^(1/2:ℝ)
  have h : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hb : 0 < b := by unfold b; linarith
  have hc : 0 ≤ c := by unfold c; positivity
  have one (j : Fin n) : q j ≤ ∑ u, c * w (shift u j) := by
    obtain ⟨u,hu⟩ := point j
    rw [show -1/2-a = b-1 by unfold b; ring] at hu
    apply le_trans hu
    exact Finset.single_le_sum (f := fun u => c * w (shift u j))
      (fun _ _ => by unfold w; positivity) (Finset.mem_univ u)
  have all (u : Fin 4) : ∑ j, c * w (shift u j) ≤ c * ((n:ℝ)^b / b) := by
    rw [← Finset.mul_sum, Equiv.sum_comp (shift u) w]
    exact mul_le_mul_of_nonneg_left (power_sum hb (by unfold b; linarith) n) hc
  apply (Finset.sum_le_sum (s := Finset.univ) fun j _ => one j).trans
  rw [Finset.sum_comm]
  apply (Finset.sum_le_sum (s := Finset.univ) fun u _ => all u).trans_eq
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have pw : (n:ℝ)^(1/2:ℝ) * (n:ℝ)^b = n * (n:ℝ)^(-a) := by
    rw [← Real.rpow_add h, show (1/2:ℝ)+b = 1+ -a by unfold b; ring,
      Real.rpow_add h, Real.rpow_one]
  unfold c
  push_cast
  calc
    _ = 4 * R / b * ((n:ℝ)^(1/2:ℝ) * (n:ℝ)^b) := by ring
    _ = _ := by rw [pw]; unfold b; ring

end CriticalSlope
