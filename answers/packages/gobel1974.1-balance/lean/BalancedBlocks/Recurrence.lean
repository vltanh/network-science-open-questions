module

public import BalancedBlocks.Main

@[expose] public section
open Finset Module Filter
open scoped Classical Topology
noncomputable section

namespace BalancedBlocks

variable {V E C : Type} [Fintype V] [Fintype E] [Fintype C]

namespace Wheel

variable (σ : Equiv.Perm C) (b : C) (r : C → ℝ)

omit [Fintype C] in
private theorem rational_step (α : ℚ)
    (orbit : ∀ i j : C, ∃ k : ℕ, (⇑σ)^[k] i = j)
    (one : r b = 1) (half : r (σ b) = 1 / 2)
    (recurrence : ∀ i, i ≠ b → (α : ℝ) * r i = r (σ.symm i) + r (σ i) - 2 * r i) :
    ∀ i, ∃ z : ℚ, (z : ℝ) = r i := by
  let R (i : C) := ∃ z : ℚ, (z : ℝ) = r i
  have start : R b ∧ R (σ b) := ⟨⟨1, by simp [one]⟩, ⟨1 / 2, by norm_num [half]⟩⟩
  have step (i : C) (h : R i ∧ R (σ i)) : R (σ i) ∧ R (σ (σ i)) := by
    by_cases hb : σ i = b
    · rw [hb]; exact start
    refine ⟨h.2, ?_⟩
    obtain ⟨u, hu⟩ := h.1
    obtain ⟨v, hv⟩ := h.2
    have e := recurrence (σ i) hb
    rw [σ.symm_apply_apply] at e
    refine ⟨α * v + 2 * v - u, ?_⟩
    push_cast
    rw [hu, hv]
    linarith
  have all (n : ℕ) : R ((⇑σ)^[n] b) ∧ R (σ ((⇑σ)^[n] b)) := by
    induction n with
    | zero => exact start
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step _ ih
  intro i
  obtain ⟨n, rfl⟩ := orbit b i
  exact (all n).1

private def Clears (d : ℕ) := 0 < d ∧ ∀ i, ∃ z : ℤ, (z : ℝ) = (d : ℝ) * r i

private theorem common_denominator (rat : ∀ i, ∃ z : ℚ, (z : ℝ) = r i) :
    ∃ d : ℕ, Clears r d := by
  choose z hz using rat
  refine ⟨∏ i, (z i).den, Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun i _ => (z i).den_pos.ne'), fun i => ?_⟩
  let d := ∏ j ∈ univ.erase i, (z j).den
  refine ⟨(d : ℤ) * (z i).num, ?_⟩
  rw [← prod_erase_mul _ (fun j => (z j).den) (mem_univ i), ← hz i, Rat.cast_def]
  change ((↑d * (z i).num : ℤ) : ℝ) = ((d * (z i).den : ℕ) : ℝ) * _
  have pos := (z i).den_pos
  push_cast
  field_simp

omit [Fintype C] in
private theorem descent (α : ℝ) (pos : 0 < α) (lt : α < 1)
    (one : r b = 1) (half : r (σ b) = 1 / 2) (ne : σ b ≠ b)
    (recurrence : ∀ i, i ≠ b → α * r i = r (σ.symm i) + r (σ i) - 2 * r i)
    (exists_d : ∃ d : ℕ, Clears r d) : False := by
  let d := Nat.find exists_d
  have hd : Clears r d := Nat.find_spec exists_d
  obtain ⟨dp, hz⟩ := hd
  choose z eq using hz
  have step (i : C) (hi : i ≠ b) : ∃ m : ℤ, (m : ℝ) = (α * d) * r i := by
    refine ⟨z (σ.symm i) + z (σ i) - 2 * z i, ?_⟩
    push_cast
    rw [eq, eq, eq]
    rw [mul_comm α (d : ℝ), mul_assoc, recurrence i hi]
    ring
  obtain ⟨m, hm⟩ := step _ ne
  rw [half] at hm
  have val : ((2 * m : ℤ) : ℝ) = α * d := by push_cast; linarith
  have dpos : (0 : ℝ) < d := by exact_mod_cast dp
  have mpos : (0 : ℤ) < 2 * m := Int.cast_pos.mp (val.symm ▸ mul_pos pos dpos)
  let D := (2 * m).toNat
  have cast : (D : ℝ) = α * d := by
    rw [← val, ← Int.cast_natCast, Int.toNat_of_nonneg mpos.le]
  have dlt : D < d := Nat.cast_lt.mp (cast.symm ▸ mul_lt_of_lt_one_left dpos lt)
  have clear : Clears r D := by
    refine ⟨Nat.cast_pos.mp (cast.symm ▸ mul_pos pos dpos), fun i => ?_⟩
    rw [cast]
    by_cases hi : i = b
    · exact ⟨2 * m, by rw [hi, one, mul_one, val]⟩
    exact step i hi
  exact dlt.not_ge (Nat.find_min' exists_d clear)

private theorem ratio_lt (α : ℝ) (pos : 0 < α) (next : ∀ i, σ i ≠ i)
    (second : ∀ i, σ (σ i) ≠ i) (third : ∀ i, σ (σ (σ i)) ≠ i)
    (one : r b = 1) (half : r (σ b) = 1 / 2) (other : r (σ.symm b) = 1 / 2)
    (recurrence : ∀ i, i ≠ b → α * r i = r (σ.symm i) + r (σ i) - 2 * r i) :
    α < 1 := by
  have bound : ∀ i, i ≠ b → r i ≤ 1 / 2 := by
    obtain ⟨x, mem, max⟩ := exists_max_image (univ.erase b) r
      ⟨σ b, mem_erase.mpr ⟨next b, mem_univ _⟩⟩
    have mx (i : C) (ne : i ≠ b) := max i (mem_erase.mpr ⟨ne, mem_univ _⟩)
    have upper : r x ≤ 1 / 2 := by
      by_cases a : σ x = b
      · rw [← a, σ.symm_apply_apply] at other
        exact other.le
      by_cases c : σ.symm x = b
      · rw [← c, σ.apply_symm_apply] at half
        exact half.le
      by_contra! gt
      have p := mul_pos pos (show 0 < r x by linarith)
      linarith [mx _ a, mx _ c, recurrence x (mem_erase.mp mem).1]
    exact fun i ne => (mx i ne).trans upper
  have step := recurrence (σ b) (next _)
  rw [σ.symm_apply_apply, one, half] at step
  have step' := recurrence (σ (σ b)) (second _)
  rw [σ.symm_apply_apply, half] at step'
  have gt : 0 < r (σ (σ b)) := by linarith
  linarith [mul_pos pos gt, bound _ (third b)]

theorem no_rational_ratio (α : ℚ) (pos : 0 < (α : ℝ))
    (orbit : ∀ i j : C, ∃ k : ℕ, (⇑σ)^[k] i = j)
    (next : ∀ i, σ i ≠ i) (second : ∀ i, σ (σ i) ≠ i)
    (third : ∀ i, σ (σ (σ i)) ≠ i)
    (one : r b = 1) (half : r (σ b) = 1 / 2) (other : r (σ.symm b) = 1 / 2)
    (recurrence : ∀ i, i ≠ b → (α : ℝ) * r i = r (σ.symm i) + r (σ i) - 2 * r i) :
    False := by
  have rat := rational_step σ b r α orbit one half recurrence
  have lt := ratio_lt σ b r α pos next second third one half other recurrence
  exact descent σ b r α pos lt one half (next _) recurrence (common_denominator r rat)

end Wheel

end BalancedBlocks
