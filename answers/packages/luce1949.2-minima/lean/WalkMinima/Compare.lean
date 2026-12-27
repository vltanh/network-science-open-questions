module

public import WalkMinima.Cube

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace WalkMinima

variable {V : Type} [Fintype V]

theorem avg_le {G : SimpleGraph V} {m : ℕ} (b : Budget G m)
    (fit : 2 * m ≤ Fintype.card V) : total G ≤ 2 * Fintype.card V := by
  rw [(budget_iff _ _).mp b]
  omega

theorem floor_witness (V : Type) [Fintype V] {m n : ℕ} (pos : 0 < m)
    (fit : 2 * m ≤ Fintype.card V) (odd : Odd n) :
    ∃ (G : SimpleGraph V) (i j : V), Budget G m ∧ Paired G ∧
      size G i + size G j = 4 ∧ walks G n i j = floorCount (Fintype.card V) m n := by
  obtain ⟨G, b, p⟩ := reference V fit
  have h := (count_ends p m).mp b
  obtain ⟨i, e⟩ := card_pos.mp (show 0 < #(ends G) by omega)
  have si := mem_ends.mp e
  obtain ⟨j, hj⟩ := neighbor si.ge
  obtain ⟨ne, miss⟩ := mem_erase.mp hj
  have sj := size_two ne ((mem_part G j i).mp ((part_symm G i j).mpr miss))
  have := p j
  exact ⟨G, i, j, b, p, by omega, absent b p odd ne.symm ((mem_part G i j).mp miss)⟩

/-- First-order approximation at the ends of a missing matching edge. -/
def center (N m : ℤ) (t : ℕ) : ℤ :=
  N ^ (t + 2) - (4 * N + (t + 1 : ℤ) * (N + 2 * m)) * N ^ t

theorem bracket (V : Type) [Fintype V] {m t : ℕ} (pos : 0 < m)
    (fit : 2 * m ≤ Fintype.card V) (odd : Odd (t + 3)) :
    let N : ℤ := Fintype.card V
    let f := floorCount (Fintype.card V) m (t + 3)
    center N m t ≤ f ∧ f ≤ center N m t + (t + 3 : ℤ) * (2 + t) * 2 * N ^ t := by
  obtain ⟨G, i, j, b, p, s, e⟩ := floor_witness V pos fit odd
  have h := first_order G t 2 p (avg_le b fit) i j
  rw [s, (budget_iff G m).mp b, e] at h
  exact h

theorem gap_bound (t : ℕ) (N : ℤ) (h : 2 ≤ N) :
    gap (t + 3) < 5 * N ^ t := by
  have a := pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 2) h t
  have e : 0 < (2 : ℤ) ^ t := by positivity
  rw [gap, show t + 3 - 1 = t + 2 by omega, pow_add]
  linarith only [a, e]

theorem penalty {t N D : ℤ} (p : 0 ≤ t) (lo : 3 ≤ D) (hi : D ≤ 2 * (t + 3))
    (big : 3 * (t + 3) ^ 2 + 5 ≤ N) :
    (t + 3) * (D + t) * D + 5 ≤ (D - 2) * N := by
  have a : (D + t) * D ≤ 3 * (t + 3) * (D - 2) := by
    linarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ t + 3 by omega),
    mul_le_mul_of_nonneg_left big (show 0 ≤ D - 2 by omega), lo]

theorem failed_row {G : SimpleGraph V} {m t : ℕ} (b : Budget G m)
    (fit : 2 * m ≤ Fintype.card V) (big : 3 * (t + 3) ^ 2 + 5 ≤ Fintype.card V)
    (bad : ¬ Paired G) :
    ∃ i j, i ≠ j ∧ walks G (t + 3) i j + 5 * (Fintype.card V : ℤ) ^ t ≤
      center (Fintype.card V) m t := by
  obtain ⟨i, j, ne, miss, hi, cap, _⟩ := corner bad
  have hj := size_two ne.symm (show ¬G.Adj j i from fun a => miss a.symm)
  let N : ℤ := Fintype.card V
  have bn : 3 * (t + 3 : ℤ) ^ 2 + 5 ≤ N := by unfold N; exact_mod_cast big
  have nn : 5 ≤ N := by nlinarith only [bn, sq_nonneg ((t : ℤ) + 3)]
  have w : 0 ≤ N ^ t := by unfold N; positivity
  refine ⟨i, j, ne, ?_⟩
  by_cases h : size G i ≤ 2 * ((t : ℤ) + 3)
  · have r := (first_order G t (size G i) cap (avg_le b fit) i j).2
    rw [(budget_iff G m).mp b] at r
    have small := penalty (Int.natCast_nonneg t) hi h bn
    have d := mul_le_mul_of_nonneg_right hj (show 0 ≤ N by omega)
    have z := mul_le_mul_of_nonneg_right (add_le_add small d) w
    unfold center
    unfold N at z
    linarith only [z, r]
  · have r := row_bound G (t + 1) i j
    have many : 2 * ((t : ℤ) + 3) + 1 ≤ size G i := by omega
    have a : N + 2 * (m : ℤ) ≤ 2 * N := by unfold N; omega
    have d : 4 * N + ((t : ℤ) + 1) * (N + 2 * m) + 5 ≤ size G i * N := by
      linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ (t : ℤ) + 1 by omega),
        mul_le_mul_of_nonneg_right many (show 0 ≤ N by omega), nn]
    have z := mul_le_mul_of_nonneg_right d w
    unfold center
    unfold N at z
    rw [pow_succ _ t] at r
    rw [pow_add _ t 2]
    linarith only [z, r]

theorem large_mixed (G : SimpleGraph V) {m t : ℕ} (b : Budget G m) (p : Paired G)
    (pos : 0 < m) (fit : 2 * m ≤ Fintype.card V) (odd : Odd (t + 3))
    (big : 3 * (t + 3) ^ 2 + 5 ≤ Fintype.card V) (i j : V) (s : size G i + size G j < 4) :
    floorCount (Fintype.card V) m (t + 3) + gap (t + 3) < walks G (t + 3) i j := by
  let N : ℤ := Fintype.card V
  have bn : 3 * (t + 3 : ℤ) ^ 2 + 5 ≤ N := by unfold N; exact_mod_cast big
  have nn : 5 ≤ N := by nlinarith only [bn, sq_nonneg ((t : ℤ) + 3)]
  have w : 0 ≤ N ^ t := by unfold N; positivity
  have d : size G i + size G j ≤ 3 := by omega
  have q : ((t : ℤ) + 3) * (2 + t) * 2 + 5 ≤ N := by
    nlinarith only [bn, Int.natCast_nonneg t, sq_nonneg (t : ℤ)]
  have z := mul_le_mul_of_nonneg_right
    (add_le_add q (mul_le_mul_of_nonneg_right d (show 0 ≤ N by omega))) w
  have a := (bracket V pos fit odd).2
  have c := gap_bound t N (by omega)
  have r := (first_order G t 2 p (avg_le b fit) i j).1
  rw [(budget_iff _ _).mp b] at r
  unfold center at a
  unfold N at c z
  linarith only [z, a, c, r]

end WalkMinima
