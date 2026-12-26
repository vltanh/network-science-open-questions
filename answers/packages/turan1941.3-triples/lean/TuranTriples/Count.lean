module

public import TuranTriples.Capacity

@[expose] public section

namespace TuranTriples

open Finset

variable {X : Type} [Fintype X]

def count (e : Rule X) : ℕ :=
  ∑ x, ∑ y, ∑ z, (e x y z).toNat

theorem bit_nat (b : Bool) : bit b = b.toNat := by
  cases b <;> simp [bit]

theorem density_count (e : Rule X) :
    density e = (count e : ℚ) / (Fintype.card X : ℚ)^3 := by
  simp only [density, Fintype.expect_eq_sum_div_card, count, bit_nat, Nat.cast_sum,
    div_eq_mul_inv, ← sum_mul]
  ring

abbrev Test := Bool → Bool → Bool → Bool

def ways (m : ℕ) (h : Test) : ℕ :=
  m * ((m-1) * ((m-2) * (h true true true).toNat + (h true false true).toNat +
    (h true true false).toNat) + ((m-1) * (h false true true).toNat + (h false false false).toNat))

variable {m : ℕ}

theorem ways_same (h : Test) (x : Fin m) :
    (∑ z : Fin m, (h (x != x) (x != z) (x != z)).toNat) =
    (m-1) * (h false true true).toNat + (h false false false).toNat := by
  rw [← sum_erase_add _ _ (mem_univ x)]
  refine congrArg₂ (· + ·) ?_ (by simp)
  have ht : #(univ.erase x) = m-1 := by simp
  rw [← ht, ← smul_eq_mul]
  apply sum_eq_card_nsmul
  intro z hz
  have hn := (mem_erase.mp hz).1
  simp [bne_iff_ne.mpr hn.symm]

theorem ways_diff (h : Test) {x y : Fin m} (hy : y ≠ x) :
    (∑ z : Fin m, (h (x != y) (y != z) (x != z)).toNat) =
    (m-2) * (h true true true).toNat + (h true false true).toNat + (h true true false).toNat := by
  have hxy : (x != y) = true := bne_iff_ne.mpr hy.symm
  have hyx : (y != x) = true := bne_iff_ne.mpr hy
  have hmem : y ∈ univ.erase x := mem_erase.mpr ⟨hy,mem_univ _⟩
  rw [← sum_erase_add _ _ (mem_univ x), ← sum_erase_add _ _ hmem, hxy]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (by simp)) (by simp [hyx])
  have ht : #((univ.erase x).erase y) = m-2 := by
    rw [card_erase_of_mem hmem, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  rw [← ht, ← smul_eq_mul]
  apply sum_eq_card_nsmul
  intro z hz
  obtain ⟨hzy,hz⟩ := mem_erase.mp hz
  have hzx := (mem_erase.mp hz).1
  rw [bne_iff_ne.mpr hzy.symm, bne_iff_ne.mpr hzx.symm]

theorem ways_count (h : Test) :
    (∑ x : Fin m, ∑ y : Fin m, ∑ z : Fin m, (h (x != y) (y != z) (x != z)).toNat) =
    ways m h := by
  unfold ways
  have ht : #(univ : Finset (Fin m)) = m := by simp
  conv_rhs => lhs; rw [← ht]
  rw [← smul_eq_mul]
  apply sum_eq_card_nsmul
  intro x _
  rw [← sum_erase_add _ _ (mem_univ x), ways_same]
  refine congrArg₂ (· + ·) ?_ rfl
  have hs : #(univ.erase x) = m - 1 := by simp
  conv_rhs => lhs; rw [← hs]
  rw [← smul_eq_mul]
  apply sum_eq_card_nsmul
  exact fun _ hy => ways_diff h (mem_erase.mp hy).1


variable (w : Weights) (m : ℕ)

theorem label_size :
    Fintype.card (Label w m) = (∑ i : Colour, w i) * m := by
  simp [Label, Fintype.card_sigma, Fintype.card_prod, sum_mul]

def tally (g : Pattern) : ℕ :=
  ∑ i : Colour, w i * ∑ j : Colour, w j * ∑ k : Colour, w k * ways m (g i j k)

theorem tally_count (g : Pattern) :
    count (draw (w := w) (m := m) g) = tally w m g := by
  simp only [count, draw, Fintype.sum_sigma, Fintype.sum_prod_type, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul]
  unfold tally
  refine sum_congr rfl ?_
  intro i _
  apply congrArg (w i * ·)
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro j _
  rw [← mul_sum]
  apply congrArg (w j * ·)
  simp_rw [sum_comm (s := (univ : Finset (Fin m))) (t := (univ : Finset Colour))]
  refine sum_congr rfl ?_
  intro k _
  simp_rw [← mul_sum]
  rw [ways_count]


/-- Explicit folds over natural indices for integer evaluation. -/
def subtotal (h : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => subtotal h r + h r

theorem subtotal_sum (h : ℕ → ℕ) (d : ℕ) :
    (∑ i : Fin d, h i) = subtotal h d := by
  rw [Fin.sum_univ_eq_sum_range]
  induction d with
  | zero => rfl
  | succ d ih => rw [sum_range_succ, subtotal, ih]

def fast (g : Pattern) : ℕ :=
  subtotal (fun i => w i * subtotal (fun j => w j *
    subtotal (fun k => w k * ways m (g i j k)) 14) 14) 14

theorem fast_eq (g : Pattern) : tally w m g = fast w m g := by
  unfold tally fast
  rw [← subtotal_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [← subtotal_sum]
  refine congrArg (w i * ·) (sum_congr rfl ?_)
  intro j _
  rw [← subtotal_sum]

theorem mass (g : Pattern) :
    density (draw (w := w) (m := m) g) =
      (fast w m g : ℚ) / ((subtotal w 14 * m : ℕ) : ℚ)^3 := by
  rw [density_count, tally_count, fast_eq, label_size, subtotal_sum]

end TuranTriples
