module

public import BalancedExchange.LevelSize

@[expose] public section
open Finset
namespace BalancedExchange

open Sum
variable {q m n h p t : ℕ} {hm : 0 < m} {x : Layout q m n}

noncomputable def bandLayer (q n : ℕ) (hm : 0 < m) (p t : ℕ) :=
  level q n hm p (t+1) \ level q n hm p t

theorem layer_exclusion {u : ℕ} (lt : t < u) :
    Disjoint (bandLayer q n hm p t) (bandLayer q n hm p u) := by
  refine disjoint_left.mpr fun v hv hu => (mem_sdiff.mp hu).2 ?_
  exact level_order _ _ _ _ lt (mem_sdiff.mp hv).1

def ExactLoads (x : Layout q m n) (hm : 0 < m) (p h : ℕ) :=
  ∀ t ≤ h, LevelLoad x (level q n hm p t) (t+1)

theorem row_double {i : Fin m} (cap : 2*p ≤ m) (ht : t+1 < n) (hi : i ∈ band hm p t) :
    countAt (separate q m n ∘ inl) (bandLayer q n hm p t) (inr i) = 2 := by
  have absent : i ∉ band hm p (t+1) := disjoint_left.mp (band_disjoint cap _) hi
  have dif := count_sub (separate q m n ∘ inl) (inr i)
    (level_order q n hm p (show t ≤ t+1 by omega))
  rw [countAt, countAt, separate_row, row_card ht, row_card (by omega), rowLength,
    ite_eq_right absent, rowLength, ite_eq_left hi] at dif
  unfold bandLayer
  omega

theorem row_once (loads : ExactLoads x hm p h) (ht : t < h) (l : RowLabels q m) :
    countAt (x ∘ inl) (bandLayer q n hm p t) l ≤ 1 := by
  have dif := count_sub (x ∘ inl) l (level_order q n hm p (show t ≤ t+1 by omega))
  rw [countAt, countAt, loads _ ht l, loads _ ht.le l] at dif
  unfold bandLayer
  split at dif <;> omega

/-- A deficient row contributes two vertices to the next layer
    while each final label occurs there at most once. See `lem:row-exit`. -/
theorem row_exit (loads : ExactLoads x hm p h) (height : h < n) (cap : 2*p ≤ m)
    (ht : t < h) {i : Fin m} (hi : i ∈ band hm p t) :
    ∃ v ∈ bandLayer q n hm p t,
      separate q m n (inl v) = inr i ∧ separate q m n (inl v) ≠ x (inl v) := by
  by_contra! none
  have inc : bandLayer q n hm p t ∩ block (separate q m n ∘ inl) (inr i) ⊆
      bandLayer q n hm p t ∩ block (x ∘ inl) (inr i) := by
    intro v hv
    obtain ⟨mem, label⟩ := mem_inter.mp hv
    have eq := in_block.mp label
    exact mem_inter.mpr ⟨mem, in_block.mpr ((none v mem eq).symm.trans eq)⟩
  have le := card_le_card inc
  have big := row_double (q := q) (n := n) cap (by omega) hi
  have small := row_once loads ht (inr i)
  unfold countAt at big small
  omega

end BalancedExchange
