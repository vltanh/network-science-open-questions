module

public import Pendant.Cut

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant

private lemma lower_square (m k s d C Q A B c : ℝ) (hm : 0 < m) (hb : 0 ≤ m-1)
    (hs : s ≤ m) (hd : d = s + k*(m-1)) (hd' : 0 ≤ d) (hC : 0 ≤ C) (hQ : 0 < Q)
    (he : Q*(m-k) = m*C) (hA : A = m*C*(m-1)) (hB : B = Q*d) :
    d*(m-1)*C ≤ m * (A*(0-c)^2+B*(1-c)^2) := by
  have h₀ : 0 ≤ A := by rw [hA]; exact mul_nonneg (mul_nonneg hm.le hC) hb
  have h₁ : 0 ≤ B := by rw [hB]; exact mul_nonneg hQ.le hd'
  have h₂ : A+B ≤ Q*m^2 := by
    rw [hA,hB,← he,hd]
    linarith only [mul_le_mul_of_nonneg_left hs hQ.le]
  have h₃ : 0 ≤ A*(0-c)^2+B*(1-c)^2 := by positivity
  apply le_of_mul_le_mul_left _ (mul_pos hQ hm)
  calc
    _ = A*B := by rw [hA,hB]; ring
    _ ≤ (A+B)*(A*(0-c)^2+B*(1-c)^2) := by
      linarith only [sq_nonneg ((A+B)*c-B)]
    _ ≤ Q*m^2*(A*(0-c)^2+B*(1-c)^2) := mul_le_mul_of_nonneg_right h₂ h₃
    _ = _ := by ring

private lemma cut_cost {V : Type} [Fintype V] [DecidableEq V] (H : Finset V) (k : ℕ)
    (hk : k < Fintype.card V) (c : ℝ) :
    let m := (Fintype.card V:ℝ)
    (H.card + k*(m-1)) * (m-1) * ((Fintype.card V-1).choose k:ℝ) ≤
      m * sliceMass H k (indicator V) c := by
  let m := (Fintype.card V:ℝ)
  obtain ⟨ha,he⟩ := layers _ _ hk
  have hm : 0 < m := by unfold m; exact_mod_cast Nat.zero_lt_of_lt hk
  have hb : 0 ≤ m-1 := sub_nonneg.mpr (by unfold m; exact_mod_cast show 1 ≤ Fintype.card V by omega)
  have hs : (H.card:ℝ) ≤ m := by unfold m; exact_mod_cast card_le_univ H
  have hQ : (0:ℝ) < (Fintype.card V).choose k := by exact_mod_cast Nat.choose_pos hk.le
  have h := lower_square m k H.card (H.card + k*(m-1)) _
    _ (((Fintype.card V).choose (k+1):ℝ)*((k+1)*(m-1))) _ c
    hm hb hs rfl (by positivity) (by positivity) hQ he
    (by rw [← mul_assoc,ha]) rfl
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hm.le
  rw [mul_assoc (((Fintype.card V).choose (k+1)):ℝ), mul_assoc ((Fintype.card V).choose k:ℝ)]
  exact add_le_add (constLayer H (k+1) _ _ 0 c le_rfl)
    (constLayer H k _ _ 1 c le_rfl)

/-- The occupation cost includes the degree of the extra site on the upper layer.
See `lem:weighted-cut`. -/
theorem weightedCut {V : Type} [Fintype V] [DecidableEq V] (H : Finset V) (k : ℕ)
    (hk : k < Fintype.card V) (b : ℝ) (hb : 0 ≤ b)
    (hg : Controls (sliceMass H k) (sliceEnergy H k) b) :
    let m := (Fintype.card V:ℝ)
    b * (H.card + k*(m-1)) * (m-1) ≤ H.card * m := by
  obtain ⟨c,hc⟩ := hg (indicator V)
  rw [cutValue] at hc
  have hp : (0:ℝ) < (Fintype.card V - 1).choose k :=
    by exact_mod_cast Nat.choose_pos (show k ≤ Fintype.card V - 1 by omega)
  have hd := mul_le_mul_of_nonneg_left (cut_cost H k hk c) hb
  apply le_of_mul_le_mul_right _ hp
  linarith only [hd,mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]

end Pendant
