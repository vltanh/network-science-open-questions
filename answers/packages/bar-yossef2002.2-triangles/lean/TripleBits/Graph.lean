module

public import TripleBits.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TripleBits


open scoped BigOperators

private lemma edge_sum (a y z : Bool) :
    (∑ b : Bool, ∑ c : Bool, if b = y ∧ c = z ∧ a = (b ^^ c) then 1 else 0) = entry a y z := by
  cases a <;> cases y <;> cases z <;> decide

/-- Each selected pair contributes one match precisely when its lifted edge is present. See `lem:incidence`. -/
theorem incidence {I : Type} [Fintype I] (X : Block I) (q : Query I) :
    (∑ i, ∑ j, ∑ b : Bool, ∑ c : Bool,
      if b = q.1 i ∧ c = q.2 j ∧ X i j = (b ^^ c) then 1 else 0) = hits X q ∧
    hits X q ≤ Fintype.card I ^ 2 := by
  constructor
  · unfold hits
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => edge_sum _ _ _
  · unfold hits
    calc
      _ ≤ ∑ _i : I, ∑ _j : I, (1:ℕ) :=
        sum_le_sum fun _ _ => sum_le_sum fun _ _ => by unfold entry; split <;> omega
      _ = _ := by simp [sq]

/-- Edge and triangle counts give a bound on the induced triple ratio. See `lem:ratio`. -/
theorem ratio (t₁ t₂ t₃ n s p g w : ℕ) (hw : w ≤ p) (hg : p = g * w)
    (pad : n ≤ 16*s*p)
    (edges : t₁ + 2*t₂ + 3*t₃ ≤ n * (s^2 * (2*p^2+w^2+4*w*p)))
    (tri : s^3*p*w^2 ≤ t₃) :
    t₁ + t₂ + t₃ ≤ 112*g^2*t₃ := by
  have a : 2*p^2+w^2+4*w*p ≤ 7*p^2 := by
    nlinarith [Nat.mul_le_mul_right p hw]
  calc
    _ ≤ t₁ + 2*t₂ + 3*t₃ := by omega
    _ ≤ _ := edges
    _ ≤ 16*s*p * (s^2 * (7*p^2)) := Nat.mul_le_mul pad (Nat.mul_le_mul_left _ a)
    _ = 112*g^2 * (s^3*p*w^2) := by rw [hg]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ tri

/-- Relative triangle estimates decode the queries to the required absolute precision. See `lem:normalize`. -/
theorem normalize (w h : ℕ) (hw : 0 < w) (hh : h ≤ w^2) (a ε : ℝ)
    (small : ε ≤ 1/4 ∧ (w = 1 ∨ 128 * ε * w ≤ 1))
    (acc : |a - ((w:ℝ)^2 + h)| ≤ ε * ((w:ℝ)^2 + h)) :
    let d : ℝ := if w = 1 then (if a < 3/2 then 0 else 1) else a - (w:ℝ)^2
    |(h:ℝ) - d| ≤ w / (64:ℝ) := by
  dsimp only
  obtain ⟨bound,choice⟩ := small
  by_cases u : w = 1
  · subst w
    have b : h = 0 ∨ h = 1 := by simp at hh; omega
    rcases b with rfl | rfl <;> norm_num at acc ⊢ <;>
      rw [abs_le] at acc <;> split <;> norm_num <;> linarith
  · rw [ite_eq_right u,abs_le]
    have ww : (0:ℝ) < w := by exact_mod_cast hw
    have size : (h:ℝ) ≤ (w:ℝ)^2 := by exact_mod_cast hh
    have sm := choice.resolve_left u
    have hmul : ε * ((w:ℝ)^2 + h) ≤ w / (64:ℝ) := by
      rcases le_total ε 0 with neg | pos
      · exact (mul_nonpos_of_nonpos_of_nonneg neg (by positivity)).trans (by positivity)
      linarith [mul_le_mul_of_nonneg_right sm ww.le, mul_le_mul_of_nonneg_left size pos]
    rw [abs_le] at acc
    constructor <;> linarith

end TripleBits
