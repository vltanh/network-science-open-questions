module

public import SparseColours.IntervalRisk

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {n R Γ q r m : ℕ} [NeZero q] {C μ c δ u : ℝ}
open Real (sqrt exp)
variable {P : ℕ → ℝ}

open Filter Topology

lemma upper_flux (hq : 3 ≤ q) (R : ℕ) :
    ∃ D d : ℝ, 0 < D ∧ 0 < d ∧ ∀ n : ℕ, 2 ≤ n → ∀ r : ℕ, r ≤ R*n →
      ∀ m : ℕ, meanAt q n r ≤ m → (m:ℝ)-meanAt q n r ≤ n →
        1 - failureProb (Fin n) q r m ≤ D*exp (-d*(((m:ℝ)-meanAt q n r)^2/n)) := by
  obtain ⟨D,d,hD,hd,h⟩ := late_simple q hq R 1
  refine ⟨D,d,hD,hd,?_⟩
  have hg {V : Type} [Fintype V] {r : ℕ} (hn : 2 ≤ Fintype.card V)
      (hr : r ≤ R * Fintype.card V) (m : ℕ) {z : ℝ} (hz : 0 ≤ z)
      (hz' : z ≤ Fintype.card V) (hm : simpleMean V q r (lengthAll V) + z ≤ m) :
      1 - failureProb V q r m ≤ D * exp (-d * z^2 / Fintype.card V) := by
    have := Fintype.card_pos_iff.mp (fresh_pos (V:=V) le_rfl)
    refine le_trans ?_ (h hn r hr z hz (by simpa))
    unfold failureProb
    rw [← avg_const (A:=Fresh V (lengthAll V)) 1,← avg_sub]
    unfold simpleMean at hm
    apply avg_le
    intro ω
    simp only [avg_const]
    split_ifs <;> linarith
  intro n hn r hr m hm hh
  have ha : simpleMean (Fin n) q r (lengthAll (Fin n)) + ((m:ℝ)-meanAt q n r) ≤ m := by
    rw [← mean_full]; linarith only
  have hb := hg (by simpa) (by simpa) m (sub_nonneg.mpr hm) (by rwa [Fintype.card_fin]) ha
  rwa [Fintype.card_fin,mul_div_assoc] at hb

lemma exp_coeff {a b x y z : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hyx : y ≤ x) (hz : 0 ≤ z) :
    a * exp (-x*z) ≤ b * exp (-y*z) :=
  mul_le_mul hab (Real.exp_monotone (mul_le_mul_of_nonneg_right (neg_le_neg hyx) hz))
    (Real.exp_pos _).le (ha.trans hab)

theorem two_tails (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ R*n →
      ∀ m : ℕ, |(m:ℝ) - meanAt q n r| ≤ δ*n →
      let p := failureProb (Fin n) q r m
      let u := ((m:ℝ) - meanAt q n r)^2 / n
      c * Real.exp (-C * u) ≤ min p (1-p) ∧
        (meanAt q n r ≤ m → 1-p ≤ C * Real.exp (-c * u)) := by
  obtain ⟨Γ,B,_,hv⟩ := enclosures hq R
  obtain ⟨c,C,δ,hc,hC,hδ,h⟩ := local_controls hq R
  obtain ⟨D,d,hD,hd,hg⟩ := upper_flux hq R
  let a := c * exp (-8*C)
  refine ⟨min a d,max (2*C) D,min (1/8) (δ/2),by unfold a; positivity,by positivity,by positivity,?_⟩
  filter_upwards [hv,h,eventually_ge_atTop 2,root_scale 2 (show (0:ℝ) < 1/8 by norm_num),
    root_scale 2 (half_pos hδ)] with n he hh hn hs hs'
  intro r hr m hm p u
  have hl := (he r hr).lower
  rw [Fintype.card_fin] at hl
  have hu : 0 ≤ u := by unfold u; positivity
  constructor
  · refine (exp_coeff (x:=max (2*C) D) (by unfold a; positivity) (min_le_left a d)
      (le_max_left _ _) hu).trans ?_
    exact (hh r hr).lower (by omega) (by linarith only [hs]) hs' hl
      (failure_bounds (Fin n) q r) hm
  · intro hm'
    have ht : (m:ℝ)-meanAt q n r ≤ n := by
      have hw := hm.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n))
      linarith only [(abs_le.mp hw).2,Nat.cast_nonneg (α:=ℝ) n]
    exact (hg n hn r hr m hm' ht).trans (exp_coeff hD.le (le_max_right _ _) (min_le_right _ _) hu)

end SparseColours.Occ
