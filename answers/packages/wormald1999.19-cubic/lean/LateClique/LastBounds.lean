module

public import LateClique.LastMass

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {V : Type} [Fintype V] {d b i M t : ℕ} {G : Graph V} {x y : ℝ}

def missOne (d i m : ℕ) (x : ℝ) : ℝ :=
  exp (600*(d:ℝ)^4/i) * (m * poisson (d-1) x)

def shortfall (d m : ℕ) (x z c : ℝ) : ℝ :=
  exp (c*z/(2*(1-c)) - c*(m * poisson d x)/2)

lemma singles_bound (V : Type) [Fintype V] (hd : 1 ≤ d) (hm : 100*d^2 ≤ M)
    (ht : t+M = d * Fintype.card V / 2) (hx : 0 ≤ x) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1/2) :
    run d (indicator (fun G => ¬ singles d G)) t (emptyGraph : Graph V) ≤
      shortfall d (Fintype.card V) x (2*M+1) c +
        exp (width d M) * missOne d M (Fintype.card V) x := by
  have htail := exposureTail (V := V) d M t hd hm ht x (2*M+1) c hx hc hc'
  have hmean := exposureMean (V := V) d 1 M t hd hm ht x hx
  have h := add_le_add htail (mul_le_mul_of_nonneg_left hmean (Real.exp_pos (width d M)).le)
  rw [← observe_scale,← observe_plus] at h
  apply le_trans _ h
  rw [← track_run _ _ _ _ x]
  apply track_observe (starting_stage V hd hm ht) hm hx
  · intro G s y hy
    rw [ite_eq_left (last_mass s hy)]
    exact le_trans (by unfold indicator; split <;> simp)
      (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (mass_nonneg _ _ _ hy)))
  intro i G s y hy h
  rw [track_run]
  exact le_trans (overshoot_singles s hm hy h)
    (le_add_of_nonneg_left (by split <;> simp))

def overdue {V : Type} (_ : Graph V) (x : ℝ) : ℝ := if x < 0 then 1 else 0

lemma overdue_le (d t : ℕ) (G : Graph V) (x : ℝ) :
    track d overdue t G x ≤ 1 := by
  simpa only [track_const] using track_mono d t G x
    (show ∀ G x, overdue G x ≤ 1 by intro G x; unfold overdue; split <;> simp)

lemma overdue_bound (V : Type) [Fintype V] (hd : 1 ≤ d) (hm : 100*d^2 ≤ M)
    (ht : t+M = d * Fintype.card V / 2) (hx : 0 ≤ x) {z c : ℝ}
    (hz : 0 ≤ z) (hz' : z ≤ 2*(M:ℝ) * exp (-width d M)) (hc : 0 < c) (hc' : c ≤ 1/2) :
    (2*(M:ℝ) * exp (-width d M) - z) *
        track d overdue t (emptyGraph : Graph V) x + z ≤
      exp (600*(d:ℝ)^4/M) * (Fintype.card V * poisson d x) +
        d * missOne d M (Fintype.card V) x + z * shortfall d (Fintype.card V) x z c := by
  have htail := exposureTail (V := V) d M t hd hm ht x z c hx hc hc'
  have h1 := exposureMean (V := V) d 1 M t hd hm ht x hx
  have h0 := exposureMean (V := V) d 0 M t hd hm ht x hx
  have h := add_le_add (add_le_add h0 (mul_le_mul_of_nonneg_left h1
    (Nat.cast_nonneg d (α := ℝ)))) (mul_le_mul_of_nonneg_left htail hz)
  rw [← observe_scale,← observe_plus,← observe_scale,← observe_plus] at h
  apply le_trans _ h
  rw [← track_scale]
  conv_lhs => rhs; rw [← track_const d t z (emptyGraph : Graph V) x]
  rw [← track_plus]
  apply track_observe (starting_stage V hd hm ht) hm hx
  · intro G s y hy
    rw [show overdue G y = 0 by simp [overdue,not_lt.mpr hy],mul_zero,zero_add]
    have h := mass_nonneg d 0 G hy
    have h' := mul_nonneg (Nat.cast_nonneg d (α := ℝ)) (mass_nonneg d 1 G hy)
    split
    · linarith
    linarith
  intro i G s y hy h
  rw [track_plus,track_scale,track_const]
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hz (by split <;> simp)))
  refine le_trans ?_ (short_mass s hy (h.le.trans (s.width_le hm)))
  linarith [mul_le_mul_of_nonneg_left (overdue_le d (i+1) G y) (sub_nonneg.mpr hz')]

end LateClique
