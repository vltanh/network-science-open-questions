module

public import LateClique.InterleavingError

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Sum

variable {k m d i I j t : ℕ} {G : Graph (Fin k)} {J : Graph (Fin m)}
  {x y : Fin k} {v w : Fin m}

variable {z : ℝ} {E : Graph (Fin k ⊕ Fin m) → Prop}

variable {M : ℕ}

variable {a ε η u y' : ℝ}

def good (d : ℕ) (ε : ℝ) (J : Graph (Fin m)) (x : ℝ) : ℝ :=
  if ready d J ∧ |x| ≤ ε then 1 else 0

lemma good_le (d : ℕ) (ε : ℝ) (J : Graph (Fin m)) (x : ℝ) : good d ε J x ≤ 1 := by
  unfold good
  split <;> simp

lemma good_nonneg (d : ℕ) (ε : ℝ) (J : Graph (Fin m)) (x : ℝ) : 0 ≤ good d ε J x := by
  unfold good
  split <;> simp

lemma delay_square (hk : 1 ≤ k) (d I M : ℕ) (J : Graph (Fin m)) (z : ℝ) :
    exp (k * delay d k I M J z)^2 = loss d k I M J z := by
  have hp : 0 < (k:ℝ) := by positivity
  rw [sq,← Real.exp_add,← two_mul,delay,show
    2*((k:ℝ) * (log (loss d k I M J z) / (2*k))) = log (loss d k I M J z) by field_simp,
    Real.exp_log (loss_pos _ _ _ _ _ _)]

lemma delay_upper (hk : 1 ≤ k) (d I M : ℕ) (J : Graph (Fin m)) (z : ℝ)
    (hη : 0 < η) :
    exp (k * delay d k I M J z) ≤ η * loss d k I M J z + η⁻¹ := by
  rw [← delay_square hk]
  let b := exp (k * delay d k I M J z)
  change b ≤ η * b^2 + η⁻¹
  apply (mul_le_mul_iff_right₀ hη).mp
  rw [mul_add,mul_inv_cancel₀ hη.ne']
  nlinarith [sq_nonneg (η*b-1),sq_nonneg (η*b)]

lemma payoff_lower (ha : endCost d M E a) (s : ExactStage d M J) (ε u : ℝ) :
    (exp (-(k:ℝ)*ε) * a) * good d ε J u ≤ weighted d M E J u := by
  unfold good
  split
  · rename_i hg
    rw [weighted,mul_one,← ha J s hg.1]
    apply mul_le_mul_of_nonneg_right _ (remaining_bounds _ _ _ _ _).1
    rw [Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp hg.2).1 (Nat.cast_nonneg k)]
  rw [mul_zero]
  exact weighted_nonneg _ _ _ _ _

def inflation (d k I : ℕ) (x z : ℝ) : ℝ := exp (ceilingCost d k I + k*(x-z))

lemma payoff_cap (w : Wide d k I) (hM : I ≤ M) (he : onSides E)
    (s : ExactStage d M J) (x z u : ℝ) :
    weighted d M E J u ≤ inflation d k I x z * exp (k * delay d k I M J (u+(z-x))) := by
  let G := (emptyGraph : Graph (Fin k))
  have ht : M + deficit d univ G / 2 ≤ M+d*k/2 + I := by
    simp [G,deficit_empty]
  have h := envelope_bound w he (empty_valid _ _) (s.stage w.one (w.high.trans hM))
    hM ht (u+(z-x))
  unfold weighted payoff
  apply le_trans (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
  rw [envelope,quota_empty _ _ w.one,inflation,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith [overhead_le d k I M]

lemma payoff_upper (w : Wide d k I) (hM : I ≤ M) (he : onSides E)
    (ha : endCost d M E a) (ha' : 0 ≤ a) (s : ExactStage d M J)
    (x z u ε : ℝ) (hη : 0 < η) :
    weighted d M E J u ≤ exp (k*ε) * a + inflation d k I x z *
      (η * loss d k I M J (u+(z-x)) + η⁻¹ * (1-good d ε J u)) := by
  have hp : 0 < inflation d k I x z := Real.exp_pos _
  by_cases hg : ready d J ∧ |u| ≤ ε
  · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hp.le
      (add_nonneg (mul_nonneg hη.le (loss_pos _ _ _ _ _ _).le)
        (mul_nonneg (by positivity) (sub_nonneg.mpr (good_le _ _ _ _))))))
    rw [weighted,ha J s hg.1]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (abs_le.mp hg.2).2 (Nat.cast_nonneg k))) ha'
  rw [good,ite_eq_right hg,sub_zero,mul_one]
  refine le_trans (payoff_cap w hM he s x z u) ?_
  exact le_trans (mul_le_mul_of_nonneg_left (delay_upper w.size _ _ _ _ _ hη) hp.le)
    (le_add_of_nonneg_left (by positivity))

lemma track_one_sub (d t : ℕ) (f : Graph (Fin m) → ℝ → ℝ) (J : Graph (Fin m)) (x : ℝ) :
    track d (fun G u => 1-f G u) t J x = 1 - track d f t J x := by
  rw [show (fun G u => 1-f G u) = fun G u => 1 + (-1)*f G u by ext; ring,
    track_plus,track_const,track_scale]
  ring

lemma average_weight (w : Wide d k I) (hM : I ≤ M) (he : onSides E)
    (ha : endCost d M E a) (ha' : 0 ≤ a) (s : ExactStage d (M+t) J)
    (x z ε : ℝ) (hη : 0 < η) :
    track d (weighted d M E) t J x ≤ exp (k*ε)*a + inflation d k I x z *
      (η * loss d k I (M+t) J z + η⁻¹ * (1-track d (good d ε) t J x)) := by
  have h := track_exact_compare s w.one (w.high.trans hM) x
    (fun F hF u => payoff_upper w hM he ha ha' hF x z u ε hη)
  rw [track_plus,track_const,track_scale,track_plus,track_scale,track_shift,add_sub_cancel,
      track_scale,track_one_sub] at h
  refine le_trans h (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left ?_ hη.le) le_rfl) (Real.exp_pos _).le))
  exact loss_track (s.stage w.one (w.high.trans (hM.trans (Nat.le_add_right _ _))))
    (w.high.trans hM) hM _ _

end LateClique
