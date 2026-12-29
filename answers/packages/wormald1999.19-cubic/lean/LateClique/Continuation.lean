module

public import LateClique.Endpoint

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

def chargeAt (d k M i : ℕ) : ℝ :=
  200 * (d:ℝ)^4 * k^2 * (1/(M:ℝ)-1/(i:ℝ))

def weighted (d M : ℕ) (E : Graph (Fin k ⊕ Fin m) → Prop) (J : Graph (Fin m))
    (x : ℝ) : ℝ := exp (k*x) * payoff d M E J

def continuation (d M : ℕ) (E : Graph (Fin k ⊕ Fin m) → Prop)
    (t : ℕ) (J : Graph (Fin m)) (x : ℝ) : ℝ :=
  exp (-(k:ℝ)*x) * track d (weighted d M E) t J x

lemma weighted_nonneg (d M : ℕ) (E : Graph (Fin k ⊕ Fin m) → Prop)
    (J : Graph (Fin m)) (x : ℝ) : 0 ≤ weighted d M E J x :=
  mul_nonneg (Real.exp_pos _).le (remaining_bounds _ _ _ _ _).1

lemma continuation_nonneg (d M : ℕ) (E : Graph (Fin k ⊕ Fin m) → Prop)
    (t : ℕ) (J : Graph (Fin m)) (x : ℝ) : 0 ≤ continuation d M E t J x :=
  mul_nonneg (Real.exp_pos _).le (track_nonneg _ _ _ _ (weighted_nonneg _ _ _))

lemma continuation_base (d M : ℕ) (E : Graph (Fin k ⊕ Fin m) → Prop)
    (J : Graph (Fin m)) (x : ℝ) :
    continuation d M E 0 J x = remaining d E (M+d*k/2) emptyGraph J := by
  rw [continuation,track,weighted,← mul_assoc,← Real.exp_add,neg_mul,neg_add_cancel,
      Real.exp_zero,one_mul]
  rfl

lemma continuation_step (s : Stage d i J) (M : ℕ) (E : Graph (Fin k ⊕ Fin m) → Prop)
    (t : ℕ) (x : ℝ) :
    continuation d M E (t+1) J x =
      exp (-(k:ℝ)*stepSize d J) *
        (∑ p ∈ options d univ J,
          continuation d M E t (link J p.1 p.2) (x-stepSize d J)) / #(options d univ J) := by
  simp only [continuation]
  rw [track,ite_eq_left s.live,← mul_sum,← mul_assoc,← Real.exp_add,
    show -(k:ℝ)*stepSize d J + -(k:ℝ)*(x-stepSize d J) = -(k:ℝ)*x by ring,mul_div_assoc]

lemma chargeAt_step (d k M : ℕ) (hi : 0 < i) :
    chargeAt d k M i + exteriorCost d k (i+1) ≤ chargeAt d k M (i+1) := by
  have h : 1/((i+1:ℕ):ℝ)^2 ≤ 1/(i:ℝ)-1/((i+1:ℕ):ℝ) := by
    push_cast
    field_simp
    linarith
  unfold chargeAt exteriorCost
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 200*(d:ℝ)^4*k^2 by positivity)
  simp only [div_eq_mul_inv] at hh ⊢
  linarith

lemma continuation_lower (he : onSides E) (s : Stage d (M+t) J)
    (hM : 100*d^2 ≤ M) (x : ℝ) :
    exp (-chargeAt d k M (M+t)) * continuation d M E t J x ≤
      remaining d E (M+t+d*k/2) emptyGraph J := by
  induction t generalizing J x with
  | zero =>
    rw [continuation_base]
    simp [chargeAt]
  | succ t ih =>
    let i := M+t
    let G := (emptyGraph : Graph (Fin k))
    have hi := hM.trans (Nat.le_add_right M t)
    have hi' : 0 < M+t := lt_of_lt_of_le (by have := s.degree; positivity) hi
    rw [show M+(t+1)+d*k/2=M+t+d*k/2+1 by omega,split_rec he s]
    refine le_trans ?_ (le_add_of_nonneg_left
      (div_nonneg (sum_nonneg fun _ _ => (remaining_bounds _ _ _ _ _).1) (split_pos s G).le))
    apply le_trans _ (div_le_div_of_nonneg_right
      (sum_le_sum fun p hp => ih (s.next hi hp) (x-stepSize d J)) (split_pos s G).le)
    rw [continuation_step s,← mul_sum]
    let W := ∑ p ∈ options d univ J, continuation d M E t (link J p.1 p.2) (x-stepSize d J)
    have hw : 0 ≤ W := sum_nonneg fun _ _ => continuation_nonneg _ _ _ _ _ _
    have hl : exp (-chargeAt d k M (M+(t+1))) * exp (-(k:ℝ)*stepSize d J) ≤
        exp (-chargeAt d k M i) * ((#(options d univ J):ℝ)/splitCount d G J) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (exterior_min_price s G) (Real.exp_pos _).le)
      rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      unfold i
      rw [← Nat.add_assoc M t 1]
      linarith [chargeAt_step d k M hi']
    refine le_trans (le_of_eq (by rw [← mul_div_assoc,← mul_assoc, mul_div_assoc]))
      (le_trans (mul_le_mul_of_nonneg_right hl (div_nonneg hw s.card_pos.le)) ?_)
    have hp := s.card_pos
    exact le_of_eq (by unfold W i G; field_simp)

end LateClique
