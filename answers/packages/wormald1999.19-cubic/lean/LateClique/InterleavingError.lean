module

public import LateClique.Continuation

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

lemma early_drop (w : Wide d k I) (hi : I ≤ i) (he : onSides E)
    (s : Stage d (i+1) J) (G : Graph (Fin k)) (hg : Valid d univ G) (z : ℝ) :
    (∑ p ∈ options d univ G, remaining d E (i+d*k/2) (link G p.1 p.2) J) /
      splitCount d G J ≤ toll d k I (i+1) * envelope d I (i+1) G J z := by
  apply le_trans _ (envelope_internal w (hi.trans (Nat.le_succ i)) s hg z)
  apply div_le_div_of_nonneg_right _ (split_pos s G).le
  apply sum_le_sum
  rintro ⟨x,y⟩ hp
  have hd : deficit d univ G ≤ d*k := by
    have h := (active_bounds d univ G).2
    exact h.trans (Nat.mul_le_mul_left _ ((card_le_univ _).trans (by simp)))
  have h := deficit_link hg.simple hp
  exact envelope_bound w he (hg.link hp) s (hi.trans (Nat.le_succ i)) (by omega) z

lemma early_exterior (w : Wide d k I) (hM : I ≤ M)
    (s : Stage d (M+t+1) J) (E : Graph (Fin k ⊕ Fin m) → Prop) (x : ℝ) :
    (∑ p ∈ options d univ J, exp (chargeAt d k M (M+t)) *
      continuation d M E t (link J p.1 p.2) (x-stepSize d J)) /
      splitCount d (emptyGraph : Graph (Fin k)) J ≤
      exp (chargeAt d k M (M+t+1)) * continuation d M E (t+1) J x := by
  let G := (emptyGraph : Graph (Fin k))
  have hi : 0 < M+t := lt_of_lt_of_le w.pos (hM.trans (Nat.le_add_right _ _))
  rw [continuation_step s,← mul_sum]
  let W := ∑ p ∈ options d univ J, continuation d M E t (link J p.1 p.2) (x-stepSize d J)
  have hw : 0 ≤ W := sum_nonneg fun _ _ => continuation_nonneg _ _ _ _ _ _
  have hl : exp (chargeAt d k M (M+t)) * ((#(options d univ J):ℝ)/splitCount d G J) ≤
      exp (chargeAt d k M (M+t+1)) * exp (-(k:ℝ)*stepSize d J) := by
    refine le_trans (mul_le_mul_of_nonneg_left (exterior_price s G w.size)
      (Real.exp_pos _).le) ?_
    unfold G
    rw [quota_empty _ _ w.one,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith [chargeAt_step d k M hi]
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_right hl (div_nonneg hw s.card_pos.le)) ?_)
  · have hp := s.card_pos
    exact le_of_eq (by unfold W G; field_simp)
  exact le_of_eq (by unfold W; ring)

lemma continuation_upper (w : Wide d k I) (hM : I ≤ M) (he : onSides E)
    (s : Stage d (M+t) J) (x z : ℝ) :
    remaining d E (M+t+d*k/2) emptyGraph J ≤
      exp (chargeAt d k M (M+t)) * continuation d M E t J x +
      (overhead d k I (M+t) - overhead d k I M) *
        envelope d I (M+t) (emptyGraph : Graph (Fin k)) J z := by
  induction t generalizing J x z with
  | zero =>
    rw [continuation_base]
    simp [chargeAt]
  | succ t ih =>
    let G := (emptyGraph : Graph (Fin k))
    have hi := hM.trans (Nat.le_add_right M t)
    have hstage := w.high.trans hi
    have hcharge := overhead_gap w hM (Nat.le_add_right M t)
    rw [← Nat.add_assoc M t 1,show M+t+1+d*k/2=M+t+d*k/2+1 by omega,split_rec he s]
    have hleft := early_drop w hi he s G (empty_valid _ _) z
    have hright := div_le_div_of_nonneg_right
      (sum_le_sum (s := options d univ J) fun p hp =>
        ih (s.next hstage hp) (x-stepSize d J) (z-stepSize d J))
      (split_pos s G).le
    rw [sum_add_distrib,add_div] at hright
    refine le_trans (add_le_add hleft hright) ?_
    rw [← mul_sum _ _ (overhead d k I (M+t)-overhead d k I M),
      mul_div_assoc (overhead d k I (M+t)-overhead d k I M)]
    have hpaid := mul_le_mul_of_nonneg_left (envelope_exterior w hi s G z) hcharge
    refine le_trans (add_le_add le_rfl (add_le_add (early_exterior w hM s E x) hpaid)) ?_
    have hh := overhead_step w hi
    have hc : 0 ≤ exteriorCost d k (M+t+1) := by unfold exteriorCost; positivity
    have hr : toll d k I (M+t+1) + (overhead d k I (M+t)-overhead d k I M) *
        (1-toll d k I (M+t+1)) ≤ overhead d k I (M+t+1) - overhead d k I M := by
      nlinarith [toll_nonneg d k I (M+t+1)]
    have hb := mul_le_mul_of_nonneg_right hr (envelope_pos d I (M+t+1) G J z).le
    unfold G at *
    linarith

end LateClique
