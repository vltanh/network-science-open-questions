module

public import LateClique.Interleave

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

def envelope (d I i : ℕ) (G : Graph (Fin k)) (J : Graph (Fin m)) (z : ℝ) : ℝ :=
  exp (overhead d k I i + quota d G * (delay d k I i J z - z))

lemma envelope_pos (d I i : ℕ) (G : Graph (Fin k)) (J : Graph (Fin m)) (z : ℝ) :
    0 < envelope d I i G J z := Real.exp_pos _

lemma envelope_start (w : Wide d k I) (G : Graph (Fin k)) (J : Graph (Fin m)) (z : ℝ) :
    1 ≤ envelope d I I G J z := by
  have hh := delay_left k w.size (le_refl I) d J z
  have hI := w.pos
  rw [drift,div_self (by positivity : (I:ℝ) ≠ 0),Real.log_one,mul_zero] at hh
  rw [envelope,overhead,decay_zero I hI,sub_self,mul_zero,zero_add,Real.one_le_exp_iff]
  exact mul_nonneg (quota_bounds w.one G).1 (by linarith)

lemma envelope_drop (w : Wide d k I) (hi : I ≤ i)
    (hg : Valid d univ G) (hp : (x,y) ∈ options d univ G) (J : Graph (Fin m)) (z : ℝ) :
    envelope d I i (link G x y) J z ≤
      exp (5/6*log ((i:ℝ)/I)) * envelope d I i G J z := by
  rw [envelope,envelope,← Real.exp_add,Real.exp_le_exp,quota_link hg hp]
  linarith [drift_compare w hi (delay_left k w.size hi d J z)]

lemma envelope_internal (w : Wide d k I) (hi : I ≤ i) (s : Stage d i J)
    (hg : Valid d univ G) (z : ℝ) :
    (∑ p ∈ options d univ G, envelope d I i (link G p.1 p.2) J z) /
      splitCount d G J ≤ toll d k I i * envelope d I i G J z := by
  have h := sum_le_sum (s := options d univ G)
    fun p hp => envelope_drop w hi hg (show (p.1,p.2) ∈ options d univ G from hp) J z
  rw [sum_const,nsmul_eq_mul] at h
  apply le_trans (div_le_div_of_nonneg_right h (split_pos s G).le)
  rw [← div_mul_eq_mul_div,toll,mul_assoc]
  exact mul_le_mul_of_nonneg_right (inner_price s G)
    (mul_nonneg (Real.exp_pos _).le (envelope_pos _ _ _ _ _ _).le)

lemma envelope_exterior (w : Wide d k I) (hi : I ≤ i) (s : Stage d (i+1) J)
    (G : Graph (Fin k)) (z : ℝ) :
    (∑ p ∈ options d univ J,
      envelope d I i G (link J p.1 p.2) (z-stepSize d J)) / splitCount d G J ≤
      (1-toll d k I (i+1)) * envelope d I (i+1) G J z := by
  let A := overhead d k I i - quota d G * (z-stepSize d J)
  have hsplit (F : Graph (Fin m)) :
      envelope d I i G F (z-stepSize d J) =
        exp A * exp (quota d G * delay d k I i F (z-stepSize d J)) := by
    rw [envelope,← Real.exp_add]
    unfold A
    congr 1
    ring
  obtain ⟨ha,hb,hc⟩ := quota_bounds w.one G
  have hh := delay_step s hi w.size z ha (hb.trans hc)
  simp_rw [hsplit]
  rw [← mul_sum]
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le) (split_pos s G).le) ?_
  rw [mul_left_comm,← div_mul_eq_mul_div,← Real.exp_add]
  refine le_trans (mul_le_mul_of_nonneg_right (exterior_price s G w.size)
    (Real.exp_pos _).le) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (toll_spend w hi) (envelope_pos _ _ _ _ _ _).le)
  rw [← Real.exp_add,envelope,← Real.exp_add]
  exact le_of_eq (by unfold A; congr 1; ring)

lemma envelope_bound (w : Wide d k I) (he : onSides E) (hg : Valid d univ G)
    (s : Stage d i J) (hi : I ≤ i) (ht : i + deficit d univ G / 2 ≤ t + I) (z : ℝ) :
    remaining d E t G J ≤ envelope d I i G J z := by
  induction t generalizing G J i z with
  | zero =>
    have hh : i = I := by omega
    subst i
    exact (remaining_bounds _ _ _ _ _).2.trans (envelope_start w G J z)
  | succ t ih =>
    rcases hi.eq_or_lt with h|h
    · subst i
      exact (remaining_bounds _ _ _ _ _).2.trans (envelope_start w G J z)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hi' : I ≤ i := by omega
    rw [split_rec he s]
    refine le_trans (add_le_add
      (le_trans (div_le_div_of_nonneg_right (sum_le_sum ?_) (split_pos s G).le)
        (envelope_internal w hi s hg z))
      (le_trans (div_le_div_of_nonneg_right (sum_le_sum ?_) (split_pos s G).le)
        (envelope_exterior w hi' s G z))) (le_of_eq (by ring))
    · rintro ⟨x,y⟩ hp
      exact ih (hg.link hp) s hi (by have := deficit_link hg.simple hp; omega) z
    rintro ⟨v,v'⟩ hp
    exact ih hg (s.next (w.high.trans hi') hp) hi' (by omega) _

end LateClique
