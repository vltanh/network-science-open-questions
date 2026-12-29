module

public import LastCycles.Potential

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {V : Type} [Fintype V] {n d l r t i I y : ℕ} {G J : Graph V}
  {x h : ℝ} {v w : V}
variable {T U : Stamps V y}
  {b c : Graph V → Stamps V y → ℝ}
variable {f : Layout V r l} {u : Slot r l} {a : Slot r l → Fin (y+1)}

lemma exact_payoff (mt : Marked G T x) (hl : 3 ≤ l)
    (f : Layout V r l) (a : Slot r l → Fin (y+1))
    (hJ : Valid d univ J) (he : ∀ v w, G v w → J v w) (hs : G = J ∨ y ≤ x) :
    scheduled f a J T ≤ potential d f a G T x := by
  rw [scheduled]
  split
  · rename_i hh
    have hp : Possible d f a G T := ⟨⟨J,hJ,he,hh.1⟩,fun u _ => hh.2 u⟩
    have h₁ (u : Slot r l) : ((a u).val:ℝ) ≤ x := by
      rcases hs with hs|hs
      · subst J
        rw [← hh.2]
        exact mt.past _ _ (hh.1 u)
      exact le_trans (by exact_mod_cast Nat.le_of_lt_succ (a u).isLt) hs
    have h₂ (u : Slot r l) : vertex d f a G x u = 1 := by
      have hx : (cutoffAt a u:ℝ) ≤ x := by
        rw [cutoffAt,Nat.cast_max]
        exact max_le (h₁ _) (h₁ _)
      rw [vertex,left,max_eq_right (sub_nonpos.mpr hx),poisson_one (hp.margin_pos hl _)]
    have h₃ (u : Slot r l) : edge d f a G T x u = 1 := by
      rw [edge]
      split
      · rw [ite_eq_left (hh.2 _)]
      rename_i h
      have hu := (hh.2 u).symm.trans (mt.future _ _ h)
      rw [hu,ticket,Fin.val_last,ite_eq_left rfl]
    simp [potential,reserveProduct,edges,h₂,h₃]
  exact potential_nonneg _ _ _ _ _ _

def expense (d m i : ℕ) := exp (loss d m*(1-1/(i:ℝ)))^m

lemma expense_lower (d m : ℕ) (hi : 0 < i) : 1 ≤ expense d m i := by
  have hi' : 1 ≤ (i:ℝ) := by exact_mod_cast hi
  apply one_le_pow₀
  exact Real.one_le_exp (mul_nonneg (loss_nonneg _ _)
    (sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one hi' |>.trans (by norm_num))))

lemma expense_upper (d m i : ℕ) : expense d m i ≤ exp (loss d m)^m := by
  exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr
    (mul_le_of_le_one_right (loss_nonneg _ _) (sub_le_self _ (by positivity)))) _

lemma expense_step (d m : ℕ) (hi : 0 < i) :
    expense d m i * (1+loss d m / ((i+1:ℕ):ℝ)^2)^m ≤ expense d m (i+1) := by
  unfold expense
  rw [← mul_pow]
  have hp := loss_nonneg d m
  apply pow_le_pow_left₀ (by positivity)
  refine (mul_le_mul_of_nonneg_left (b:=1+loss d m / ((i+1:ℕ):ℝ)^2)
    (show _ ≤ exp (loss d m / ((i+1:ℕ):ℝ)^2) by
      rw [add_comm]; exact Real.add_one_le_exp _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  push_cast
  field_simp
  nlinarith

lemma potential_end (s : Stage d (I+t) G) (h : y ≤ x) (mt : Marked G T x)
    (hl : 3 ≤ l) (f : Layout V r l) (a : Slot r l → Fin (y+1)) :
    traced d I (scheduled f a) t G T x ≤ potential d f a G T x := by
  rw [traced_end _ _ _ _ _ _ h]
  refine (run_upper (g:=fun _ => potential d f a G T x) s.valid
    (fun _ hj he => exact_payoff mt hl f a hj he (.inr h)) _).trans (run_const _ _ _ _).le

lemma trace_envelope (s : Stage d (I+t) G) (hI : 100*d^2 ≤ I)
    (mt : Marked G T x) (hx : 0 ≤ x) (hl : 3 ≤ l)
    (f : Layout V r l) (a : Slot r l → Fin (y+1)) :
    traced d I (scheduled f a) t G T x ≤ expense d (r*l) (I+t) * potential d f a G T x := by
  induction t generalizing G T x with
  | zero =>
    apply le_trans _ (le_mul_of_one_le_left (potential_nonneg _ _ _ _ _ _)
      (expense_lower _ _ s.pos))
    by_cases hh : y ≤ x
    · exact potential_end s hh mt hl _ _
    rw [traced,ite_eq_right hh]
    exact exact_payoff mt hl _ _ s.valid (fun _ _ => id) (.inl rfl)
  | succ t ih =>
    have hb := le_mul_of_one_le_left (potential_nonneg d f a G T x)
      (expense_lower d (r*l) s.pos)
    by_cases hh : y ≤ x
    · exact (potential_end s hh mt hl _ _).trans hb
    by_cases hp : Possible d f a G T
    · rw [traced,ite_eq_right hh]
      split
      · rename_i hfast
        have h₁ (p : V × V) (he : p ∈ options d univ G) :=
          ih (s.next (hI.trans (Nat.le_add_right _ _))
            (show (p.1,p.2) ∈ options d univ G from he))
            (mt.next hx d _ _) (add_nonneg hx (step_nonneg _ _))
        refine (div_le_div_of_nonneg_right (sum_le_sum h₁) s.card_pos.le).trans ?_
        rw [← mul_sum,mul_div_assoc]
        have hd := s.degree
        have hi : 0 < I+t := lt_of_lt_of_le (by positivity) (hI.trans (Nat.le_add_right _ _))
        refine le_trans (mul_le_mul_of_nonneg_left
          (potential_step s hfast hl hx (lt_of_not_ge hh) hp mt)
          (zero_le_one.trans (expense_lower _ _ hi))) ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (expense_step d (r*l) hi)
          (potential_nonneg _ _ _ _ _ _)
      exact (exact_payoff mt hl _ _ s.valid (fun _ _ => id) (.inl rfl)).trans hb
    exact (impossible s.valid hp _ _ _).trans ((potential_nonneg _ _ _ _ _ _).trans hb)

end LastCycles
