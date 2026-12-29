module

public import SparseColours.LateSimple
public import SparseColours.CriticalDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V]

variable (q : ℕ) [NeZero q] (j : ℕ)

def atStage (x : Graph V) := if opt q x = j+1 then (1:ℝ) else 0

lemma atStage_eq (x : Graph V) :
    atStage q j x = feasible q (j+1) x - feasible q j x := by
  unfold atStage feasible
  split_ifs <;> first | omega | norm_num

lemma atStage_zero : atStage q j (0 : Graph V) = 0 := by
  have h := opt_le q (0 : Graph V) (fun _ => 0)
  simp [cost] at h
  simp [atStage,h]

omit [NeZero q] in
lemma cost_plus (x z : Graph V) (c : V → Fin q) :
    cost q (x+z) c = cost q x c + cost q z c := by simp [cost]

omit [NeZero q] in
lemma cost_mark (x : Graph V) (c : V → Fin q) :
    mark (fun _ e => if c e.val.1 = c e.val.2 then 1 else 0) x = (cost q x c : ℝ) := by
  induction x using Multiset.induction_on with
  | empty => simp [cost]
  | cons e x ih =>
    rw [cost_cons,mark_cons,ih,Nat.cast_add]
    split <;> simp

lemma deletion_charged {x : Graph V} (e : Pair V) (c : V → Fin q)
    (hc : c e.val.1 = c e.val.2)
    (h : opt q (e ::ₘ x) = j+1) (hb : cost q (e ::ₘ x) c = j+1) :
    charged q j x e = 1 := by
  have hh := opt_succ q x e
  have hu := opt_le q x c
  rw [cost_cons,ite_eq_left hc] at hb
  simp only [charged,fatal]
  exact ite_eq_left (by omega)

/-- Every error of a later optimum occurs in the earlier graph if the
minimum cost has remained unchanged. Erasing it makes it fatal at both times. -/
lemma common_errors (x z : Graph V) :
    (j+1:ℝ) * (atStage q j x * atStage q j (x+z)) ≤
      mark (fun y e => charged q j y e * charged q j (y+z) e) x := by
  have hp (y : Graph V) (e : Pair V) :
      0 ≤ charged q j y e * charged q j (y+z) e :=
    mul_nonneg (charged_nonneg _ _ _ _) (charged_nonneg _ _ _ _)
  by_cases hx : opt q x = j+1
  case neg => simpa [atStage,hx] using mark_nonneg hp x
  by_cases hz : opt q (x+z) = j+1
  case neg => simpa [atStage,hz] using mark_nonneg hp x
  obtain ⟨c,hc⟩ := exists_opt q (x+z)
  have h₁ : cost q x c = j+1 := by
    have hh := opt_le q x c
    rw [cost_plus] at hc
    omega
  rw [atStage,atStage,ite_eq_left hx,ite_eq_left hz,mul_one,mul_one,
    ← Nat.cast_succ,Nat.succ_eq_add_one,← h₁,← cost_mark]
  refine mark_le _ ?_
  rintro y e rfl
  split
  · rename_i ht
    rw [Multiset.cons_add] at hc hz
    rw [deletion_charged q j e c ht hx h₁,deletion_charged q j e c ht hz (hc.trans hz),mul_one]
  · exact hp y e



lemma suffix_errors (x z : Graph V) (k : ℕ) :
    (j+1:ℝ) * (atStage q j x * draws (atStage q j) k (x+z)) ≤
      mark (fun y e => charged q j y e *
        draws (fun v => charged q j v e) k (y+z)) x := by
  induction k generalizing z with
  | zero => exact common_errors q j x z
  | succ k ih =>
    have h := avg_le (fun a => ih (a ::ₘ z))
    rw [mul_avg,mul_avg,mark_avg (fun a y e => charged q j y e *
      draws (fun v => charged q j v e) k (y + (a ::ₘ z)))] at h
    simpa only [Multiset.add_cons,mul_avg,draws] using h

lemma stage_lag (hn : 2 ≤ Fintype.card V) (i k : ℕ) :
    (j+1:ℝ) * draws (fun x : Graph V => atStage q j x * draws (atStage q j) k x)
        (i+1) 0 ≤
      (i+1:ℝ) * draws (fun x : Graph V => activity q j x * draws (activity q j) k x) i 0 := by
  have h := draws_le (fun x : Graph V => suffix_errors q j x 0 k) (i+1) 0
  simp only [add_zero,draws_mul,draws_mark] at h
  refine h.trans (mul_le_mul_of_nonneg_left (draws_le ?_ i 0) (by positivity))
  intro x
  simp only [← draws_mul,← draws_avg]
  exact draws_le (fun y => charged_product q hn j x y) _ _

end SparseColours.Occ
