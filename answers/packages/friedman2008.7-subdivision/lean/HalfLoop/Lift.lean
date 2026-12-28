module

public import HalfLoop.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace HalfLoop

/-- A legal turn has a unique outgoing sheet. See `lem:liftTurn`. -/
theorem liftTurn {V E : Type} (G : Graph V E) (s : E → Bool)
    (h : ∀ e, s (G.rev e) = s e) (e f : E) (i j : Bool) :
    turn (lift G s h) (e,i) (f,j) ↔ turn G e f ∧ j = sheet (s e) i := by
  simp only [turn, lift, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨ht,hs⟩, hn⟩
    exact ⟨⟨ht, fun he => hn (by rw [he,hs])⟩, hs.symm⟩
  · rintro ⟨⟨ht,hn⟩, hs⟩
    exact ⟨⟨ht,hs.symm⟩, fun he => hn (Prod.mk.inj he).1⟩

/-- Collapse the sum over sheets at each outgoing dart. See `lem:liftRow`. -/
theorem liftRow {V E : Type} [Fintype E] (G : Graph V E) (s : E → Bool)
    (h : ∀ e, s (G.rev e) = s e) (x : E × Bool → ℝ) (e : E) (i : Bool) :
    row (lift G s h) x (e,i) = row G (fun f => x (f, sheet (s e) i)) e := by
  unfold row
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl ?_
  intro f _
  simp only [liftTurn, Fintype.sum_bool]
  cases (sheet (s e) i) <;> simp

/-- Pull back and average positive supervectors on the cover. See `thm:lifting`. -/
theorem lifting {V E : Type} [Fintype E] (G : Graph V E) (s : E → Bool)
    (h : ∀ e, s (G.rev e) = s e) (r : ℝ) :
    cap (lift G s h) r ↔ cap G r := by
  constructor
  · rintro ⟨x,hx,hx'⟩
    refine ⟨fun e => x (e,true) + x (e,false), fun e => add_pos (hx _) (hx _), ?_⟩
    intro e
    change row G (fun f => x (f,true) + x (f,false)) e ≤ _
    have hb (i : Bool) := hx' (e,i)
    change ∀ i, row (lift G s h) x (e,i) ≤ r ^ G.len e * x (e,i) at hb
    have H := add_le_add (hb true) (hb false)
    rw [liftRow, liftRow, ← mul_add] at H
    unfold row at H ⊢
    rw [← sum_add_distrib] at H
    refine le_trans (le_of_eq (sum_congr rfl ?_)) H
    intro f _
    cases he : s e <;> by_cases ht : turn G e f <;> simp [sheet,ht,add_comm]
  · rintro ⟨x,hx,hx'⟩
    refine ⟨fun p => x p.1, fun p => hx p.1, ?_⟩
    rintro ⟨e,i⟩
    change row (lift G s h) (fun p => x p.1) (e,i) ≤ _
    rw [liftRow]
    exact hx' e

/-- Switching the sheets removes fixed darts of length greater than one. See `lem:unlock`. -/
theorem unlock {V E : Type} (G : Graph V E) (s : E → Bool)
    (h : ∀ e, s (G.rev e) = s e)
    (hs : ∀ e, G.rev e = e → 1 < G.len e → s e = true) :
    admissible (lift G s h) := by
  rintro ⟨e,i⟩ he
  change (G.rev e, sheet (s e) i) = (e,i) at he
  change G.len e = 1
  rcases Prod.mk.inj he with ⟨he,hi⟩
  by_contra hn
  have hp := G.pos e
  rw [hs e he (by omega)] at hi
  cases i <;> simp [sheet] at hi

/-- Equal sheet increments can be concatenated in pairs. See `lem:anchored`. -/
theorem anchored (a b c d : ℕ) (hp : a = b + c) (hs : b^2 + c^2 ≤ d) :
    a^2 ≤ 2*d := by
  subst a
  nlinarith [sq_nonneg ((b:ℤ) - c)]

end HalfLoop
