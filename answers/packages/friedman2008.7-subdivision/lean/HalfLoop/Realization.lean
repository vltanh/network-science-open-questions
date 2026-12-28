module

public import HalfLoop.Chains
public import HalfLoop.Lift

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace HalfLoop

/-- Preserve every rate bound by stretching the darts into unit chains. See `thm:subdivision`. -/
theorem subdivision {V E : Type} [Fintype E] (G : Graph V E)
    (ha : admissible G) (r : ℝ) (hr : 0 < r) :
    cap (unit G) r ↔ cap G r := by
  constructor
  · rintro ⟨x,hx,h⟩
    have hh (p : Segment G) : row (unit G) x p ≤ r * x p := by
      simpa only [unit, pow_one, row] using h p
    refine ⟨fun e => x (start G e), fun e => hx _, ?_⟩
    intro e
    have hu (j : ℕ) (hj : j < G.len e) :
        x ⟨e,⟨j,hj⟩⟩ ≤ r^j * x (start G e) := by
      induction j with
      | zero => simp [start]
      | succ j ih =>
        have hi : j < G.len e := by omega
        have H := hh ⟨e,⟨j,hi⟩⟩
        rw [innerRow G ha x e _ hj] at H
        refine H.trans ?_
        rw [pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih hi) hr.le
    let i : Fin (G.len e) := ⟨G.len e-1, by have := G.pos e; omega⟩
    have hi : i.val+1 = G.len e := by dsimp [i]; have := G.pos e; omega
    have he := hh ⟨e,i⟩
    rw [endRow G x e i hi] at he
    refine he.trans ((mul_le_mul_of_nonneg_left (hu i.val i.isLt) hr.le).trans ?_)
    rw [← mul_assoc, ← pow_succ', hi]
  · rintro ⟨x,hx,h⟩
    let y : Segment G → ℝ := fun p => r ^ p.2.val * x p.1
    refine ⟨y, fun p => mul_pos (pow_pos hr _) (hx _), ?_⟩
    rintro ⟨e,i⟩
    change row (unit G) y ⟨e,i⟩ ≤ r ^ 1 * (r ^ i.val * x e)
    rw [pow_one, ← mul_assoc, ← pow_succ']
    rcases Nat.lt_or_eq_of_le i.isLt with hi|hi
    · rw [innerRow G ha y e i hi]
    · change i.val + 1 = G.len e at hi
      rw [endRow G y e i hi, hi]
      simpa only [row, y, start, pow_zero, one_mul] using h e

/-- A unit graph with the same positive comparison rates. See `thm:realization`. -/
theorem realization {V E : Type} [Fintype E] (G : Graph V E) (s : E → Bool)
    (h : ∀ e, s (G.rev e) = s e)
    (hs : ∀ e, G.rev e = e → 1 < G.len e → s e = true) :
    (∀ p, (model G s h).len p = 1) ∧
    (∀ r : ℝ, 0 < r → (cap (model G s h) r ↔ cap G r)) ∧
    rate (model G s h) = rate G := by
  have hc (r : ℝ) (hr : 0 < r) : cap (model G s h) r ↔ cap G r :=
    (subdivision _ (unlock G s h hs) r hr).trans (lifting G s h r)
  refine ⟨fun _ => rfl, hc, ?_⟩
  unfold rate
  congr 1
  ext r
  exact and_congr_right (hc r)

end HalfLoop
