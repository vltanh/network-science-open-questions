module

public import CliqueSubdivisions.J1Linear
public import CliqueSubdivisions.J1Knots

@[expose] public section

namespace CliqueSubdivisions.Arrival.TimeChange

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {r k : ℕ} {T ε a b u : ℝ} {x y : ℝ → Fin r → ℕ}

variable {t p q : Fin (k+1) → ℝ}

lemma synchronized (hx : RegularCount x) (hy : RegularCount y)
    (hp : Knots x t p) (hq : Knots y t q)
    (he : ∀ i, x (t i) = y (t i)) (hz : y (t 0) = 0)
    {φ : ℝ ≃o ℝ} (hv : ∀ i, φ (p i) = q i) :
    ∀ i, ∀ u ≤ p i, x u = y (φ u) := by
  have hval (i) : x (p i) = y (q i) := (hp.value i).trans ((he i).trans (hq.value i).symm)
  refine Fin.induction ?_ ?_
  · intro u hu
    have hy₀ := (hq.value 0).trans hz
    have hx₀ := (hval 0).trans hy₀
    have hu' := (φ.monotone hu).trans_eq (hv 0)
    have h₁ : x u = 0 := le_antisymm ((hx.1 hu).trans_eq hx₀) (fun _ => Nat.zero_le _)
    have h₂ : y (φ u) = 0 := le_antisymm ((hy.1 hu').trans_eq hy₀) (fun _ => Nat.zero_le _)
    exact h₁.trans h₂.symm
  intro i ih u hu
  rcases le_or_gt u (p i.castSucc) with hl|hl
  · exact ih u hl
  rcases hu.eq_or_lt with rfl|hu'
  · rw [hv]
    exact hval _
  have hl' := (hv i.castSucc).symm.trans_lt (φ.strictMono hl)
  have hu'' := (φ.strictMono hu').trans_eq (hv i.succ)
  exact (hp.between hx i ⟨hl.le,hu'⟩).trans
    ((he _).trans (hq.between hy i ⟨hl'.le,hu''⟩).symm)

end

end CliqueSubdivisions.Arrival.TimeChange
