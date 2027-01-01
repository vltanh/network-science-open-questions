module

public import CliqueSubdivisions.ArrivalLawInduction

@[expose] public section

namespace CliqueSubdivisions.Arrival

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {m : ℕ} {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]

theorem recurrence_limit (D : Fin (m+1) → ℕ) (a : Fin (m+1) → ℝ)
    (w : ∀ n, Ω n → ℝ) (X : ∀ n, Ω n → Fin (m+1) → ℕ)
    (hD : Monotone D) (ha : ∀ i, 0 ≤ a i)
    (hw : ∀ n x, 0 ≤ w n x) (hs : ∀ n, ∑ x, w n x = 1)
    (hm : ∀ n x i j, i ≤ j → D i = D j → X n x i ≤ X n x j)
    (ht : ∀ j, Last D j → ∀ b : ℕ, Tendsto (fun n =>
      prob (w n) (fun x => b ≤ X n x j))
      atTop (𝓝 (tail (∑ i ∈ group D j, a i) b)))
    (hr : Recurrence D a w X) (E : (Fin (m+1) → ℕ) → Prop) :
    Tendsto (fun n => prob (w n) (fun x => E (X n x)))
      atTop (𝓝 (arrivalMass D a E)) := by
  have h := degree_limit ha hw hs hm ht hr (D (Fin.last m)+1) E
  rw [before_last hD] at h
  have h' := h.add_const (arrivalMass D a E)
  rw [zero_add] at h'
  exact h'.congr fun _ => sub_add_cancel _ _

end

end CliqueSubdivisions.Arrival
