module

public import CliqueSubdivisions.PivotCapture

/-! Simultaneous equality of the first subdivision step and the
first step with sufficiently many core vertices of at least the maximum target degree. -/

@[expose] public section

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

theorem first_family_steps {ι : Type} [Fintype ι] {v : ι → ℕ}
    (H : ∀ i, SimpleGraph (Fin (v i))) (D : ι → ℕ)
    (hH : ∀ i j, 2 ≤ deg (H i) j) (hd : ∀ i j, deg (H i) j ≤ D i)
    (hD : ∀ i, 4 ≤ D i) (hb : ∀ i, 0 < demand (H i) (D i)) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      ∀ i, ∃ m, arrives (hubs (D i) (demand (H i) (D i))) π m ∧
        arrives (occurs (H i)) π m)) atTop (𝓝 1) := by
  have hf (i) : Tendsto (fun n => prob uniformOrder
      (fun π : Ordering n => ¬ Pivot.success (H i) (D i) π)) atTop (𝓝 0) := by
    have h := (Pivot.first_fixed (hH i) (hd i) (hD i) (hb i)).const_sub 1
    simpa only [prob_not (uniform_sum _),sub_self] using h
  have h := (rare_union (fun n => uniformOrder (n := n.choose 2))
    (fun _ => uniform_nonneg) (fun i n π => ¬ Pivot.success (n := n) (H i) (D i) π)
    hf).const_sub 1
  rw [sub_zero] at h
  apply h.congr
  intro n
  rw [← prob_not (uniform_sum _)]
  exact prob_congr fun _ => not_exists_not

theorem first_clique_step (D : ℕ) (hD : 4 ≤ D) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      ∃ m, arrives (hubs D (D+1)) π m ∧
        arrives (occurs (⊤ : SimpleGraph (Fin (D+1)))) π m)) atTop (𝓝 1) := by
  let H := (⊤ : SimpleGraph (Fin (D+1)))
  have hd (i : Fin (D+1)) : deg H i = D := by simp [H,clique_degree]
  have hb : demand H D = D+1 := by simp [H,clique_demand]
  have h := Pivot.first_fixed (H := H) (D := D)
    (fun i => by rw [hd]; omega) (fun i => (hd i).le) hD (by rw [hb]; omega)
  unfold Pivot.success at h
  rw [hb] at h
  exact h

end

end CliqueSubdivisions
