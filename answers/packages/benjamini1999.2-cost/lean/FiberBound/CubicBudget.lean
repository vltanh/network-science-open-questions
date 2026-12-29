module

public import FiberBound.CubicPrice
public import FiberBound.Tree

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Cubic

lemma all_steps {P : Seat → Prop} (u v : Seat) (hu : P u)
    (h : ∀ w, P w → P (w+1)) : P v := by
  have hs : ∀ j : Fin 9, j.succ = j.castSucc + 1 := by decide
  have ht (j : Seat) : P (u+j) := by
    induction j using Fin.induction with
    | zero => simpa using hu
    | succ j ih => rw [hs,← add_assoc]; exact h _ ih
  simpa using ht (v-u)

lemma proper (M : Finset Seat) (hp : M.Nonempty) (hm : M.card < 10) :
    cycleCount M < M.card := by
  by_contra! h
  have he := eq_of_subset_of_card_le (filter_subset _ _) (show M.card ≤
    #(M.filter fun u => u+1 ∈ M) from h)
  obtain ⟨u,hu⟩ := hp
  have ha (v) : v ∈ M :=
    all_steps (P := fun t => t ∈ M) u v hu
      (fun w hw => (mem_filter.mp (show w ∈ M.filter (fun x => x+1 ∈ M) by rwa [he])).2)
  have hc := card_le_card (show (univ : Finset Seat) ⊆ M from fun v _ => ha v)
  simp [Seat] at hc
  omega

lemma ports_bound (M : Finset Seat) : #(fullPorts M) ≤ M.card := by
  refine (card_le_card (show fullPorts M ⊆ M.image port from ?_)).trans card_image_le
  intro i hi
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < #(positions i) by rw [two_positions];decide)
  exact mem_image.mpr ⟨u,(full_iff _ _).mp hi hu,(mem_filter.mp hu).2⟩

lemma single_bound (M : Finset Seat) (hp : M.Nonempty) {x f : ℕ}
    (hx : x ≤ 2) (hf : f ≤ #(fullPorts M)) (h : x = 2 → (fullPorts M).Nonempty) :
    22 * (cycleCount M + x) + 2 * f ≤ 27 * M.card + if x = 2 then 4 else 0 := by
  by_cases ht : x = 2
  · have := portPrice M (h ht)
    rw [ite_eq_left ht]
    omega
  by_cases hm : M.card < 10
  · have := proper M hp hm
    have := ports_bound M
    omega
  · have : cycleCount M ≤ M.card := card_filter_le _ _
    have := ports_bound M
    omega

lemma cell_bound (M : Finset Seat) (hp : M.Nonempty) {x : ℕ}
    (hx : x ≤ 2) (h : x = 2 → (fullPorts M).Nonempty) :
    cycleCount M + x ≤ M.card + M.card / 4 := by
  by_cases hm : M.card < 10
  · have := proper M hp hm
    by_cases ht : x = 2
    · have := portPrice M (h ht)
      omega
    omega
  · have : cycleCount M ≤ M.card := card_filter_le _ _
    omega

end Cubic

end FiberBound
