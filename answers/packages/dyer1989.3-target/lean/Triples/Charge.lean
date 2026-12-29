module

public import Triples.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Triples

variable {V : Type} [Fintype V]

lemma rowSum {R : V → V → Prop} (f : V → ℤ) {i j k : V}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : ∀ u, R i u ↔ u = i ∨ u = j ∨ u = k) :
    row R f i = f i + f j + f k := by
  have he : univ.filter (fun u => R i u) = {i,j,k} := by
    ext u
    simp [h]
  unfold row
  rw [← sum_filter, he]
  simp [hij, hik, hjk, add_assoc]

/-- Vanishing of each row charge under a zero total. See `lem:zero`. -/
theorem zeroRows (U : Type) [Fintype U] (a f : U → ℤ) (t : ℤ)
    (R : U → U → Prop) (hr : Solution a t R) (hz : ∑ i, f i = 0)
    (h : ∀ i j k, a i + a j + a k = t → 0 ≤ f i + f j + f k) :
    ∀ i, row R f i = 0 := by
  have refl (i : U) : R i i := by
    obtain ⟨j,k,_,_,_,_,e⟩ := hr.2 i
    exact (e i).2 (Or.inl rfl)
  have flip (i j : U) (e : R i j) : R j i := by rw [hr.1 i j e]; exact refl _
  have sym (i j : U) : R i j ↔ R j i := ⟨flip i j, flip j i⟩
  have eq : ∑ i, row R f i = 0 := by
    calc
      _ = ∑ j, row R (fun _ => f j) j := by
        unfold row
        rw [sum_comm]
        refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
        simp only [sym i j]
      _ = ∑ j, (f j + f j + f j) := by
        refine sum_congr rfl fun j _ => ?_
        obtain ⟨i,k,h₁,h₂,h₃,_,e⟩ := hr.2 j
        exact rowSum (fun _ => f j) h₁ h₂ h₃ e
      _ = 0 := by simp [sum_add_distrib, hz]
  have pos : ∀ i ∈ univ, 0 ≤ row R f i := by
    intro i _
    obtain ⟨j,k,h₁,h₂,h₃,h₄,e⟩ := hr.2 i
    rw [rowSum f h₁ h₂ h₃ e]
    exact h i j k h₄
  exact fun i => (sum_eq_zero_iff_of_nonneg pos).mp eq i (mem_univ _)

end Triples
