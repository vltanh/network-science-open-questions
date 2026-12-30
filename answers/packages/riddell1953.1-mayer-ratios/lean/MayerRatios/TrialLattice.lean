module

public import MayerRatios.Defs
public import Mathlib.Data.Nat.Dist

@[expose] public section

namespace MayerRatios.Trial

open Finset
open scoped Classical
noncomputable section

abbrev Site (j : ℕ) := Fin 3 → Fin (j+1)

def parity {j : ℕ} (z : Site j) : ℕ :=
  ((z 0).val + (z 1).val + (z 2).val) % 2

/-- The larger parity class supplies enough labels for the trial packing. -/
lemma select (j : ℕ) :
    let N := ((j+1)^3+1)/2
    ∃ z : Fin N ↪ Site j, ∀ i k, parity (z i) = parity (z k) := by
  intro N
  let p : Site j → Prop := fun z => parity z = 0
  have hp (z : Site j) : parity z < 2 := Nat.mod_lt _ (by decide)
  have hcard := (univ : Finset (Site j)).card_filter_add_card_filter_not p
  have hsize : #(univ : Finset (Site j)) = (j+1)^3 := by
    simp [Site]
  rw [hsize] at hcard
  have hs : ∃ S : Finset (Site j), N ≤ #S ∧ ∀ x ∈ S, ∀ y ∈ S, parity x = parity y := by
    by_cases h : N ≤ #(univ.filter p)
    · refine ⟨univ.filter p,h,fun x hx y hy => ?_⟩
      exact (show parity x = 0 from (mem_filter.mp hx).2).trans
        (show parity y = 0 from (mem_filter.mp hy).2).symm
    refine ⟨univ.filter (fun x => ¬p x),?_,fun x hx y hy => ?_⟩
    · unfold N at h ⊢
      omega
    · have h₁ : parity x ≠ 0 := (mem_filter.mp hx).2
      have h₂ : parity y ≠ 0 := (mem_filter.mp hy).2
      have hx' := hp x
      have hy' := hp y
      omega
  obtain ⟨S,hS,hc⟩ := hs
  obtain ⟨z,hz⟩ := Function.Embedding.exists_of_card_le_finset
    (show Fintype.card (Fin N) ≤ #S by simpa using hS)
  exact ⟨z,fun i k => hc _ (hz ⟨i,rfl⟩) _ (hz ⟨k,rfl⟩)⟩

/-- Distinct sites in one parity class have lattice ℓ¹ distance at least two. -/
lemma distance {j : ℕ} {z w : Site j} (h : z ≠ w) (hp : parity z = parity w) :
    2 ≤ ∑ l, Nat.dist (z l).val (w l).val := by
  rw [Fin.sum_univ_three]
  by_contra! hl
  apply h
  unfold parity at hp
  unfold Nat.dist at hl
  funext i
  apply Fin.ext
  fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;> omega

end
end MayerRatios.Trial
