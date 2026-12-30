module

public import ThetaCube.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ThetaCube



/-- Geometric control of signed Fourier levels bounds the total mass. See `lem:freq`. -/
theorem frequencies (J : ℕ) (a e : ℝ) (z : ℕ → ℝ) (h : -(a^2)/4 ≤ e)
    (hz : ∀ j < J, -(2*a^2)*(1/16 : ℝ)^(j+1) ≤ z j) :
    a^2/2 ≤ a^2 + e + ∑ j ∈ range J, z j := by
  have hsum := Finset.sum_le_sum (s := range J)
    (fun j hj => hz j (mem_range.mp hj))
  simp only [pow_succ, ← mul_sum, ← sum_mul] at hsum
  have hG := mul_neg_geom_sum (1/16 : ℝ) J
  have hN : 0 ≤ (1/16 : ℝ)^J := by positivity
  have hU : (∑ j ∈ range J, (1/16 : ℝ)^j) ≤ 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hU (sq_nonneg a)]

/-- Vertices with large retained sets are few in a thinning relation. See `lem:low`. -/
theorem smallKeep {V : Type} (R : V → V → Prop) (b : ℕ) (q : ℝ)
    (ht : thinning R b (2*q-1)) (hq : 0 ≤ q) (S : Finset V) :
    ∃ L ⊆ S, ((L.card : ℝ) ≤ q*S.card ∨ L.card ≤ b) ∧
      ∀ x ∈ S, x ∉ L → ((keep R S x).card : ℝ) ≤ q*S.card := by
  let L := S.filter fun x => q*S.card < ((keep R S x).card : ℝ)
  have hS : L ⊆ S := filter_subset _ _
  refine ⟨L,hS,?_,fun x hx h => le_of_not_gt (fun h' => h (mem_filter.mpr ⟨hx,h'⟩))⟩
  by_cases hl : L.card ≤ b
  · exact Or.inr hl
  obtain ⟨x,hx,hh⟩ := ht L (lt_of_not_ge hl)
  have hh' := (mem_filter.mp hx).2
  have hdiff : (keep R S x).card + L.card ≤ S.card + (keep R L x).card := by
    have he : keep R S x ∩ L = keep R L x := by
      ext z
      simp only [keep,mem_inter,mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hS h.1,h.2⟩,h.1⟩⟩
    have hu : keep R S x ∪ L ⊆ S := union_subset (filter_subset _ _) hS
    have hf := card_union_add_card_inter (keep R S x) L
    rw [he] at hf
    have hn := card_le_card hu
    omega
  have hs' : ((keep R S x).card : ℝ) + L.card ≤ S.card + (keep R L x).card := by
    exact_mod_cast hdiff
  left
  by_cases h₁ : 1 ≤ q
  · exact le_trans (by exact_mod_cast card_le_card hS : (L.card : ℝ) ≤ S.card)
      (le_mul_of_one_le_left (by positivity) h₁)
  have h₂ : 2*(1-q) * L.card < (1-q)*S.card := by linarith
  have h₃ := (lt_of_mul_lt_mul_left (show (1-q)*(2*L.card) < (1-q)*S.card by linarith) (by linarith : 0 ≤ 1-q))
  have h₄ : 0 ≤ ((keep R L x).card : ℝ) := by positivity
  nlinarith

end ThetaCube
