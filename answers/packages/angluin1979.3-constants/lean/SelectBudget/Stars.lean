module

public import SelectBudget.Switching

@[expose] public section
open Finset
open Real
open scoped Classical
noncomputable section

namespace SelectBudget


/-- An untouched target has at least uniform mass under a weighted residual star. See `lem:favorite`. -/
theorem favorite {V : Type} (R : Finset V) (f : V → ℝ) (k : ℕ)
    (v : V) (hv : v ∈ R) (hf : ∀ i ∈ R, 0 ≤ f i) (hm : ∀ i ∈ R, f i ≤ f v) :
    (k:ℝ) * (∑ s ∈ R.powersetCard k, ∏ j ∈ s, f j) ≤
      R.card * ∑ s ∈ R.powersetCard k, if v ∈ s then (∏ j ∈ s, f j) else 0 := by
  let τ := fun i : V => (Equiv.swap i v).toEmbedding
  let w := fun s : Finset V => ∏ j ∈ s, f j
  let mass := fun i => ∑ s ∈ R.powersetCard k, if i ∈ s then w s else 0
  have big : ∀ i ∈ R, mass i ≤ mass v := by
    intro i hi
    have closed : ∀ s ∈ R.powersetCard k, s.map (τ i) ∈ R.powersetCard k := by
      intro s hs
      obtain ⟨sub,hk⟩ := mem_powersetCard.mp hs
      refine mem_powersetCard.mpr ⟨?_, by rw [card_map, hk]⟩
      intro j hj
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hj
      change Equiv.swap i v x ∈ R
      rw [Equiv.swap_apply_def]
      split_ifs <;> first | exact hv | exact hi | exact sub hx
    have invol : ∀ s : Finset V, (s.map (τ i)).map (τ i) = s := by
      intro s
      ext x
      simp [τ,mem_map_equiv]
    have z : mass v = ∑ s ∈ R.powersetCard k, if i ∈ s then w (s.map (τ i)) else 0 := by
      refine sum_bij' (fun s _ => s.map (τ i)) (fun s _ => s.map (τ i))
        closed closed (fun s _ => invol s) (fun s _ => invol s) ?_
      intro s _
      rw [invol]
      simp [τ,mem_map_equiv]
    rw [z]
    unfold mass
    apply sum_le_sum
    intro s hs
    by_cases h : i ∈ s
    · rw [ite_eq_left h,ite_eq_left h]
      by_cases g : v ∈ s
      · have fixed : s.map (τ i) = s := by
          ext x
          rw [show τ i = (Equiv.swap i v).toEmbedding by rfl, mem_map_equiv]
          simp only [Equiv.symm_swap, Equiv.swap_apply_def]
          split_ifs with a b
          · simpa [a] using (show v ∈ s ↔ i ∈ s by simp [h,g])
          · simpa [b] using (show i ∈ s ↔ v ∈ s by simp [h,g])
          · rfl
        rw [fixed]
      unfold w
      rw [prod_map]
      apply Finset.prod_le_prod₀ (fun x hx => hf x ((mem_powersetCard.mp hs).1 hx))
      intro x hx
      change f x ≤ f (Equiv.swap i v x)
      have hvx : x ≠ v := by rintro rfl; contradiction
      rw [Equiv.swap_apply_def,ite_eq_right hvx]
      split
      · subst x
        exact hm _ hi
      exact le_rfl
    simp [h]
  have tot : (∑ i ∈ R, mass i) = (k:ℝ) * ∑ s ∈ R.powersetCard k, w s := by
    unfold mass
    rw [sum_comm,Finset.mul_sum]
    apply sum_congr rfl
    intro s hs
    obtain ⟨hs,hk⟩ := mem_powersetCard.mp hs
    rw [sum_ite_mem R s (fun _ => w s),inter_eq_right.mpr hs, sum_const, hk, nsmul_eq_mul]
  have u := sum_le_sum big
  rw [tot,sum_const,nsmul_eq_mul] at u
  exact u

end SelectBudget
