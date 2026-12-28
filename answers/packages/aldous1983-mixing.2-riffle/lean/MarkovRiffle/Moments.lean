module

public import MarkovRiffle.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace MarkovRiffle

def pairedTuples (J ι : Type) : (J × Bool → ι) ≃ (J → ι × ι) where
  toFun f j := (f (j, false), f (j, true))
  invFun g t := if t.2 then (g t.1).2 else (g t.1).1
  left_inv f := by funext ⟨i, b⟩; cases b <;> rfl
  right_inv g := by funext i; rfl

/-- A product estimate on paired positions bounds arbitrary even moments. See `lem:pairing`. -/
theorem pairing {Ω ι J : Type} [Fintype Ω] [Fintype ι] [Fintype J] (P : Law Ω)
    (Z : Ω → ι → ℝ) (D : ι → ι → ℝ) (hd : ∀ i j, 0 ≤ D i j)
    (h : ∀ f : J × Bool → ι, ∃ σ : Equiv.Perm (J × Bool),
      P.avg (fun ω => ∏ t, Z ω (f t)) ≤
        ∏ j, D (f (σ (j, false))) (f (σ (j, true)))) :
    P.avg (fun ω => (∑ i, Z ω i) ^ (2 * Fintype.card J)) ≤
      ((2 * Fintype.card J).factorial : ℝ) * (∑ i, ∑ j, D i j) ^ Fintype.card J := by
  let T := J × Bool
  let cost (f : J × Bool → ι) := ∏ j : J, D (f (j, false)) (f (j, true))
  have total : (∑ f, cost f) = (∑ i, ∑ j, D i j) ^ Fintype.card J := by
    calc
      _ = ∑ g : J → ι × ι, ∏ j, D (g j).1 (g j).2 :=
        Fintype.sum_equiv (pairedTuples J ι) _ _ fun _ => rfl
      _ = ∏ _ : J, ∑ q : ι × ι, D q.1 q.2 :=
        (Fintype.prod_sum (κ := fun _ : J => ι × ι) (fun _ q => D q.1 q.2)).symm
      _ = _ := by rw [prod_const, card_univ, Fintype.sum_prod_type' D]
  have hx (ω : Ω) : (∑ i, Z ω i) ^ (2 * Fintype.card J) =
      ∑ f : T → ι, ∏ t, Z ω (f t) := by
    rw [← Fintype.prod_sum (κ := fun _ : T => ι) (fun _ i => Z ω i),
      prod_const, card_univ]
    simp [T, Fintype.card_prod, Nat.mul_comm]
  calc
    _ = ∑ f : T → ι, P.avg (fun ω => ∏ t, Z ω (f t)) := by
      unfold Law.avg
      simp_rw [hx, mul_sum]
      rw [sum_comm]
    _ ≤ ∑ f : T → ι, ∑ σ : Equiv.Perm T, cost (f ∘ σ) := by
      refine sum_le_sum fun f _ => ?_
      obtain ⟨σ, he⟩ := h f
      refine he.trans ?_
      change cost (f ∘ σ) ≤ _
      exact single_le_sum (f := fun π : Equiv.Perm T => cost (f ∘ π))
        (fun _ _ => prod_nonneg fun _ _ => hd _ _) (mem_univ σ)
    _ = ∑ _σ : Equiv.Perm T, ∑ f, cost f := by
      rw [sum_comm]
      refine sum_congr rfl fun σ _ => ?_
      exact (σ.symm.arrowCongr (Equiv.refl ι)).sum_comp cost
    _ = _ := by
      rw [total, sum_const, card_univ, nsmul_eq_mul, Fintype.card_perm]
      simp [T, Fintype.card_prod, Nat.mul_comm]

end MarkovRiffle
