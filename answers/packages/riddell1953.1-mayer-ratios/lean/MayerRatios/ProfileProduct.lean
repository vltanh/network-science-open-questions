module

public import MayerRatios.ProfileProductComponent
public import MayerRatios.ShoreFieldBase
public import MayerRatios.Region

@[expose] public section

namespace MayerRatios.Profile.Product

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Graft
variable {d : ℕ} {ι : Type} [Fintype ι] {f v : Space d → ℝ}

lemma term_integral (hf : Repulsive f) (hv : Gate v) (hi : Integrable v)
    (x : Space d) (s : Finset ι) :
    Integrable (term f v x s) volume ∧
    (∫ Y, term f v x s Y) = (∫ Y : Branch s → Space d, component f v x Y) *
      ∫ Z : Trunk s → Space d, Activity.gas f v Z := by
  have he := Region.split_preserves s d
  refine ⟨he.integrable_comp_of_integrable
    ((component_int _ hf hv x).mul_prod (Activity.gas_int _ hf hi)),?_⟩
  have h := he.integral_comp (Region.split s d).measurableEmbedding
    (fun p => component f v x p.1 * Activity.gas f v p.2)
  exact h.trans (integral_prod_mul _ _)

lemma term_class (hf : Repulsive f) (hv : Gate v) (hi : Integrable v)
    (x : Space d) (n k : ℕ) (hn : Fintype.card ι = n) (hk : k ≤ n) :
    (∑ s ∈ powersetCard k (univ : Finset ι), ∫ Y, term f v x s Y) =
      n.factorial * (((-1:ℝ)^k * Front.atRoot f v x k) * Activity.coefficient f v (n-k)) := by
  have h (s : Finset ι) (hs : s ∈ powersetCard k univ) :
      (∫ Y, term f v x s Y) =
        (k.factorial * ((-1:ℝ)^k * Front.atRoot f v x k)) *
        ((n-k).factorial * Activity.coefficient f v (n-k)) := by
    have hl := branch_card (⟨s,hs⟩ : Labels ι k)
    have hr := trunk_card (⟨s,hs⟩ : Labels ι k) hn
    simp only at hl hr
    rw [(term_integral hf hv hi x s).2,component_norm _ hf v,Activity.gas_norm _ hf v,hl,hr]
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,card_powersetCard,card_univ,hn]
  have hc : (n.choose k:ℝ) * k.factorial * (n-k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  rw [← hc]
  ring

end
end MayerRatios.Profile.Product

namespace MayerRatios.Profile

open Filter Finset MeasureTheory
open scoped Classical

/-- Expansion with an additional particle fixed at x, grouped by its component. -/
theorem pinnedProduct {d : ℕ} {f v : Space d → ℝ} (hf : Repulsive f) (hv : Gate v)
    (hi : Integrable v) (x : Space d) (n : ℕ) :
    Shore.Fields.coeff f (Shore.blocked f v x) n =
      convolution (fun j => (-1:ℝ)^j * Front.atRoot f v x j) (Shore.Fields.coeff f v) n := by
  have h : (∫ Y : Fin n → Space d, Activity.gas f (Shore.blocked f v x) Y) =
      ∑ s : Finset (Fin n), ∫ Y, Product.term f v x s Y := by
    rw [← integral_finsetSum _ (fun s _ => (Product.term_integral hf hv hi x s).1)]
    exact integral_congr_ae (Eventually.of_forall (Product.split hf v x))
  rw [Activity.gas_norm _ hf _,Fintype.card_fin,← powerset_univ,sum_powerset,card_univ,
    Fintype.card_fin,sum_congr rfl (fun k hk =>
      Product.term_class hf hv hi x n k (Fintype.card_fin n)
        (Nat.le_of_lt_succ (mem_range.mp hk))),← mul_sum] at h
  exact mul_left_cancel₀ (show (n.factorial : ℝ) ≠ 0 by positivity) h

end MayerRatios.Profile
