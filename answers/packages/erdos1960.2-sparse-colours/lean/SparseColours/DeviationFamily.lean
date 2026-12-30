module

public import SparseColours.DeviationLayers
public import SparseColours.DeviationSets

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Deviation

open SparseColours.Occ
open Real (exp)

variable {V : Type} [Fintype V] {n m u q k d : ℕ}

/-- Total weight over disjoint families of possible obstructions. -/
def familyWeight (u : ℕ) (x : Graph V) :=
  ∑ F ∈ (univ.powerset.filter admissible : Finset (Finset (Finset V))),
    (∏ S ∈ F, price (Fintype.card V) u S.card) * tilt F x

lemma family_nn (u : ℕ) (x : Graph V) : 0 ≤ familyWeight u x :=
  sum_nonneg fun F _ => mul_nonneg (prod_nonneg fun _ _ => price_nn _ _ _) (tilt_nn F x)

/-- Expand the product over all vertex sets after bounding the moments of
disjoint families. This way the dependence on the number of sets costs only
an exponential in u. -/
lemma family_draws (hn : 2 ≤ Fintype.card V) (hm : 8*m ≤ Fintype.card V) (u : ℕ) :
    draws (familyWeight u) m (0 : Graph V) ≤ exp (100*u) := by
  let v (S : Finset V) := price (Fintype.card V) u S.card * exp (S.card:ℝ)
  have hv (S : Finset V) : 0 ≤ v S := mul_nonneg (price_nn _ _ _) (Real.exp_pos _).le
  refine le_trans ?_ (Real.exp_le_exp.mpr (total_price hn u))
  rw [Real.exp_sum]
  refine le_trans ?_ (prod_le_prod₀ (f:=fun S => 1 + v S)
    (fun S _ => add_nonneg zero_le_one (hv S))
    (fun S _ => by rw [add_comm]; exact Real.add_one_le_exp (v S)))
  rw [prod_one_add]
  have hs : univ.powerset.filter admissible ⊆ (univ : Finset (Finset V)).powerset :=
    filter_subset _ _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (f:=fun F => ∏ S ∈ F, v S) (fun _ _ _ => prod_nonneg fun _ _ => hv _))
  unfold familyWeight
  rw [draws_sum]
  apply sum_le_sum
  intro F hF
  rw [draws_mul]
  unfold v
  rw [prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left (tilt_draws hn hm (mem_filter.mp hF).2)
    (prod_nonneg fun _ _ => price_nn _ _ _)

omit [Fintype V] in
private lemma capped_cost (F : Finset (Finset V)) (a : Finset V → ℕ)
    (h : u ≤ ∑ S ∈ F, a S) : u ≤ ∑ S ∈ F, min u (a S) := by
  by_cases hh : ∃ S ∈ F, u ≤ a S
  · obtain ⟨S,hs,hu⟩ := hh
    exact (min_eq_left hu).symm.le.trans
      (single_le_sum (f:=fun T => min u (a T)) (fun _ _ => Nat.zero_le _) hs)
  exact h.trans (sum_le_sum fun S hs =>
    le_min (le_of_not_ge (fun he => hh ⟨S,hs,he⟩)) le_rfl)

/-- The sum over families dominates its summand at any admissible family. -/
lemma selected_family {F : Finset (Finset V)} (hf : admissible F) (u : ℕ) (x : Graph V) :
    (∏ S ∈ F, price (Fintype.card V) u S.card) * tilt F x ≤ familyWeight u x := by
  have h : F ∈ univ.powerset.filter admissible :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hf⟩
  unfold familyWeight
  apply single_le_sum (f:=fun G => (∏ S ∈ G, price (Fintype.card V) u S.card) * tilt G x) _ h
  exact fun G _ => mul_nonneg (prod_nonneg fun _ _ => price_nn _ _ _) (tilt_nn G x)

/-- A family witnessing total cost at least u contributes at least the
u-th power of the gain, even if one set accounts for more than u units. -/
lemma family_large [NeZero q] (hn : 2 ≤ Fintype.card V) (hq : 3 ≤ q) (hu : 0 < u)
    (x : Graph V) {F : Finset (Finset V)} (hf : admissible F)
    (ht : u ≤ ∑ S ∈ F, opt q (insideSet S x))
    (he : ∀ S ∈ F, 1 ≤ opt q (insideSet S x) ∧
      S.card + q * opt q (insideSet S x) ≤ (insideSet S x).card + slack q) :
    gain q (Fintype.card V) u ^ u ≤ familyWeight u x := by
  have hg := gain_pos hq (by omega : 0 < Fintype.card V) hu
  rcases le_total (gain q (Fintype.card V) u) 1 with h|h
  · have h₀ : admissible (∅ : Finset (Finset V)) := by simp [admissible]
    refine le_trans ?_ (selected_family h₀ u x)
    simpa [tilt] using pow_le_pow_left₀ hg.le h u
  refine (pow_le_pow_right₀ h (capped_cost _ _ ht)).trans ?_
  rw [← prod_pow_eq_pow_sum]
  refine le_trans ?_ (selected_family hf u x)
  unfold tilt
  rw [← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro S hs
  obtain ⟨ha,hb⟩ := he S hs
  apply charge_set hq (by omega) hu (card_pos.mpr (hf.1 _ hs)) S.card_le_univ
    (lt_min hu ha) (min_le_left _ _)
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (min_le_right _ _)) _).trans hb


end SparseColours.Deviation
