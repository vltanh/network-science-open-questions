module

public import FiberBound.Packing
public import FiberBound.Action
public import FiberBound.Moments
public import FiberBound.Universal

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Incidence

variable {Q : Type}

variable {M : Type} [Group M]

variable [Fintype Q] [Nonempty Q] [Fintype M]

def price (J : Finset Q) (m : ℕ) (C : Finset (Equiv.Perm Q)) := budget J C m

lemma budget_cell (J : Finset Q) (K : Finset (Flag M Q)) :
    (∑ v ∈ K, induced (joined J) K v) ≤ ∑ v ∈ K, Bag.value (price J (Fintype.card M)) K v := by
  refine (cell_bound J K).trans_eq ?_
  rw [sum_bags]
  refine sum_congr rfl fun x hx => ?_
  have h : (Bag.slice K x).Nonempty := by rw [slice_eq]; exact mem_support.mp hx
  simpa only [slice_eq,price] using (Bag.value_bag (price J (Fintype.card M)) K x h).symm

def bound (J : Finset Q) (m : ℕ) : ℝ :=
  J.card * ((m:ℝ)-1) * width J * (1 / (2*J.card-1:ℝ) +
    (J.card-1:ℝ)^2 / (J.card * (2*J.card-1:ℝ) * (Fintype.card Q-1:ℝ)) +
    2/(J.card * (m-1:ℝ)))

omit [Fintype M] in
lemma packed (J : Finset Q) (hj : 1 < J.card) (m : ℕ) (hm : 1 < m)
    (c : Flag M Q → Finset (Flag M Q)) (hc : cells c) :
    (∑ σ, Bag.value (price J m) (c (1,σ)) (1,σ)) ≤
      Fintype.card (Equiv.Perm Q) * bound J m := by
  have hmr : 1 < (m:ℝ) := by exact_mod_cast hm
  have hmp : 0 < (m-1:ℝ) := by linarith
  have hr : 0 < (J.card:ℝ) := by exact_mod_cast (show 0 < J.card by omega)
  rw [Bag.sum_values hc]
  simp only [price,budget,sum_add_distrib,← mul_sum,Bag.sum_sizes hc]
  simp only [slice_eq]
  have hs := bag_squares J (card_pos.mp (by omega)) hc
  have he := hs.trans (sum_le_sum (s := univ) (fun σ _ => mean_ratio J hj σ))
  rw [sum_const,nsmul_eq_mul,card_univ] at he
  refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left he hmp.le) _) ?_
  unfold bound
  have hq : 1 < (Fintype.card Q:ℝ) := by exact_mod_cast hj.trans_le (card_le_univ _)
  have hq' : 0 < (Fintype.card Q-1:ℝ) := by linarith
  have hr' : 0 < (2*J.card-1:ℝ) := by
    have : 1 < (J.card:ℝ) := by exact_mod_cast hj
    linarith
  apply le_of_eq
  field_simp

lemma law_bound (J : Finset Q) (hj : 1 < J.card) (hm : 1 < Fintype.card M)
    {S : Finset (Act M Q)} (he : cayley (joined J) (frame M Q) S) :
    bound J (Fintype.card M) ∈ upperBounds (lawScores (joined J) (frame M Q)) := by
  let : Countable (Bags M Q) := countable_bags
  exact Bag.transfer he frame_shift (price J (Fintype.card M)) _ (budget_cell J)
    (packed J hj _ hm)

end Incidence

end FiberBound
