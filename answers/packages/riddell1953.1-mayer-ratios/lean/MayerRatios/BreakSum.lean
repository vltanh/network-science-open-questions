module

public import MayerRatios.BreakMass

@[expose] public section

namespace MayerRatios.Break

open Filter Topology Finset MeasureTheory MayerRatios.Tree MayerRatios.Graft
open scoped Classical
noncomputable section

variable {ι : Type} {d : ℕ} {f g : Space d → ℝ}

variable [Fintype ι] {n k : ℕ}

lemma integral_split (hf : Repulsive f) (hg : Gate g) (hn : Fintype.card ι = n+1) :
    ∑ p : Plan ι n, blockAmount f g p.2 = ∑ t : Tree ι, t.testedMass f g := by
  have h := integral_congr_ae (μ := sample ι f)
    (.of_forall (pointwise_sum (f := f) (g := g) hn))
  rw [integral_finsetSum _ (fun p _ => blockCost_int hf hg p.2),
    integral_finsetSum _ (fun t _ => test_int hf hg t)] at h
  simp_rw [blockCost_amount hf] at h
  exact h

lemma pieces_total (hf : Repulsive f) (hn : Fintype.card ι = n) (U : Labels ι k) :
    ∑ p : Pieces U.val, blockAmount f g (⟨U,p⟩ : Split ι k) =
      (k.factorial * rooted f k) * ((n-k).factorial * coeff f g (n-k)) := by
  rw [Fintype.sum_prod_type]
  have ha := Tree.sum_integral hf (Branch U.val)
  have hb := sum_block (g := g) hf (Trunk U.val)
  rw [branch_card U] at ha
  rw [trunk_card U hn] at hb
  rw [←ha,←hb,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  rfl

lemma size_total (hf : Repulsive f) (hn : Fintype.card ι = n) (hk : k ≤ n) :
    ∑ p : Split ι k, blockAmount f g p = n.factorial * (rooted f k * coeff f g (n-k)) := by
  rw [Fintype.sum_sigma,sum_congr rfl (fun U _ => pieces_total hf hn U),
    sum_const,card_univ,nsmul_eq_mul,labels_count hn]
  have h : (n.choose k:ℝ)*k.factorial*(n-k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  rw [←h]
  ring

/-- Reverse the detached size so that the initial block is the left convolution factor. -/
lemma plans_total (hf : Repulsive f) (hn : Fintype.card ι = n+1) :
    ∑ p : Plan ι n, blockAmount f g p.2 =
    (n+1).factorial * convolution (fun j => coeff f g (j+1)) (rooted f) n := by
  have h (k : ↥(range (n+1))) : k.val ≤ n+1 := (mem_range.mp k.property).le
  rw [Fintype.sum_sigma,sum_congr rfl (fun k _ => size_total hf hn (h k)),
    ←mul_sum,Finset.sum_coe_sort (range (n+1)) (fun k => rooted f k * coeff f g (n+1-k)),
    convolution]
  congr 1
  rw [← sum_range_reflect (fun k => rooted f k * coeff f g (n+1-k))]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [Nat.add_sub_cancel,show n+1-(n-j) = j+1 by omega,mul_comm]

lemma gate_step (hf : Repulsive f) (hg : Gate g) (n : ℕ) :
    gated f g (n+1) = convolution (fun j => coeff f g (j+1)) (rooted f) n := by
  rw [gated,tsum_fintype,← integral_split hf hg (Fintype.card_fin (n+1)),
    plans_total hf (Fintype.card_fin (n+1)),mul_div_cancel_left₀ _ (by positivity)]

end
end MayerRatios.Break
