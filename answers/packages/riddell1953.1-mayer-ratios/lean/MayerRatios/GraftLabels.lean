module

public import MayerRatios.GraftWeight

@[expose] public section

namespace MayerRatios.Graft

open Filter Topology Finset MeasureTheory MayerRatios.Tree
open scoped Classical
noncomputable section

variable {ι : Type} {d : ℕ} {f : Space d → ℝ}

/-- Choose the k labels on the detached side. -/
abbrev Labels (ι : Type) [Fintype ι] (k : ℕ) :=
  {U : Finset ι // U ∈ powersetCard k univ}

abbrev Pieces (U : Finset ι) := Tree (Branch U) × Tree (Trunk U)

abbrev Split (ι : Type) [Fintype ι] (k : ℕ) :=
  Σ U : Labels ι k, Pieces U.val

abbrev Marked (ι : Type) [Fintype ι] (k : ℕ) :=
  Σ p : Split ι k, Option (Trunk p.1.val)

abbrev Cuts (ι : Type) [Fintype ι] (n : ℕ) :=
  Σ k : ↥(splitSizes n), Marked ι k.val

variable [Fintype ι] {n k : ℕ}

lemma labels_card (U : Labels ι k) : U.val.card = k :=
  (mem_powersetCard.mp U.property).2

lemma branch_card (U : Labels ι k) : Fintype.card (Branch U.val) = k :=
  (Fintype.card_coe U.val).trans (labels_card U)

lemma trunk_card (U : Labels ι k) (hn : Fintype.card ι = n) :
    Fintype.card (Trunk U.val) = n-k := by
  rw [Fintype.card_subtype_compl (fun i => i ∈ U.val),hn,branch_card U]

lemma labels_count (hn : Fintype.card ι = n) : Fintype.card (Labels ι k) = n.choose k := by
  rw [Fintype.card_coe (powersetCard k (univ : Finset ι)),card_powersetCard,card_univ,hn]

def cost (f : Space d → ℝ) (p : Split ι k) (z : ι → Draw d) :=
  separate p.1.val p.2.1 p.2.2 f z

def amount (f : Space d → ℝ) (p : Split ι k) := p.2.1.integralWeight f * p.2.2.integralWeight f

lemma cost_int (hf : Repulsive f) (p : Split ι k) : Integrable (cost f p) (sample ι f) :=
  separate_int _ _ _ hf

lemma cost_amount (hf : Repulsive f) (p : Split ι k) :
    (∫ z, cost f p z ∂sample ι f) = amount f p := separate_integral _ _ _ hf

lemma amount_nonneg (hf : Repulsive f) (p : Split ι k) : 0 ≤ amount f p :=
  mul_nonneg (p.2.1.integral_range hf).1 (p.2.2.integral_range hf).1

lemma piece_total (hf : Repulsive f) (hn : Fintype.card ι = n) (U : Labels ι k) :
    ∑ p : Pieces U.val, amount f (⟨U,p⟩ : Split ι k) =
      (k.factorial * rooted f k) * ((n-k).factorial * rooted f (n-k)) := by
  rw [Fintype.sum_prod_type]
  have ha := Tree.sum_integral hf (Branch U.val)
  have hb := Tree.sum_integral hf (Trunk U.val)
  rw [branch_card U] at ha
  rw [trunk_card U hn] at hb
  rw [←ha,←hb,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  rfl

/-- The binomial multiplicity cancels the two factorials of the pieces. -/
lemma split_total (hf : Repulsive f) (hn : Fintype.card ι = n) (hk : k ≤ n) :
    ∑ p : Split ι k, amount f p = n.factorial * (rooted f k * rooted f (n-k)) := by
  rw [Fintype.sum_sigma,sum_congr rfl (fun U _ => piece_total hf hn U),
    sum_const,card_univ,nsmul_eq_mul,labels_count hn]
  have h : (n.choose k:ℝ)*k.factorial*(n-k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  rw [←h]
  ring

lemma marked_total (hf : Repulsive f) (hn : Fintype.card ι = n) (hk : k ≤ n) :
    ∑ m : Marked ι k, amount f m.1 =
      n.factorial * (((n:ℝ)-k+1) * rooted f k * rooted f (n-k)) := by
  have h (p : Split ι k) : ∑ _r : Option (Trunk p.1.val), amount f p =
      ((n:ℝ)-k+1) * amount f p := by
    rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_option,trunk_card p.1 hn,
      Nat.cast_add,Nat.cast_one,Nat.cast_sub hk]
  rw [Fintype.sum_sigma,sum_congr rfl (fun p _ => h p),←mul_sum,split_total hf hn hk]
  ring

lemma cuts_total (hf : Repulsive f) (hn : Fintype.card ι = n) :
    ∑ c : Cuts ι n, amount f c.2.1 =
      n.factorial * ∑ k ∈ splitSizes n, ((n:ℝ)-k+1) * rooted f k * rooted f (n-k) := by
  have h (k : ↥(splitSizes n)) : k.val ≤ n := by
    have h := (mem_Icc.mp k.property).2
    omega
  rw [Fintype.sum_sigma,sum_congr rfl (fun k _ => marked_total hf hn (h k)),
    ←mul_sum,←Finset.sum_coe_sort (splitSizes n) (fun k =>
      ((n:ℝ)-k+1) * rooted f k * rooted f (n-k))]

end
end MayerRatios.Graft
