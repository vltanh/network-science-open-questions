module

public import MayerRatios.RegionPairs
public import MayerRatios.Physical

@[expose] public section

namespace MayerRatios.Region

open Finset Graft MeasureTheory
open scoped Classical
noncomputable section

variable {ι : Type} {d : ℕ} {f : Space d → ℝ} {D E : Set (Space d)} [Fintype ι]

def split (s : Finset ι) (d : ℕ) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => Space d) (fun j => j ∈ s)

lemma split_preserves (s : Finset ι) (d : ℕ) :
    MeasurePreserving (split s d) volume (volume.prod volume) := by
  have h := measurePreserving_piEquivPiSubtypeProd
    (fun _ : ι => (volume : Measure (Space d))) (fun j => j ∈ s)
  rw [Subsingleton.elim (Subtype.fintype (fun j => j ∈ s)) (Finset.Subtype.fintype s)] at h
  exact h

lemma assignment_integral (hf : Repulsive f) (hD : MeasurableSet D) (hE : MeasurableSet E)
    (hV : volume D ≠ ⊤) (hW : volume E ≠ ⊤) (s : Finset ι) :
    Integrable (assignment f D E s) volume ∧
    (∫ x, assignment f D E s x) = (∫ y : Branch s → Space d, Canon.gas f D y) *
      ∫ z : Trunk s → Space d, Canon.gas f E z := by
  have he := split_preserves s d
  refine ⟨he.integrable_comp_of_integrable
    ((Canon.gas_int _ hf hD hV).mul_prod (Canon.gas_int _ hf hE hW)),?_⟩
  have h := he.integral_comp (split s d).measurableEmbedding
    (fun p => Canon.gas f D p.1 * Canon.gas f E p.2)
  exact h.trans (integral_prod_mul _ _)

lemma assignment_class (hf : Repulsive f) (hD : MeasurableSet D) (hE : MeasurableSet E)
    (hV : volume D ≠ ⊤) (hW : volume E ≠ ⊤)
    (n k : ℕ) (hn : Fintype.card ι = n) (hk : k ≤ n) :
    (∑ s ∈ powersetCard k (univ : Finset ι), ∫ x, assignment f D E s x) =
      n.factorial * (gasCoeff f D k * gasCoeff f E (n-k)) := by
  have h (s : Finset ι) (hs : s ∈ powersetCard k univ) :
      (∫ x, assignment f D E s x) =
        (k.factorial * gasCoeff f D k) * ((n-k).factorial * gasCoeff f E (n-k)) := by
    have hl := branch_card (⟨s,hs⟩ : Labels ι k)
    have hr := trunk_card (⟨s,hs⟩ : Labels ι k) hn
    simp only at hl hr
    rw [(assignment_integral hf hD hE hV hW s).2,Canon.gas_norm _ hf D,Canon.gas_norm _ hf E,hl,hr]
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,card_powersetCard,card_univ,hn]
  have hc : (n.choose k:ℝ) * k.factorial * (n-k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  rw [← hc]
  ring

lemma coefficient (hf : Repulsive f) (hD : MeasurableSet D) (hE : MeasurableSet E)
    (hV : volume D ≠ ⊤) (hW : volume E ≠ ⊤) (n : ℕ) :
    gasCoeff f (D ∪ E) n ≤ convolution (gasCoeff f D) (gasCoeff f E) n := by
  have hi (s : Finset (Fin n)) (_ : s ∈ univ) := (assignment_integral hf hD hE hV hW s).1
  have h := integral_mono (Canon.gas_int (Fin n) hf (hD.union hE) (measure_union_ne_top hV hW))
    (integrable_finsetSum _ hi) (gas_le_sum hf D E)
  rw [Canon.gas_norm _ hf _,Fintype.card_fin,integral_finsetSum _ hi,← powerset_univ,
    sum_powerset,card_univ,Fintype.card_fin,sum_congr rfl (fun k hk =>
      assignment_class hf hD hE hV hW n k (Fintype.card_fin n)
        (Nat.le_of_lt_succ (mem_range.mp hk))),← mul_sum] at h
  exact le_of_mul_le_mul_left h (by positivity)

end
end MayerRatios.Region

namespace MayerRatios

open Finset MeasureTheory

/-- The grand partition function on a union is at most the product. -/
theorem domainUnion {d : ℕ} {f : Space d → ℝ} (hf : Repulsive f)
    {D E : Set (Space d)} (hD : MeasurableSet D) (hE : MeasurableSet E)
    (hV : volume D ≠ ⊤) (hW : volume E ≠ ⊤) (t : ℝ) :
    realPartition f (D ∪ E) t ≤ realPartition f D t * realPartition f E t := by
  have h₁ := Physical.partition_sum hf hD hV t
  have h₂ := Physical.partition_sum hf hE hW t
  have h := hasSum_sum_range_mul_of_summable_norm h₁.summable.norm h₂.summable.norm
  rw [h₁.tsum_eq,h₂.tsum_eq] at h
  refine hasSum_le (fun n => ?_)
    (Physical.partition_sum hf (hD.union hE) (measure_union_ne_top hV hW) t) h
  refine (mul_le_mul_of_nonneg_right (Region.coefficient hf hD hE hV hW n)
    (by positivity : 0 ≤ Real.exp t ^ n)).trans_eq ?_
  rw [convolution,sum_mul]
  refine sum_congr rfl fun k hk => ?_
  rw [mul_mul_mul_comm (gasCoeff f D k) (Real.exp t ^ k),← pow_add,
    Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]

end MayerRatios
