module

public import MayerRatios.CanonIntegral

@[expose] public section

namespace MayerRatios.Canon

open Finset SimpleGraph Graft Test
open Filter MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {ι : Type} {f : Space d → ℝ} {D : Set (Space d)} [Fintype ι]

lemma inside_split (D : Set (Space d)) (s : Finset ι) (x : Option ι → Space d) :
    inside D x = inside D (first s x) * inside D (rest s x) := by
  let h := fun i => D.indicator (fun _ => (1:ℝ)) (x i)
  have he : inside D x = ∏ j, h (Test.labels s j) :=
    (Fintype.prod_equiv (Test.labels s) _ _ fun _ => rfl).symm
  rw [he,Fintype.prod_sum_type]
  rfl

def summand (f : Space d → ℝ) (D : Set (Space d)) (s : Finset ι)
    (x : Option ι → Space d) :=
  cluster f D (first s x) * gas f D (rest s x)

lemma split_gas (hf : Repulsive f) (D : Set (Space d)) (x : Option ι → Space d) :
    gas f D x = ∑ s : Finset ι, summand f D s x := by
  rw [gas,Canon.decomposition hf,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [inside_split D s,summand,cluster,gas]
  ring

lemma summand_as (f : Space d → ℝ) (D : Set (Space d)) (s : Finset ι) :
    summand f D s ∘ Test.partition s d =
      fun z => cluster f D z.1 * gas f D z.2 := by
  funext z
  have h (j) := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Space d) (Test.labels s)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ => Space d)).symm z) j
  have h₁ : first s (Test.partition s d z) = z.1 := funext fun j => h (Sum.inl j)
  have h₂ : rest s (Test.partition s d z) = z.2 := funext fun j => h (Sum.inr j)
  rw [Function.comp_apply,summand,h₁,h₂]

lemma summand_int (hf : Repulsive f) (hD : MeasurableSet D) (hV : volume D ≠ ⊤)
    (s : Finset ι) :
    Integrable (summand f D s) volume ∧
    (∫ x, summand f D s x) = (∫ y : Option (Branch s) → Space d, cluster f D y) *
      ∫ z : Trunk s → Space d, gas f D z := by
  have he := part_preserves s d
  have hm := (Test.partition s d).measurableEmbedding
  rw [← he.integrable_comp_emb hm,summand_as,← he.integral_comp hm]
  refine ⟨(cluster_int _ hf hD hV).mul_prod (gas_int _ hf hD hV),?_⟩
  change (∫ z, (summand f D s ∘ Test.partition s d) z ∂volume.prod volume) = _
  rw [summand_as,integral_prod_mul]

/-- The marked particle fixes one label in its connected component. -/
lemma summand_class (hf : Repulsive f) (hD : MeasurableSet D) (hV : volume D ≠ ⊤)
    (n k : ℕ) (hn : Fintype.card ι = n) (hk : k ≤ n) :
    ∑ s ∈ powersetCard k (univ : Finset ι), (∫ x, summand f D s x) =
      n.factorial * (((k+1:ℝ) * clusterCoeff f D (k+1)) * gasCoeff f D (n-k)) := by
  have h (s : Finset ι) (hs : s ∈ powersetCard k univ) :
      (∫ x, summand f D s x) =
        ((k+1).factorial * clusterCoeff f D (k+1)) *
        ((n-k).factorial * gasCoeff f D (n-k)) := by
    have hl := branch_card (⟨s,hs⟩ : Labels ι k)
    have hr := trunk_card (⟨s,hs⟩ : Labels ι k) hn
    simp only at hl hr
    rw [(summand_int hf hD hV s).2,cluster_norm _ hf D,gas_norm _ hf D,hl,hr]
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,card_powersetCard,card_univ,hn]
  have hc : (n.choose k:ℝ)*k.factorial*(n-k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,← hc]
  ring

lemma gas_logRates (hf : Repulsive f) (hD : MeasurableSet D) (hV : volume D ≠ ⊤) :
    LogRates (gasCoeff f D) (fun j => (j+1:ℝ)*clusterCoeff f D (j+1)) := by
  intro n
  have h : (∫ x : Option (Fin n) → Space d, gas f D x) =
      ∑ s : Finset (Fin n), ∫ x, summand f D s x := by
    rw [← integral_finsetSum _ (fun s _ => (summand_int hf hD hV s).1)]
    exact integral_congr_ae (Eventually.of_forall (split_gas hf D))
  rw [gas_norm _ hf D,Fintype.card_option,Fintype.card_fin,← powerset_univ,
    sum_powerset,card_univ,Fintype.card_fin,sum_congr rfl (fun k hk =>
      summand_class hf hD hV n k (Fintype.card_fin n) (Nat.le_of_lt_succ (mem_range.mp hk))),
    ← mul_sum,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
  apply mul_left_cancel₀ (show (n.factorial:ℝ) ≠ 0 by positivity)
  unfold convolution
  linarith only [h]

end
end MayerRatios.Canon

namespace MayerRatios

open MeasureTheory

/-- Group configurations by the component of a distinguished particle. -/
theorem volumeRecursion {d : ℕ} {f : Space d → ℝ} (hf : Repulsive f)
    {D : Set (Space d)} (hD : MeasurableSet D) (hV : volume D ≠ ⊤) :
    gasCoeff f D 0 = 1 ∧
    (∀ n : ℕ, 0 ≤ gasCoeff f D n ∧
      gasCoeff f D n ≤ (volume.real D)^n / n.factorial) ∧
    LogRates (gasCoeff f D) (fun j => (j+1:ℝ)*clusterCoeff f D (j+1)) :=
  ⟨Canon.gas_zero f hD,Canon.gas_range hf hD hV,Canon.gas_logRates hf hD hV⟩

end MayerRatios
