module

public import MayerRatios.Block
public import MayerRatios.TestBlock
public import MayerRatios.GraftLabels

@[expose] public section

namespace MayerRatios.Test

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Graft

variable {d : ℕ} {f g : Space d → ℝ} {ι : Type}

def labels (s : Finset ι) : Option (Branch s) ⊕ Trunk s ≃ Option ι where
  toFun := Sum.elim (Option.map Subtype.val) (fun j => some j.val)
  invFun := fun
    | none => Sum.inl none
    | some j => if h : j ∈ s then Sum.inl (some ⟨j,h⟩) else Sum.inr ⟨j,h⟩
  left_inv := by
    rintro ((_ | ⟨j,hj⟩) | ⟨j,hj⟩) <;> simp [*]
  right_inv := by
    rintro (_|j)
    · rfl
    by_cases hj : j ∈ s <;> simp [hj]

variable [Fintype ι]

def partition (s : Finset ι) (d : ℕ) :=
  (MeasurableEquiv.sumPiEquivProdPi
    (fun _ : Option (Branch s) ⊕ Trunk s => Space d)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => Space d) (labels s))

lemma part_preserves (s : Finset ι) (d : ℕ) :
    MeasurePreserving (partition s d) (volume.prod volume) volume :=
  (volume_measurePreserving_piCongrLeft (fun _ => Space d) (labels s)).comp
    (measurePreserving_sumPiEquivProdPi_symm fun _ => volume)

def term (f g : Space d → ℝ) (s : Finset ι) (x : Option ι → Space d) :=
  block f g (first s x) * kernel f g (rest s x)

lemma term_as (f g : Space d → ℝ) (s : Finset ι) :
    term f g s ∘ partition s d =
      fun z => block f g z.1 * kernel f g z.2 := by
  funext z
  have h (j) := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Space d) (labels s)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ => Space d)).symm z) j
  have h₁ : first s (partition s d z) = z.1 := funext fun j => h (Sum.inl j)
  have h₂ : rest s (partition s d z) = z.2 := funext fun j => h (Sum.inr j)
  rw [Function.comp_apply,term,h₁,h₂]

lemma term_int (hf : Repulsive f) (hg : Gate g) (s : Finset ι) :
    Integrable (term f g s) volume ∧
    (∫ x, term f g s x) =
      (∫ y : Option (Branch s) → Space d, block f g y) *
        ∫ z : Trunk s → Space d, kernel f g z := by
  have he := part_preserves s d
  have hm := (partition s d).measurableEmbedding
  rw [← he.integrable_comp_emb hm,term_as,← he.integral_comp hm]
  refine ⟨(block_int _ hf hg).mul_prod (kernel_integral _ hf hg).1,?_⟩
  change (∫ z, (term f g s ∘ partition s d) z ∂volume.prod volume) = _
  rw [term_as,integral_prod_mul]

lemma norm_block (ι : Type) [Fintype ι] (hf : Repulsive f) (g : Space d → ℝ) :
    let n := Fintype.card ι
    (∫ y : Option ι → Space d, block f g y) = mass f ^ (n+1) * (n.factorial * rate f g n) := by
  intro n
  have hm : 0 < mass f := hf.pos
  rw [int_block_equiv (Fintype.equivFin ι) hf g,rate,← mul_assoc,
    mul_div_cancel₀ _ (by positivity)]


lemma sum_terms (hf : Repulsive f) (hg : Gate g) (n k : ℕ) (hn : Fintype.card ι = n) (hk : k ≤ n) :
    ∑ s ∈ powersetCard k (univ : Finset ι), (∫ x, term f g s x) =
      mass f ^ (n+1) * n.factorial * (rate f g k * gated f g (n-k)) := by
  have h (s : Finset ι) (hs : s ∈ powersetCard k univ) :
      (∫ x, term f g s x) =
        mass f ^ (k+1) * (k.factorial * rate f g k) *
        (mass f ^ (n-k) * ((n-k).factorial * gated f g (n-k))) := by
    have hl := branch_card (⟨s,hs⟩ : Labels ι k)
    have hr := trunk_card (⟨s,hs⟩ : Labels ι k) hn
    simp only at hl hr
    rw [(term_int hf hg s).2,norm_block _ hf g,norm_kernel _ hf hg,hl,hr]
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,card_powersetCard,card_univ,hn]
  have hc : (n.choose k:ℝ)*k.factorial*(n-k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hp : mass f ^ (n+1) = mass f ^ (k+1) * mass f ^ (n-k) := by
    rw [←pow_add,show k+1+(n-k)=n+1 by omega]
  rw [← hc,hp]
  ring

lemma rates (hf : Repulsive f) (hg : Gate g) :
    LogRates (gated f g) (rate f g) := by
  intro n
  have h : (∫ x : Option (Fin n) → Space d, kernel f g x) =
      ∑ s : Finset (Fin n), ∫ x, term f g s x := by
    rw [← integral_finsetSum _ (fun s _ => (term_int hf hg s).1)]
    exact integral_congr_ae (Eventually.of_forall (decomposition hf g))
  rw [norm_kernel _ hf hg,Fintype.card_option,Fintype.card_fin,← powerset_univ,
    sum_powerset,card_univ,Fintype.card_fin, sum_congr rfl (fun k hk =>
      sum_terms hf hg n k (Fintype.card_fin n) (Nat.le_of_lt_succ (mem_range.mp hk))),← mul_sum,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
  have hm : 0 < mass f := hf.pos
  apply mul_left_cancel₀ (show mass f ^ (n+1) * (n.factorial:ℝ) ≠ 0 by positivity)
  unfold convolution
  linarith only [h]

end
end MayerRatios.Test

namespace MayerRatios

open MeasureTheory Test

/-- Deleting the test particle compares the logarithmic derivatives for the two gates. -/
theorem gateRates {d : ℕ} {f : Space d → ℝ} (hf : Repulsive f) (i : Fin d) :
    ∃ L M : ℕ → ℝ, LogRates (rooted f) L ∧ LogRates (halfSeries f i) M ∧
      (∀ n, 0 ≤ M n) ∧ ∀ n, M n + rooted f n / 2 ≤ L n := by
  refine ⟨Test.rate f (fun _ => 1), Test.rate f (gateHalf i),?_,rates hf (half_gate i),
    rate_nonneg hf (half_gate i), rate_lower hf i⟩
  rw [← gated_one]
  exact rates hf unit_gate

end MayerRatios
