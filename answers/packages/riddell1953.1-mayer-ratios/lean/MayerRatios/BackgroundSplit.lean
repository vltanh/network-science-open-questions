module

public import MayerRatios.BackgroundMass

@[expose] public section

namespace MayerRatios.Away

open Filter Topology MeasureTheory Finset
open Test Graft
open scoped Classical
noncomputable section

namespace Weighted

variable {d : ℕ} {f : Space d → ℝ} {ι : Type} [Fintype ι]

lemma background_split (f : Space d → ℝ) (b : Space d) (s : Finset ι)
    (x : Option ι → Space d) :
    background f b x = background f b (first s x) * background f b (rest s x) := by
  have h := Fintype.prod_equiv (labels s) (fun i => 1 - f (x (labels s i) + b))
    (fun j => 1 - f (x j + b)) (fun _ => rfl)
  rw [Fintype.prod_sum_type] at h
  exact h.symm

def piece (f : Space d → ℝ) (b : Space d) (s : Finset ι) (x : Option ι → Space d) :=
  pinnedBlock f b (first s x) * pinnedKernel f b (rest s x)

/-- The background factors split across the component containing the marked label. -/
lemma factor (hf : Repulsive f) (b : Space d) (x : Option ι → Space d) :
    pinnedKernel f b x = ∑ s : Finset ι, piece f b s x := by
  rw [pinnedKernel,decomposition hf,sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [background_split f b s,piece,pinnedKernel,pinnedBlock]
  ring

lemma piece_as (f : Space d → ℝ) (b : Space d) (s : Finset ι) :
    piece f b s ∘ Test.partition s d =
      fun z => pinnedBlock f b z.1 * pinnedKernel f b z.2 := by
  funext z
  have h (j) := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Space d) (labels s)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ => Space d)).symm z) j
  have h₁ : first s (Test.partition s d z) = z.1 := funext fun j => h (Sum.inl j)
  have h₂ : rest s (Test.partition s d z) = z.2 := funext fun j => h (Sum.inr j)
  rw [Function.comp_apply,piece,h₁,h₂]

lemma piece_integral (hf : Repulsive f) (b : Space d) (s : Finset ι) :
    Integrable (piece f b s) volume ∧
    (∫ x, piece f b s x) =
      (∫ y : Option (Branch s) → Space d, pinnedBlock f b y) *
        ∫ z : Trunk s → Space d, pinnedKernel f b z := by
  have he := part_preserves s d
  have hm := (Test.partition s d).measurableEmbedding
  rw [← he.integrable_comp_emb hm,piece_as,← he.integral_comp hm]
  refine ⟨(pinned_block_int _ hf b).mul_prod (pinned_kernel_int _ hf b),?_⟩
  change (∫ z, (piece f b s ∘ Test.partition s d) z ∂volume.prod volume) = _
  rw [piece_as,integral_prod_mul]

lemma sum_pieces (hf : Repulsive f) (b : Space d) (n k : ℕ) (hn : Fintype.card ι = n)
    (hk : k ≤ n) :
    ∑ s ∈ powersetCard k (univ : Finset ι), (∫ x, piece f b s x) =
      mass f ^ (n+1) * n.factorial * (escape f b k * avoid f b (n-k)) := by
  have h (s : Finset ι) (hs : s ∈ powersetCard k univ) :
      (∫ x, piece f b s x) =
        mass f ^ (k+1) * (k.factorial * escape f b k) *
        (mass f ^ (n-k) * ((n-k).factorial * avoid f b (n-k))) := by
    have hl := branch_card (⟨s,hs⟩ : Labels ι k)
    have hr := trunk_card (⟨s,hs⟩ : Labels ι k) hn
    simp only at hl hr
    rw [(piece_integral hf b s).2,norm_escape _ hf,norm_avoid _ hf,hl,hr]
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,card_powersetCard,card_univ,hn]
  have hc : (n.choose k:ℝ)*k.factorial*(n-k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hp : mass f ^ (n+1) = mass f ^ (k+1) * mass f ^ (n-k) := by
    rw [←pow_add,show k+1+(n-k)=n+1 by omega]
  rw [←hc,hp]
  ring

end Weighted

end
end MayerRatios.Away
