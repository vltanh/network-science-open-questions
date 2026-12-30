module

public import MayerRatios.FrontDefs
public import MayerRatios.Canon
public import MayerRatios.ShoreScenePairs

@[expose] public section

namespace MayerRatios.Profile.Product

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Shore Graft
variable {d : ℕ} {ι κ : Type} [Fintype ι] {f v : Space d → ℝ}

/-- Signed contribution of the component containing the fixed site. -/
def component (f v : Space d → ℝ) (x : Space d) (Y : ι → Space d) :=
  connectedKernel ι f (fun i => Y i - x) * Activity.inside v Y

lemma component_int (ι : Type) [Fintype ι] (hf : Repulsive f) (hv : Gate v) (x : Space d) :
    Integrable (component (ι := ι) f v x) volume := by
  have hm : Measurable (Activity.inside (ι := ι) v) :=
    Finset.measurable_prod _ fun i _ => hv.meas.comp (measurable_pi_apply i)
  apply ((connectedIntegrable ι hf).2.comp_sub_right
    (fun _ => x)).mul_bdd (c := 1) hm.aestronglyMeasurable
  refine Eventually.of_forall fun Y => ?_
  rw [Activity.inside, norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ =>
    (Real.norm_of_nonneg (hv.nonneg _)).trans_le (hv.le_one _)

lemma component_equiv [Fintype κ] (e : ι ≃ κ) (hf : Repulsive f) (v : Space d → ℝ)
    (x : Space d) (Y : ι → Space d) (Z : κ → Space d) (h : ∀ i, Z (e i) = Y i) :
    component f v x Z = component f v x Y := by
  have hk := Test.kernel_equiv e (fun i => Y i - x) (fun i => Z i - x)
    (fun i => by rw [h]) hf (fun _ => 1)
  rw [Test.constant,Test.constant,Fintype.card_congr e] at hk
  rw [component,component,Activity.inside_equiv e Y Z h v,
    mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hk]

lemma component_norm (ι : Type) [Fintype ι] (hf : Repulsive f) (v : Space d → ℝ)
    (x : Space d) :
    let n := Fintype.card ι
    (∫ Y : ι → Space d, component f v x Y) =
      n.factorial * ((-1:ℝ)^n * Front.atRoot f v x n) := by
  intro n
  let e := Fintype.equivFin ι
  rw [Canon.relabel e _ (component f v x) (component_equiv e hf v x)]
  have he (Y : Fin n → Space d) : Front.pinnedK f x Y * ∏ i, v (Y i) =
      (-1:ℝ)^n * component f v x Y := mul_assoc _ _ _
  have hs : (-1:ℝ)^n * (-1:ℝ)^n = 1 := by rw [← mul_pow]; simp
  rw [Front.atRoot]
  simp_rw [he]
  rw [integral_const_mul,← mul_div_assoc,← mul_assoc,hs,one_mul,
    mul_div_cancel₀ _ (by positivity)]

def term (f v : Space d → ℝ) (x : Space d) (s : Finset ι) (Y : ι → Space d) :=
  component f v x (Y ∘ (Subtype.val : Branch s → ι)) *
    Activity.gas f v (Y ∘ (Subtype.val : Trunk s → ι))

lemma inside_split (v : Space d → ℝ) (s : Finset ι) (Y : ι → Space d) :
    Activity.inside v Y =
    Activity.inside v (Y ∘ (Subtype.val : Branch s → ι)) *
    Activity.inside v (Y ∘ (Subtype.val : Trunk s → ι)) := by
  let e : (Branch s ⊕ Trunk s) ≃ ι := Equiv.sumCompl (fun i => i ∈ s)
  have h : Activity.inside v Y = ∏ j, v (Y (e j)) :=
    (Fintype.prod_equiv e _ _ fun _ => rfl).symm
  rw [h,Fintype.prod_sum_type]
  rfl

lemma split (hf : Repulsive f) (v : Space d → ℝ) (x : Space d) (Y : ι → Space d) :
    Activity.gas f (blocked f v x) Y = ∑ s, term f v x s Y := by
  let Z : Option ι → Space d := fun i => i.elim x Y
  have he : Activity.gas f (blocked f v x) Y = Activity.inside v Y * boltzmann f Z := by
    rw [Process.boltzmann_option hf,Activity.gas,Activity.inside,Activity.inside]
    simp only [blocked,prod_mul_distrib,mul_assoc]
    rfl
  rw [he,Canon.decomposition hf,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [inside_split v s,term,component,Activity.gas]
  change _ * (connectedKernel (Branch s) f (fun i => Y i - x) *
    boltzmann f (Y ∘ (Subtype.val : Trunk s → ι))) = _
  simp only [Function.comp_apply]
  ring

end
end MayerRatios.Profile.Product
