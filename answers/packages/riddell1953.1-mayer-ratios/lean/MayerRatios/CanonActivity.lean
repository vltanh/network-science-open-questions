module

public import MayerRatios.CanonIntegral

@[expose] public section

namespace MayerRatios.Activity

open Canon Finset SimpleGraph Graft Test
open Filter MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {ι κ : Type} {f : Space d → ℝ} {v : Space d → ℝ} [Fintype ι]

def inside (v : Space d → ℝ) (x : ι → Space d) :=
  ∏ j, v (x j)

def gas (f : Space d → ℝ) (v : Space d → ℝ) (x : ι → Space d) :=
  inside v x * boltzmann f x

def cluster (f : Space d → ℝ) (v : Space d → ℝ) (x : Option ι → Space d) :=
  inside v x * connectedKernel ι f (fun j => x (some j) - x none)

def coefficient (f : Space d → ℝ) (v : Space d → ℝ) (n : ℕ) :=
  (∫ x : Fin n → Space d, gas f v x) / n.factorial

def connected (f : Space d → ℝ) (v : Space d → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (∫ x : Option (Fin n) → Space d, cluster f v x) / (n+1).factorial

lemma inside_int (ι : Type) [Fintype ι] (hv : Integrable v) :
    Integrable (inside (ι := ι) v) volume :=
  Integrable.fintype_prod (μ := fun _ : ι => volume) (f := fun _ => v) fun _ => hv

lemma gas_int (ι : Type) [Fintype ι] (hf : Repulsive f)
    (hv : Integrable v) :
    Integrable (gas (ι := ι) f v) volume := by
  have hm : Measurable (boltzmann (ι := ι) f) := Finset.measurable_prod _ fun _ _ =>
    measurable_const.sub (hf.meas.comp ((measurable_pi_apply _).sub (measurable_pi_apply _)))
  apply (inside_int ι hv).mul_bdd (c := 1) hm.aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (boltzmann_range hf x).1]
  exact (boltzmann_range hf x).2

lemma cluster_int (ι : Type) [Fintype ι] (hf : Repulsive f)
    (hv : Integrable v) :
    Integrable (cluster (ι := ι) f v) volume := by
  have he : cluster (ι := ι) f v =
      fun x => ∑ G ∈ connectedGraphs ι, inside v x * contribution f x G := by
    funext x
    simp only [translated,cluster,connectedKernel,mul_sum]
  rw [he]
  refine integrable_finsetSum _ fun G _ => ?_
  have hm : Measurable (fun x => contribution f x G) := Finset.measurable_prod _ fun e _ =>
    (hf.meas.comp ((measurable_pi_apply e.out.1).sub (measurable_pi_apply e.out.2))).neg
  apply (inside_int _ hv).mul_bdd (c := 1) hm.aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs,contribution,abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
  rw [pair,abs_neg,abs_of_nonneg (hf.nonneg _)]
  exact hf.le_one _

variable [Fintype κ]

lemma inside_equiv (e : ι ≃ κ) (x : ι → Space d) (y : κ → Space d)
    (he : ∀ i, y (e i) = x i) (v : Space d → ℝ) : inside v y = inside v x :=
  (Fintype.prod_equiv e _ _ fun i => by rw [he]).symm

lemma gas_equiv (e : ι ≃ κ) (x : ι → Space d) (y : κ → Space d)
    (he : ∀ i, y (e i) = x i) (hf : Repulsive f) (v : Space d → ℝ) : gas f v y = gas f v x := by
  rw [gas,gas,inside_equiv e x y he v,boltzmann_equiv e x y he hf]

lemma cluster_equiv (e : ι ≃ κ) (x : Option ι → Space d) (y : Option κ → Space d)
    (he : ∀ i, y (Equiv.optionCongr e i) = x i) (hf : Repulsive f) (v : Space d → ℝ) :
    cluster f v y = cluster f v x := by
  have hk := kernel_equiv e (fun j => x (some j) - x none) (fun j => y (some j) - y none)
    (fun j => by rw [show y (some (e j)) = x (some j) from he (some j),
      show y none = x none from he none]) hf (fun _ => 1)
  rw [constant,constant,Fintype.card_congr e] at hk
  rw [cluster,cluster,inside_equiv (Equiv.optionCongr e) x y he v,
    mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hk]

lemma gas_norm (ι : Type) [Fintype ι] (hf : Repulsive f) (v : Space d → ℝ) :
    let n := Fintype.card ι
    (∫ x : ι → Space d, gas f v x) = n.factorial * coefficient f v n := by
  intro n
  let e := Fintype.equivFin ι
  rw [relabel e _ (gas f v) (fun x y h => gas_equiv e x y h hf v),coefficient,
    mul_div_cancel₀ _ (by positivity)]

lemma cluster_norm (ι : Type) [Fintype ι] (hf : Repulsive f) (v : Space d → ℝ) :
    let n := Fintype.card ι
    (∫ x : Option ι → Space d, cluster f v x) = (n+1).factorial * connected f v (n+1) := by
  intro n
  let e := Fintype.equivFin ι
  rw [relabel (Equiv.optionCongr e) _ (cluster f v) (fun x y h => cluster_equiv e x y h hf v),
    connected,mul_div_cancel₀ _ (by positivity)]

end
end MayerRatios.Activity
