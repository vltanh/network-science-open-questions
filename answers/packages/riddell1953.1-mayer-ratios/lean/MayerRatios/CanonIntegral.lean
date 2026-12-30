module

public import MayerRatios.CanonGraph

@[expose] public section

namespace MayerRatios.Canon

open Finset SimpleGraph Graft Test
open Filter MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {ι κ : Type} {f : Space d → ℝ} {D : Set (Space d)} [Fintype ι]

def gas (f : Space d → ℝ) (D : Set (Space d)) (x : ι → Space d) :=
  inside D x * boltzmann f x

def cluster (f : Space d → ℝ) (D : Set (Space d)) (x : Option ι → Space d) :=
  inside D x * connectedKernel ι f (fun j => x (some j) - x none)

lemma inside_nonneg (D : Set (Space d)) (x : ι → Space d) : 0 ≤ inside D x := by
  refine prod_nonneg fun j _ => ?_
  by_cases hj : x j ∈ D <;> simp [hj]

lemma inside_int (ι : Type) [Fintype ι] (hD : MeasurableSet D) (hV : volume D ≠ ⊤) :
    Integrable (inside (ι := ι) D) volume := by
  have hi : Integrable (D.indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff hD).mpr (integrableOn_const hV)
  exact Integrable.fintype_prod (μ := fun _ : ι => volume) (f := fun _ => _) fun _ => hi

lemma inside_volume (ι : Type) [Fintype ι] (hD : MeasurableSet D) :
    (∫ x : ι → Space d, inside D x) = (volume.real D)^Fintype.card ι := by
  unfold inside
  erw [integral_fintype_prod_eq_prod (μ := fun _ : ι => (volume : Measure (Space d)))
    (fun _ => D.indicator (fun _ => (1:ℝ)))]
  simp [integral_indicator hD]

lemma boltzmann_range (hf : Repulsive f) (x : ι → Space d) :
    0 ≤ boltzmann f x ∧ boltzmann f x ≤ 1 := by
  exact ⟨prod_nonneg fun _ _ => sub_nonneg.mpr (hf.le_one _),prod_le_one₀
    (fun _ _ => sub_nonneg.mpr (hf.le_one _)) fun _ _ => sub_le_self _ (hf.nonneg _)⟩

lemma gas_int (ι : Type) [Fintype ι] (hf : Repulsive f)
    (hD : MeasurableSet D) (hV : volume D ≠ ⊤) :
    Integrable (gas (ι := ι) f D) volume := by
  have hm : Measurable (boltzmann (ι := ι) f) := Finset.measurable_prod _ fun _ _ =>
    measurable_const.sub (hf.meas.comp ((measurable_pi_apply _).sub (measurable_pi_apply _)))
  apply (inside_int ι hD hV).mul_bdd (c := 1) hm.aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (boltzmann_range hf x).1]
  exact (boltzmann_range hf x).2

lemma cluster_int (ι : Type) [Fintype ι] (hf : Repulsive f)
    (hD : MeasurableSet D) (hV : volume D ≠ ⊤) :
    Integrable (cluster (ι := ι) f D) volume := by
  have he : cluster (ι := ι) f D =
      fun x => ∑ G ∈ connectedGraphs ι, inside D x * contribution f x G := by
    funext x
    simp only [translated,cluster,connectedKernel,mul_sum]
  rw [he]
  refine integrable_finsetSum _ fun G _ => ?_
  have hm : Measurable (fun x => contribution f x G) := Finset.measurable_prod _ fun e _ =>
    (hf.meas.comp ((measurable_pi_apply e.out.1).sub (measurable_pi_apply e.out.2))).neg
  apply (inside_int _ hD hV).mul_bdd (c := 1) hm.aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs,contribution,abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
  rw [pair,abs_neg,abs_of_nonneg (hf.nonneg _)]
  exact hf.le_one _

lemma vacuum [IsEmpty ι] (f : Space d → ℝ) (x : ι → Space d) : boltzmann f x = 1 :=
  prod_eq_one fun e _ => isEmptyElim e.out.1

lemma gas_zero (f : Space d → ℝ) (hD : MeasurableSet D) : gasCoeff f D 0 = 1 := by
  simp only [gasCoeff,vacuum,mul_one,inside_volume _ hD,Fintype.card_fin,pow_zero,
    Nat.factorial_zero,Nat.cast_one,div_one]

lemma gas_range (hf : Repulsive f) (hD : MeasurableSet D) (hV : volume D ≠ ⊤) (n : ℕ) :
    0 ≤ gasCoeff f D n ∧ gasCoeff f D n ≤ (volume.real D)^n / n.factorial := by
  have hn (x : Fin n → Space d) : 0 ≤ gas f D x :=
    mul_nonneg (inside_nonneg D x) (boltzmann_range hf x).1
  have h := integral_mono (gas_int (Fin n) hf hD hV) (inside_int (Fin n) hD hV)
    (fun x => mul_le_of_le_one_right (inside_nonneg D x) (boltzmann_range hf x).2)
  rw [inside_volume _ hD,Fintype.card_fin] at h
  exact ⟨div_nonneg (integral_nonneg hn) (by positivity),div_le_div_of_nonneg_right h (by positivity)⟩

variable [Fintype κ]

lemma inside_equiv (e : ι ≃ κ) (x : ι → Space d) (y : κ → Space d)
    (he : ∀ i, y (e i) = x i) (D : Set (Space d)) : inside D y = inside D x :=
  (Fintype.prod_equiv e _ _ fun i => by rw [he]).symm

lemma gas_equiv (e : ι ≃ κ) (x : ι → Space d) (y : κ → Space d)
    (he : ∀ i, y (e i) = x i) (hf : Repulsive f) (D : Set (Space d)) : gas f D y = gas f D x := by
  rw [gas,gas,inside_equiv e x y he D,boltzmann_equiv e x y he hf]

lemma cluster_equiv (e : ι ≃ κ) (x : Option ι → Space d) (y : Option κ → Space d)
    (he : ∀ i, y (Equiv.optionCongr e i) = x i) (hf : Repulsive f) (D : Set (Space d)) :
    cluster f D y = cluster f D x := by
  have hk := kernel_equiv e (fun j => x (some j) - x none) (fun j => y (some j) - y none)
    (fun j => by rw [show y (some (e j)) = x (some j) from he (some j),
      show y none = x none from he none]) hf (fun _ => 1)
  rw [constant,constant,Fintype.card_congr e] at hk
  rw [cluster,cluster,inside_equiv (Equiv.optionCongr e) x y he D,
    mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hk]

lemma relabel (e : ι ≃ κ) (a : (ι → Space d) → ℝ) (b : (κ → Space d) → ℝ)
    (h : ∀ x y, (∀ i, y (e i) = x i) → b y = a x) :
    (∫ x, a x) = ∫ y, b y := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : κ => Space d) e
  have hp : MeasurePreserving E volume volume := volume_measurePreserving_piCongrLeft _ e
  rw [← hp.integral_comp E.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun x => (h x (E x) ?_).symm)
  exact fun i => Equiv.piCongrLeft_apply_apply (fun _ => Space d) e x i

lemma gas_norm (ι : Type) [Fintype ι] (hf : Repulsive f) (D : Set (Space d)) :
    let n := Fintype.card ι
    (∫ x : ι → Space d, gas f D x) = n.factorial * gasCoeff f D n := by
  intro n
  let e := Fintype.equivFin ι
  rw [relabel e _ (gas f D) (fun x y h => gas_equiv e x y h hf D),gasCoeff,
    mul_div_cancel₀ _ (by positivity)]
  rfl

lemma cluster_norm (ι : Type) [Fintype ι] (hf : Repulsive f) (D : Set (Space d)) :
    let n := Fintype.card ι
    (∫ x : Option ι → Space d, cluster f D x) = (n+1).factorial * clusterCoeff f D (n+1) := by
  intro n
  let e := Fintype.equivFin ι
  rw [relabel (Equiv.optionCongr e) _ (cluster f D) (fun x y h => cluster_equiv e x y h hf D),
    clusterCoeff,mul_div_cancel₀ _ (by positivity)]
  rfl

end
end MayerRatios.Canon
