module

public import MayerRatios.TestKernel
public import MayerRatios.Connected

@[expose] public section

namespace MayerRatios.Test

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {ι : Type} {f g : Space d → ℝ}

lemma factor_eq (g : Space d → ℝ) (x : ι → Space d) (i : ι) (v : Option ι) :
    rootFactor g x (Sym2.mk (some i) v) = if v = none then g (x i) else 1 := by
  unfold rootFactor
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk (some i) v)) with
    ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    generalize (Sym2.mk (some i) v).out = z at ha hb ⊢ <;>
    rcases z with ⟨a,b⟩ <;> dsimp at ha hb <;> subst a b <;> cases v <;> simp

variable [Fintype ι]

def atPositions (t : Tree ι) (f g : Space d → ℝ) (z : (ι → Space d) × (ι → ℝ)) :=
  (∏ i, f (t.increments z.1 i)) * t.tested f g (fun i => (t.increments z.1 i, z.2 i))

lemma mandatory_test (t : Tree ι) (x : ι → Space d) :
    (∏ e ∈ t.mandatory, rootFactor g x e) =
      ∏ i, if t.parent i = none then g (t.increments x i) else 1 := by
  rw [Tree.mandatory,prod_image t.parentBond_inj.injOn]
  refine prod_congr rfl fun i _ => ?_
  rw [factor_eq]
  cases hp : t.parent i <;> simp [Tree.increments,hp,pinned]

lemma optional_test (t : Tree ι) (x : ι → Space d) (p : ι → ℝ) :
    (∏ e ∈ t.optional p, (1 + edgeWeight f g x e)) =
      ∏ e ∈ t.optional p, (1 + bondFactor f x e) := by
  refine prod_congr rfl fun e he => ?_
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp he
  simp [edgeWeight,factor_eq]

lemma identity (hf : Repulsive f) (g : Space d → ℝ) (p : ι → ℝ) (hp : Function.Injective p)
    (x : ι → Space d) :
    kernel f g x = ∑ t : Tree ι, atPositions t f g (x,p) := by
  let w := fun G : SimpleGraph (Option ι) => ∏ e ∈ G.edgeFinset, edgeWeight f g x e
  have ic (t : Tree ι) :
      (∑ G ∈ (connectedGraphs ι).filter (t.inInterval p), w G) =
        (-1:ℝ)^Fintype.card ι * atPositions t f g (x,p) := by
    unfold w
    rw [t.interval_expansion p (edgeWeight f g x),optional_test,t.optional_product hf.even hp]
    simp only [edgeWeight,prod_mul_distrib,t.mandatory_product hf.even,mandatory_test,
      atPositions,Tree.tested]
    ring
  have h : (∑ G ∈ connectedGraphs ι, w G) =
      (-1:ℝ)^Fintype.card ι * ∑ t : Tree ι, atPositions t f g (x,p) := by
    rw [mul_sum]
    simp_rw [← ic,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun G hG => ?_
    obtain ⟨t,ht,hu⟩ := (penrosePartition hp G).1.mp (mem_filter.mp hG).2
    rw [sum_eq_single_of_mem t (mem_univ _),ite_eq_left ht]
    intro s _ hn
    exact ite_eq_right (fun hs => hn (hu s hs))
  change (-1:ℝ)^Fintype.card ι * (∑ G ∈ connectedGraphs ι, w G) = _
  rw [h,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]


lemma bounded (t : Tree ι) (hf : Repulsive f) (hg : Gate g) (z : ι → Tree.Draw d) :
    0 ≤ t.tested f g z ∧ t.tested f g z ≤ 1 := by
  have h (i : ι) :
      0 ≤ (if t.parent i = none then g (z i).1 else 1) ∧
      (if t.parent i = none then g (z i).1 else 1) ≤ 1 := by
    split
    · exact ⟨hg.nonneg _,hg.le_one _⟩
    norm_num
  exact Tree.unit_mul (t.weight_range hf z) ⟨prod_nonneg fun i _ => (h i).1,
    prod_le_one₀ (fun i _ => (h i).1) fun i _ => (h i).2⟩

lemma meas (t : Tree ι) (hf : Repulsive f) (hg : Gate g) : Measurable (t.tested f g) := by
  refine (t.weight_meas hf).mul (Finset.measurable_prod _ fun i _ => ?_)
  by_cases h : t.parent i = none
  · simp only [h,ite_true]
    exact hg.meas.comp (measurable_pi_apply i).fst
  simp [h]

lemma positioned (t : Tree ι) (hf : Repulsive f) (hg : Gate g) :
    Integrable (atPositions t f g) (volume.prod (priorities ι)) ∧
    (∫ z, atPositions t f g z ∂volume.prod (priorities ι)) =
      mass f ^ Fintype.card ι * t.testedMass f g :=
  transportTest hf t _ (meas t hf hg) (bounded t hf hg)

lemma kernel_integral (ι : Type) [Fintype ι] (hf : Repulsive f) (hg : Gate g) :
    Integrable (kernel (ι := ι) f g) volume ∧
    (∫ x : ι → Space d, kernel f g x) = mass f ^ Fintype.card ι * ∑ t : Tree ι, t.testedMass f g := by
  have := prioritiesProbability ι
  have he : (fun z : (ι → Space d) × (ι → ℝ) => kernel f g z.1) =ᵐ[volume.prod (priorities ι)]
      (fun z => ∑ t : Tree ι, atPositions t f g z) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (prioritiesInjective ι)] with z hp
    exact identity hf g z.2 hp z.1
  have hi := (integrable_finsetSum _ fun t _ => (positioned t hf hg).1).congr he.symm
  constructor
  · have ht := hi.integral_prod_left
    simpa only [integral_const,probReal_univ,one_smul] using ht
  have h := integral_congr_ae he
  rw [integral_fun_fst,probReal_univ,one_smul,
    integral_finsetSum _ fun t _ => (positioned t hf hg).1] at h
  simp_rw [(positioned _ hf hg).2,← mul_sum] at h
  exact h

lemma constant (f : Space d → ℝ) (x : ι → Space d) :
    kernel f (fun _ => 1) x =
      (-1:ℝ)^Fintype.card ι * connectedKernel ι f x := by
  have h (e : Sym2 (Option ι)) : rootFactor (fun _ => 1) x e = 1 := by
    unfold rootFactor; split <;> rfl
  simp only [kernel,connectedKernel,graphKernel,edgeWeight,h,mul_one]

lemma unit_gate : Gate (fun _ : Space d => (1:ℝ)) :=
  ⟨measurable_const,fun _ => zero_le_one,fun _ => le_rfl⟩

lemma half_gate (i : Fin d) : Gate (gateHalf i) := by
  refine ⟨?_,fun x => ?_,fun x => ?_⟩
  · exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i))
      measurable_const measurable_const
  · unfold gateHalf; split <;> norm_num
  unfold gateHalf; split <;> norm_num

lemma positive (hf : Repulsive f) (hg : Gate g) (x : ι → Space d) : 0 ≤ kernel f g x := by
  have := prioritiesProbability ι
  obtain ⟨p,hp⟩ := (prioritiesInjective ι).exists
  rw [identity hf g p hp]
  exact sum_nonneg fun t _ => mul_nonneg (prod_nonneg fun _ _ => hf.nonneg _) (bounded t hf hg _).1

lemma gated_one (f : Space d → ℝ) : gated f (fun _ => 1) = rooted f := by
  funext n
  simp [gated,rooted,Tree.testedMass,Tree.tested,Tree.integralWeight]

end
end MayerRatios.Test
