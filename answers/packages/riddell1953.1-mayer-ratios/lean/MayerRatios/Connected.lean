module

public import MayerRatios.Bfs
public import MayerRatios.Transport
public import MayerRatios.Activity

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {ι : Type}

theorem pinned_meas (v : Option ι) : Measurable (fun x : ι → Space d => pinned x v) := by
  cases v with
  | none => exact measurable_const
  | some i => exact measurable_pi_apply i

/-- Each connected graph and their finite signed sum have finite absolute integral. -/
theorem connectedIntegrable (ι : Type) [Fintype ι] {f : Space d → ℝ} (hf : Repulsive f) :
    (∀ G ∈ connectedGraphs ι, Integrable (graphKernel f G) volume) ∧
      Integrable (connectedKernel ι f) volume := by
  have := prioritiesProbability ι
  obtain ⟨p,hp⟩ := (prioritiesInjective ι).exists
  have hi (G : SimpleGraph (Option ι)) (hG : G ∈ connectedGraphs ι) :
      Integrable (graphKernel f G) volume := by
    obtain ⟨t,ht,_⟩ := (penrosePartition hp G).1.mp (mem_filter.mp hG).2
    have hm : Measurable (graphKernel f G) := Finset.measurable_prod _ fun _ _ =>
      (hf.meas.comp ((pinned_meas _).sub (pinned_meas _))).neg
    refine (incrementsIntegrable hf t).mono' hm.aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact ht.abs_graphKernel_le hf x
  exact ⟨hi,integrable_finsetSum _ hi⟩

/-- The pinned integral of the connected graph kernel equals the signed tree sum. -/
theorem connectedIntegral (ι : Type) [Fintype ι] {f : Space d → ℝ} (hf : Repulsive f) :
    (∫ x, connectedKernel ι f x ∂volume) =
      (-mass f) ^ Fintype.card ι * ∑' t : Tree ι, t.integralWeight f := by
  have := prioritiesProbability ι
  have iden :
      (∫ z, connectedKernel ι f z.1 ∂volume.prod (priorities ι)) =
        ∫ z, (-1:ℝ)^Fintype.card ι * ∑ t : Tree ι, t.positioned f z
          ∂volume.prod (priorities ι) := by
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (prioritiesInjective ι)] with z hp
    exact (penroseIdentity hf.even hp z.1).trans (by rw [tsum_fintype])
  rw [integral_fun_fst,probReal_univ,one_smul,integral_const_mul,
    integral_finsetSum _ fun t _ => (positionedIntegral hf t).1] at iden
  simp_rw [(positionedIntegral hf _).2,← mul_sum] at iden
  rw [tsum_fintype,iden,← mul_assoc,← mul_pow,neg_one_mul]

/-- The signed connected graph definition equals the rooted tree definition at every order. -/
theorem graphMayer_eq_mayer {f : Space d → ℝ} (hf : Repulsive f) :
    graphMayer f = mayer f := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    rw [graphMayer,mayer,connectedIntegral _ hf,Fintype.card_fin,Nat.factorial_succ,rooted]
    push_cast
    rw [div_mul_eq_div_div,div_right_comm,← mul_div_assoc]

end
end MayerRatios
