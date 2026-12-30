module

public import MayerRatios.Connected

@[expose] public section

namespace MayerRatios.Equal

open Finset Filter Topology MeasureTheory MayerRatios.Tree
open scoped Classical
noncomputable section

variable {d : ℕ} {ι : Type} {f g : Space d → ℝ}

/-- A tree for which the displacement of i is the desired pair difference. -/
private def link (i j : ι) (h : i ≠ j) : Tree ι where
  parent k := if k = i then some j else none
  depth k := if k = i then 2 else 1
  step k := by
    by_cases hk : k = i
    · simp [hk,h.symm]
    · simp [hk]

variable [Fintype ι]

private lemma eval_eq (he : f =ᵐ[volume] g) (i : ι) :
    ∀ᵐ x : ι → Space d, f (x i) = g (x i) :=
  (Measure.quasiMeasurePreserving_eval (fun _ : ι => (volume : Measure (Space d))) i).ae he

private lemma pair_eq (he : f =ᵐ[volume] g) (i j : ι) (h : i ≠ j) :
    ∀ᵐ x : ι → Space d, f (x i - x j) = g (x i - x j) := by
  have hp := (incrementsPreserve (link i j h) d).quasiMeasurePreserving.ae (eval_eq he i)
  simpa only [Tree.increments,link,ite_true,pinned,Option.elim_some] using hp

private lemma pinned_eq (hf : Repulsive f) (hg : Repulsive g) (he : f =ᵐ[volume] g) :
    ∀ᵐ x : ι → Space d, ∀ i j : Option ι, i ≠ j →
      f (pinned x i - pinned x j) = g (pinned x i - pinned x j) := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  by_cases h : i = j
  · exact .of_forall fun _ h' => (h' h).elim
  cases i with
  | none =>
    cases j with
    | none => exact (h rfl).elim
    | some j =>
      filter_upwards [eval_eq he j] with x hx
      simp [pinned,hf.even,hg.even,hx]
  | some i =>
    cases j with
    | none =>
      filter_upwards [eval_eq he i] with x hx
      simp [pinned,hx]
    | some j =>
      filter_upwards [pair_eq he i j (mt (congrArg some) h)] with x hx
      exact fun _ => hx

lemma connected_eq (hf : Repulsive f) (hg : Repulsive g) (he : f =ᵐ[volume] g) :
    connectedKernel ι f =ᵐ[volume] connectedKernel ι g := by
  filter_upwards [pinned_eq (ι := ι) hf hg he] with x hx
  refine sum_congr rfl fun G _ => prod_congr rfl fun e he' => ?_
  have hn : e.out.1 ≠ e.out.2 := by
    rw [Ne,← Sym2.mk_isDiag_iff,Sym2.mk_fst_out_snd_out]
    exact G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he')
  exact congrArg Neg.neg (hx _ _ hn)

end
end MayerRatios.Equal

namespace MayerRatios

open MeasureTheory

/-- Modifying the interaction on a null set preserves every normalized coefficient. -/
theorem rooted_congr {d : ℕ} {f g : Space d → ℝ} (hf : Repulsive f) (hg : Repulsive g)
    (he : f =ᵐ[volume] g) : rooted f = rooted g := by
  funext n
  have h : graphMayer f (n+1) = graphMayer g (n+1) := by
    rw [graphMayer,graphMayer,integral_congr_ae (Equal.connected_eq (ι := Fin n) hf hg he)]
  have hm : mass f = mass g := integral_congr_ae he
  have hp : 0 < mass g := hg.pos
  rw [graphMayer_eq_mayer hf,graphMayer_eq_mayer hg,mayer,mayer,hm,
    div_left_inj₀ (by positivity)] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr hp.ne')) h

end MayerRatios
