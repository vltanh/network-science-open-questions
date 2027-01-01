module

public import ReceiverTest.IsolateProduct

@[expose] public section

namespace ReceiverTest.Isolate

open Finset Margins MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical

noncomputable section

variable {n : ℕ}

def independent (u v r t : Fin n → ℝ) :=
  (∑ i, u i * Real.log (r i)) + (∑ i, v i * Real.log (t i)) -
    off (fun i j => Real.log (1+r i*t j))

lemma independent_eq (u v r t : Fin n → ℝ) (M : ℝ) (hr : ∀ i, 0 ≤ r i) (ht : ∀ j, 0 ≤ t j) :
    likelihood u v M r t 1 = independent u v r t := by
  let g := fun i j => Real.log (1+r i*t j)
  have h (i j) :
      Real.log (1+r i*t j+r j*t i+1*(r i*t j)*(r j*t i)) = g i j + g j i := by
    have ha : 0 < 1+r i*t j := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (hr _) (ht _))
    have hb : 0 < 1+r j*t i := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (hr _) (ht _))
    unfold g
    rw [← Real.log_mul ha.ne' hb.ne']
    congr 1
    ring
  unfold likelihood independent
  simp only [h,Real.log_one,mul_zero,add_zero]
  rw [offAdd,reverse g]
  unfold g
  ring

lemma lower_log {u r δ : ℝ} (hu : 0 ≤ u) (h : 0 < u → 0 < r) (hd : 0 < δ) :
    u*Real.log r ≤ u*Real.log (r+δ) := by
  rcases hu.eq_or_lt with rfl|hp
  · simp
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (h hp) (by linarith)) hu

lemma independent_lower (A : Digraph n) (r t : Fin n → ℝ)
    (hr : available (out A) r) (ht : available (incoming A) t) :
    independent (out A) (incoming A) r t ≤ fullSup A := by
  let F := fun δ : ℝ => (∑ i, out A i * Real.log (r i)) +
    (∑ i, incoming A i * Real.log (t i)) -
      off (fun i j => Real.log (1+(r i+δ)*(t j+δ)))
  have hf : ContinuousAt F 0 := by
    unfold F off
    apply Tendsto.sub tendsto_const_nhds
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    by_cases he : i = j
    · simp only [he,ite_eq_left]
      exact tendsto_const_nhds
    simp only [ite_eq_right he]
    apply Tendsto.log
    · exact tendsto_const_nhds.add ((tendsto_const_nhds.add tendsto_id).mul
        (tendsto_const_nhds.add tendsto_id))
    simp only [add_zero]
    exact (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (hr i).1 (ht j).1)).ne'
  have h₀ : F 0 = independent (out A) (incoming A) r t := by simp [F,independent]
  rw [← h₀]
  refine le_of_tendsto (hf.continuousWithinAt (s := Set.Ioi 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hd : 0 < δ := hδ
  have hr' (i) : 0 < r i + δ := add_pos_of_nonneg_of_pos (hr i).1 hd
  have ht' (i) : 0 < t i + δ := add_pos_of_nonneg_of_pos (ht i).1 hd
  have hfit := full_bound A (fun i => Real.log (r i + δ))
    (fun j => Real.log (t j + δ)) 0
  unfold fitLog at hfit
  simp only [Real.exp_zero,Real.exp_log (hr' _),Real.exp_log (ht' _)] at hfit
  rw [independent_eq _ _ _ _ _ (fun i => (hr' i).le) (fun j => (ht' j).le)] at hfit
  refine le_trans ?_ hfit
  apply sub_le_sub _ le_rfl
  exact add_le_add (sum_le_sum fun i _ => lower_log (out_nonneg A i) (hr i).2 hd)
    (sum_le_sum fun i _ => lower_log (in_nonneg A i) (ht i).2 hd)

lemma Thin.full_lower {A : Digraph n} {η : ℝ} (h : Thin A η) :
    fullValue (out A) (incoming A) (arcCount A) + (1/2 - 73*η) ≤ fullSup A := by
  have ht : available (incoming A) h.full.s := fun i =>
    ⟨h.full.s_nonneg i,fun hi => div_pos hi h.pos⟩
  have h₁ := independent_lower A (out A) h.full.s (fun i => ⟨out_nonneg A i,id⟩) ht
  have h₂ := (compareFit h.full.u h.full.v 0 h.full.u h.full.s 1).1
  rw [zero_mul,add_zero,h.full.objective_eq,
    independent_eq _ _ _ _ _ h.full.un h.full.s_nonneg] at h₂
  exact (add_le_add le_rfl h.full_gap).trans (h₂.symm.trans_le h₁)

end

end ReceiverTest.Isolate
