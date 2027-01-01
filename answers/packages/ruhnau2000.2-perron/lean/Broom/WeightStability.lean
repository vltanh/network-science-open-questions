module

public import Broom.Stability

@[expose] public section
open Finset
noncomputable section

namespace Broom

private def model (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x - 5/x
  | j+2 => x * model x (j+1) - model x j

private lemma modelHalf (j : ℕ) : model (5/2) j = (1/2)^j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [model]
  | one => norm_num [model]
  | more j a b =>
    rw [model,b,a,pow_succ,pow_succ]
    ring

private lemma modelContinuous (j : ℕ) : ContinuousAt (fun x => model x j) (5/2) := by
  induction j using Nat.twoStepInduction with
  | zero => exact continuousAt_const
  | one =>
    have h : ContinuousAt (fun x : ℝ => 5/x) (5/2) :=
      continuousAt_const.div continuousAt_id (by norm_num)
    exact continuousAt_id.fun_sub h
  | more j a b =>
    exact (continuousAt_id.fun_mul b).fun_sub a

private lemma sumContinuous (f : ℝ → ℕ → ℝ)
    (h : ∀ j, ContinuousAt (fun x => f x j) (5/2)) (k : ℕ) :
    ContinuousAt (fun x => ∑ j ∈ range k, f x j) (5/2) := by
  induction k with
  | zero => simp only [range_zero, sum_empty]; exact continuousAt_const
  | succ k ih =>
    simp only [sum_range_succ]
    exact ih.fun_add (h k)

private def discrepancy (R : ℕ) (x : ℝ) :=
  5 * |1/x - 2/5| + (∑ j ∈ range (R+1), |model x j - (1/2:ℝ)^j|) +
    (4 - 5/x - ∑ j ∈ range (R+1), model x j) + (1/2:ℝ)^R

private lemma discrepancyContinuous (R : ℕ) : ContinuousAt (discrepancy R) (5/2) := by
  have a : ContinuousAt (fun x : ℝ => 1/x) (5/2) :=
    continuousAt_const.div continuousAt_id (by norm_num)
  have b : ContinuousAt (fun x : ℝ => 5/x) (5/2) :=
    continuousAt_const.div continuousAt_id (by norm_num)
  have e : ContinuousAt (fun x : ℝ => 5 * |1/x - 2/5|) (5/2) :=
    continuousAt_const.fun_mul (a.fun_sub continuousAt_const).abs
  have t := sumContinuous (fun x j => |model x j - (1/2:ℝ)^j|)
    (fun j => ((modelContinuous j).fun_sub continuousAt_const).abs) (R+1)
  have s : ContinuousAt (fun x : ℝ => 4 - 5/x - ∑ j ∈ range (R+1), model x j) (5/2) :=
    (continuousAt_const.fun_sub b).fun_sub (sumContinuous _ modelContinuous _)
  exact ((e.fun_add t).fun_add s).fun_add continuousAt_const

private lemma discrepancyHalf (R : ℕ) : discrepancy R (5/2) = 2*(1/2)^R := by
  have s : ∑ j ∈ range (R+1), (1/2:ℝ)^j = 2 - (1/2)^R := by
    induction R with
    | zero => norm_num
    | succ R ih =>
      rw [sum_range_succ,ih,pow_succ]
      ring
  simp only [discrepancy,modelHalf,sub_self,abs_zero,sum_const_zero,s]
  norm_num
  ring

private lemma prefixWeights {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {o : V} {L : Finset V} {p : ℕ → V} {i : ℕ} {x : ℝ} {w : V → ℝ}
    (F : BroomPrefix G o L p i) (E : Peak G o x w) (hx : 0 < x) {j : ℕ}
    (hj : j ≤ i) : w (p j) = model x j := by
  induction j using Nat.twoStepInduction with
  | zero => rw [F.root,E.root,model]
  | one => exact F.firstWeight E hx
  | more j a b =>
    rw [model, ← a (by omega), ← b (by omega)]
    linarith only [F.recurrence E hj]

private lemma discrepancyIdentity {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {o : V} {L : Finset V} {p : ℕ → V} {R : ℕ} {x : ℝ} {w : V → ℝ}
    (F : BroomPrefix G o L p (R+1)) (E : Peak G o x w) (hx : 0 < x) :
    (∑ v ∈ L, |w v - 2/5|) + (∑ j ∈ range (R+1), |w (p j) - (1/2:ℝ)^j|) +
      (∑ v ∈ univ \ (L ∪ (range (R+1)).image p), w v) + (1/2:ℝ)^R =
        discrepancy R x + ((∑ v, w v) - 4) := by
  have a : ∑ v ∈ L, |w v - 2/5| = 5*|1/x - 2/5| := by
    rw [sum_congr rfl (fun v hv => show |w v - 2/5| = |1/x - 2/5| by
      rw [F.leafWeight E hx hv]),sum_const,nsmul_eq_mul,F.leaves,Nat.cast_ofNat]
  have b (j : ℕ) (h : j ∈ range (R+1)) := prefixWeights F E hx (mem_range.mp h).le
  have d := F.massFormula w (Nat.le_succ (R+1))
  rw [F.leafMass E hx, sum_congr rfl b] at d
  have h : (∑ j ∈ range (R+1), |w (p j) - (1/2:ℝ)^j|) =
      ∑ j ∈ range (R+1), |model x j - (1/2:ℝ)^j| := by
    apply sum_congr rfl
    intro j hj
    rw [b j hj]
  unfold prefixMass prefixRest at d
  rw [a,h,d,discrepancy]
  ring

/-- Local convergence to the broom with an infinite ray, including the mass
outside the prefix and the absolute errors in the weights. See `thm:stability`. -/
theorem peakStability (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (R N : ℕ) (δ : ℝ), k ≤ R ∧ 0 < δ ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (_C : G.Connected)
      (o : V) (x : ℝ) (w : V → ℝ) (_E : Peak G o x w)
      (_hn : N ≤ Fintype.card V) (_hS : ∑ v, w v ≤ 4 + δ),
      |x - 5/2| < ε ∧ ∃ L p, BroomPrefix G o L p (R+1) ∧
        (∑ v ∈ L, |w v - 2/5|) + (∑ j ∈ range (R+1), |w (p j) - (1/2:ℝ)^j|) +
        (∑ v ∈ univ \ (L ∪ (range (R+1)).image p), w v) + (1/2:ℝ)^R < ε := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  obtain ⟨m,hm⟩ := Filter.eventually_atTop.mp
    (t.eventually (gt_mem_nhds (show 0 < ε/8 by positivity)))
  let R := max k (max 1 m)
  have r : 1 ≤ R := by unfold R; omega
  have small : (1/2:ℝ)^R < ε/8 := hm R (by unfold R; omega)
  obtain ⟨η,hη,cont⟩ := Metric.continuousAt_iff.mp (discrepancyContinuous R)
    (ε/4) (by positivity)
  obtain ⟨N,δ,size,pos,H⟩ := prefixAlternative (R+1) (min ε η) (by positivity)
  refine ⟨R,N,min δ (ε/2),le_max_left _ _,by positivity,?_⟩
  intro V _ _ G _ C o x w E hn hS
  have h : ∑ v, w v ≤ 4 + δ := hS.trans (by gcongr; exact min_le_left _ _)
  have hs : ∑ v, w v ≤ 4 + ε/2 := hS.trans (by gcongr; exact min_le_right _ _)
  obtain ⟨hx,alt⟩ := H G C o x w E hn h
  obtain ⟨L,p,F⟩ : ∃ L p, BroomPrefix G o L p (R+1) := by
    rcases alt with ⟨_,L,p,F⟩|⟨L,p,i,hi,F⟩
    · exact ⟨L,p,F.cut (by omega) (by omega)⟩
    exact ⟨L,p,F.toBroomPrefix.cut (by omega) hi⟩
  obtain ⟨b,c⟩ := lt_min_iff.mp hx
  refine ⟨b,L,p,F,?_⟩
  have xp := (graphRootData G C o x w E (by omega)).pos
  have d := cont (x := x) (by rwa [Real.dist_eq])
  rw [Real.dist_eq,discrepancyHalf] at d
  rw [discrepancyIdentity F E xp]
  linarith only [hs,(abs_lt.mp d).2,small]

end Broom
