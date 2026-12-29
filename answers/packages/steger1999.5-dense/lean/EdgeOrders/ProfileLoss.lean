module

public import EdgeOrders.ProfilePath

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

open Filter Topology

namespace Window

variable {ι : Type} {l : Filter ι}

namespace Path

variable (P : Path l)

theorem clique_loss :
    Tendsto (fun i => cliqueLoss (P.n i) (P.d i) (P.m i) (P.q i)) l
      (𝓝 (1 + P.θ*P.c^2 + P.c^2/12)) := by
  have h₁ := (((P.Q_ratio.pow 2).mul (P.size_limit.div_atTop P.D_top)).const_mul 4)
  have h₂ := (P.Q_ratio.mul P.ratio_limit).const_mul 2
  have h₃ := P.ratio_limit.div_const 12
  have h₄ := (P.regular_ratio.mul
    (((tendsto_const_nhds (x:=(2:ℝ))).div_atTop P.D_top).add P.log_steps)).const_mul 200
  have h₅ := (P.regular_ratio.mul P.density_limit).const_mul 10
  have h := (((((tendsto_const_nhds (x:=(1:ℝ))).add h₁).add h₂).add h₃).add h₄).add h₅
  simp only [mul_zero, add_zero,show 2*(P.θ/2*P.c^2)=P.θ*P.c^2 by ring] at h
  refine h.congr' ?_
  filter_upwards [P.shape, P.N_top.eventually (eventually_gt_atTop 1)] with i hi hn'
  obtain ⟨hd,hn,hm,_⟩ := hi
  have h₀ := sub_pos.mpr hn'
  simp only [cliqueLoss]
  unfold D N Q E at *
  field_simp [h₀.ne']

theorem offset_log : Tendsto (fun i => 1 + Real.log (4*P.Q i/P.D i)) l
    (𝓝 (1 + Real.log (2*P.θ))) := by
  have h := P.Q_ratio.const_mul 4
  rw [show 4*(P.θ/2)=2*P.θ by ring] at h
  have ht := P.hθ
  refine ((h.log (by positivity)).const_add 1).congr' ?_
  exact Eventually.of_forall fun i => by simp only [mul_div_assoc]

theorem log_q_small : Tendsto (fun i => (1+Real.log (4*P.Q i))/P.D i) l (𝓝 0) := by
  have h := (P.offset_log.div_atTop P.D_top).add (log_small P.D_top)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [P.shape, P.Q_top.eventually (eventually_gt_atTop 0)] with i hi hq
  have hd := hi.1
  rw [Real.log_div (by positivity) hd.ne']
  ring

theorem boundary_loss : Tendsto (fun i => boundaryLoss (P.n i) (P.d i) (P.m i) (P.q i)
    (moment (P.j i) 2)) l (𝓝 0) := by
  have h₁ := (((P.x_limit.limit.const_mul 2).const_add 1).mul P.log_q_small).mul
    (((((tendsto_const_nhds (x:=(1:ℝ))).div_atTop
      ((tendsto_const_nhds (x:=(4:ℝ))).pos_mul_atTop (by norm_num) P.Q_top)).const_add 1)).mul
      P.ratio_limit)
  have h₂ := ((((P.Q_ratio.pow 2).const_mul 80).add
    ((P.S_limit.limit.add (P.Q_ratio.const_mul 2)).const_mul 4)).mul P.size_limit).mul
      (((tendsto_const_nhds (x:=(1:ℝ))).div_atTop P.D_top).add P.log_steps)
  have h := h₁.add h₂
  simp only [mul_zero,zero_mul,add_zero] at h
  refine h.congr' ?_
  filter_upwards [P.shape,P.Q_top.eventually (eventually_gt_atTop 0)] with i hi hq
  obtain ⟨hd,hn,hm,_⟩ := hi
  unfold boundaryLoss cliqueTilt x S
  unfold D N Q E at *
  field_simp

def coefficient (i : ι) : ℝ := (1+2*P.x i)*P.S i^2 / (4*P.H i*P.M i)

theorem coefficient_limit : LogLimit l P.D P.coefficient (P.z^2/(4*P.θ^2)) := by
  have h₁ := (LogLimit.const 1).add ((LogLimit.const 2).mul P.x_limit)
  have h₂ := h₁.mul (P.S_limit.mul P.S_limit)
  have h₃ := ((LogLimit.const 4).mul P.H_limit).mul P.M_limit
  have hθ := P.hθ
  have h := h₂.div h₃ (by positivity)
  rw [mul_zero,add_zero,one_mul,← sq, mul_assoc, ←sq] at h
  exact h.congr (Eventually.of_forall fun i => by simp [coefficient,sq])

theorem interaction_loss : Tendsto (fun i =>
    cliqueTilt (P.n i) (P.d i) (P.q i) *
      (moment (P.j i) 2^2/(2*margin (P.j i))) -
        P.z^2/(4*P.θ^2)*Real.log (P.D i)) l
    (𝓝 (P.z^2/(4*P.θ^2)*(1+Real.log (2*P.θ)))) := by
  have h := (P.coefficient_limit.limit.mul P.offset_log).add P.coefficient_limit.scaled
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [P.shape,P.Q_top.eventually (eventually_gt_atTop 0)] with i hi hq
  have hd := hi.1
  rw [Real.log_div (by positivity) hd.ne']
  have huge : 4*P.H i*P.M i = (4*P.Q i)*(2*margin (P.j i))/(P.D i)^2 := by
    unfold H M
    ring
  change P.coefficient i * _ + _ = _
  rw [coefficient, huge]
  simp only [S,x,cliqueTilt,div_eq_mul_inv, mul_inv_rev, inv_inv]
  unfold D Q N at *
  field_simp
  ring

theorem margin_loss : ∀ᶠ i in l, (moment (P.j i) 2 + moment (P.j i) 3) /
    (2*margin (P.j i)) ≤ (P.z+P.K)/(2*P.θ)+1 := by
  have hθ := P.hθ
  have h := (P.S_limit.limit.add_const P.K).div (P.M_limit.limit.const_mul 2) (by positivity)
  filter_upwards [P.moments,P.shape,P.M_limit.limit.eventually_const_lt hθ,
    h.eventually_lt_const (lt_add_one _)] with i hm hs hi hu
  have hd := hs.1
  have hmg := (div_pos_iff_of_pos_right hd).mp hi
  calc
    _ ≤ (moment (P.j i) 2 + P.K*P.D i)/(2*margin (P.j i)) := by
      gcongr
      exact hm.2.2
    _ = (P.S i+P.K)/(2*P.M i) := by unfold S M; field_simp
    _ ≤ _ := hu.le

/-- Bounded remainder after taking out the leading interaction term. -/
def allowance : ℝ :=
  (1 + P.θ*P.c^2 + P.c^2/12) + P.z^2/(4*P.θ^2)*(1+Real.log (2*P.θ)) +
    (P.z+P.K)/(2*P.θ)+2

theorem total_loss : ∀ᶠ i in l,
    cliqueRate (P.m i) (P.q i) - P.z^2/(4*P.θ^2)*Real.log (P.D i) - P.allowance ≤
      profileRate (P.n i) (P.d i) (P.m i) (P.j i) := by
  have h := (P.clique_loss.add P.boundary_loss).add P.interaction_loss
  rw [add_zero] at h
  filter_upwards [P.margin_loss,h.eventually_lt_const (lt_add_one _)] with i hm hu
  simp only [profileRate,allowance,q] at *
  linarith

end Path

end Window

end EdgeOrders
