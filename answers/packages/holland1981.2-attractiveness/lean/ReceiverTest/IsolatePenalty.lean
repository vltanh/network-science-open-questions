module

public import ReceiverTest.IsolateProduct

@[expose] public section

namespace ReceiverTest.Isolate

open Finset Margins MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical

noncomputable section

variable {n : ℕ}

lemma factor_error {γ H : ℝ} (hg : 0 ≤ γ) (h : 1-2*γ ≤ H ∧ H ≤ 1+4*γ) :
    (H-1)^2 ≤ 16*γ^2 := by
  have he : |H-1| ≤ 4*γ := abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  simpa only [sq_abs,mul_pow,show (4:ℝ)^2 = 16 by norm_num] using
    pow_le_pow_left₀ (abs_nonneg _) he 2

lemma penalty_estimate {x y H K γ η : ℝ}
    (he : 0 < η) (hes : η ≤ 1/1000) (hg : 0 ≤ γ) (hge : γ ≤ 3*η)
    (hx : 0 ≤ x) (hx' : x ≤ 3*η) (hy : 0 ≤ y) (hy' : y ≤ 3*η)
    (hH : 1-2*γ ≤ H ∧ H ≤ 1+4*γ) (hK : 1-2*γ ≤ K ∧ K ≤ 1+4*γ) :
    penalty x y H K 0 ≤ 16*γ^2*(x+y) + (1/2+66*η)*(x+y)^2 := by
  let t := x*H + y*K
  have h₁ := mul_le_mul_of_nonneg_left (factor_error hg hH) hx
  have h₂ := mul_le_mul_of_nonneg_left (factor_error hg hK) hy
  have ht : 0 ≤ t := add_nonneg (mul_nonneg hx (by linarith [hH.1]))
    (mul_nonneg hy (by linarith [hK.1]))
  have ht' : t ≤ (1+12*η)*(x+y) := by
    unfold t
    linarith [mul_le_mul_of_nonneg_left (show H ≤ 1+12*η by linarith [hH.2]) hx,
      mul_le_mul_of_nonneg_left (show K ≤ 1+12*η by linarith [hK.2]) hy]
  have ht'' : t ≤ 2*(x+y) :=
    ht'.trans (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hx hy))
  have hs : t^2 ≤ (1+36*η)*(x+y)^2 := by
    refine (pow_le_pow_left₀ ht ht' 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hc : t^3 ≤ 48*η*(x+y)^2 := by
    have hu : t ≤ 12*η := by linarith
    have hn := mul_le_mul hu (pow_le_pow_left₀ ht ht'' 2) (sq_nonneg _) (by positivity)
    linarith
  simp only [penalty,zero_mul,add_zero]
  change x*(H-1)^2 + y*(K-1)^2 + t^2/2 + t^3 ≤ _
  linarith

lemma off_le_total {f g : Fin n → Fin n → ℝ} (h : ∀ i j, f i j ≤ g i j)
    (h₀ : ∀ i, 0 ≤ g i i) : off f ≤ ∑ i, ∑ j, g i j := by
  unfold off
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  split
  · subst j
    exact h₀ i
  exact h i j

lemma grid_scale (a : ℝ) (f : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, a*f i j) = a * ∑ i, ∑ j, f i j := by simp only [mul_sum]

lemma grid_add (f g : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, (f i j + g i j)) = (∑ i, ∑ j, f i j) + ∑ i, ∑ j, g i j := by
  simp only [sum_add_distrib]

namespace Plan

variable (P : Plan n)

def H := redistribute P.t P.s

lemma transport_info :
    (∀ i, (∑ j, if i = j then 0 else P.z i j * P.H i j) = P.u i) ∧
    (∀ j, (∑ i, if i = j then 0 else P.z i j * P.H i j) = P.v j) ∧
    (∀ i j, 1-2*P.γ ≤ P.H i j ∧ P.H i j ≤ 1+4*P.γ) := by
  obtain ⟨_,h₁,h₂,h₃⟩ := loopless P.T P.γ P.t P.s P.γ_nonneg
    (by linarith [P.γ_bound,P.small]) (fun i => ⟨P.t_nonneg i,P.t_bound i⟩)
    (fun i => ⟨P.s_nonneg i,P.s_bound i⟩) P.t_total P.s_total
  have ht (i) : P.T*P.t i = P.u i := mul_div_cancel₀ _ P.pos.ne'
  have hs (i) : P.T*P.s i = P.v i := mul_div_cancel₀ _ P.pos.ne'
  simp only [transport,ht,hs] at h₁ h₂
  exact ⟨h₁,h₂,h₃⟩

lemma H_range (i j) : 0 ≤ P.H i j ∧ P.H i j ≤ 2 := by
  obtain ⟨hl,hu⟩ := P.transport_info.2.2 i j
  constructor <;> linarith [P.γ_bound,P.small]

lemma adjusted_bound (i j) : P.z i j * P.H i j ≤ 6*P.η := by
  have h := mul_le_mul_of_nonneg_left (P.H_range i j).2 (P.z_nonneg i j)
  linarith [P.z_bound i j]

lemma total_pairs : (∑ i, ∑ j, (P.z i j + P.z j i)) = 2*P.T := by
  rw [grid_add,P.z_total,sum_comm (f := fun i j => P.z j i),P.z_total]
  ring

lemma pair_squares : (∑ i, ∑ j, (P.z i j + P.z j i)^2) ≤ 2*(P.square + P.η) := by
  have h : (∑ i, ∑ j, (P.z i j + P.z j i)^2) =
      ∑ i, ∑ j, ((P.z i j^2 + P.z j i^2) + 2*(P.z i j * P.z j i)) :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [h,grid_add,grid_add,grid_scale,sum_comm (f := fun i j => P.z j i^2)]
  unfold square
  linarith [P.cross_bound]

lemma total_penalty :
    off (fun i j => penalty (P.z i j) (P.z j i) (P.H i j) (P.H j i) 0) / 2 ≤
      P.square/2 + 181*P.η := by
  have he := P.ep
  have ht := P.transport_info.2.2
  have h : off (fun i j => penalty (P.z i j) (P.z j i) (P.H i j) (P.H j i) 0) ≤
      ∑ i, ∑ j, (16*P.γ^2*(P.z i j + P.z j i) + (1/2+66*P.η)*(P.z i j + P.z j i)^2) := by
    refine off_le_total (fun i j => penalty_estimate P.ep P.small P.γ_nonneg P.γ_bound
      (P.z_nonneg i j) (P.z_bound i j) (P.z_nonneg j i) (P.z_bound j i) (ht i j) (ht j i)) ?_
    intro i
    have := P.z_nonneg i i
    positivity
  rw [grid_add,grid_scale,grid_scale,P.total_pairs] at h
  have hp := mul_le_mul_of_nonneg_left P.pair_squares (show 0 ≤ 1/2+66*P.η by positivity)
  have hs := mul_le_mul_of_nonneg_left P.square_two P.ep.le
  have hc := mul_le_mul_of_nonneg_left (show P.η ≤ 1/132 by linarith [P.small]) P.ep.le
  linarith [P.γ_sq]

lemma likelihood_bound (r t : Fin n → ℝ) (a : ℝ)
    (hr : ∀ i, 0 < r i) (ht : ∀ i, 0 < t i) (ha : 0 < a) :
    likelihood P.u P.v 0 r t a ≤ fullValue P.u P.v P.T + P.square/2 + 182*P.η := by
  obtain ⟨hrow,hcol,_⟩ := P.transport_info
  have h := likelihoodUpper P.u P.v P.u P.s P.H 0 0 P.un P.s_nonneg
    (fun i j => (P.H_range i j).1) le_rfl r t a hr ht ha
    (by simp only;exact hrow) (by simp only;exact hcol)
    (by simp [off]) (fun i j _ => ?_) (by simp)
  · rw [P.objective_eq] at h
    refine h.trans ?_
    change _ + (∑ i, P.z i i) +
      off (fun i j => penalty (P.z i j) (P.z j i) (P.H i j) (P.H j i) 0) / 2 ≤ _
    linarith [P.diagonal_bound,P.total_penalty]
  · change P.z i j*P.H i j + P.z j i*P.H j i ≤ 1/2
    linarith [P.adjusted_bound i j,P.adjusted_bound j i,P.small]

end Plan

end

end ReceiverTest.Isolate
