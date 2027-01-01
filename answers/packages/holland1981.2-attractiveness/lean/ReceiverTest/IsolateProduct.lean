module

public import ReceiverTest.IsolateMargins

@[expose] public section

namespace ReceiverTest.Isolate

open Finset Margins MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical

noncomputable section

variable {n : ℕ}

namespace Plan

variable (P : Plan n)

def t (i : Fin n) := P.u i / P.T
def s (j : Fin n) := P.v j / P.T
def z (i j : Fin n) := P.u i * P.s j
def γ := Real.sqrt (3*P.η*P.T) / P.T

lemma t_nonneg (i) : 0 ≤ P.t i := div_nonneg (P.un i) P.pos.le
lemma s_nonneg (i) : 0 ≤ P.s i := div_nonneg (P.vn i) P.pos.le
lemma z_nonneg (i j) : 0 ≤ P.z i j := mul_nonneg (P.un i) (P.s_nonneg j)

lemma t_total : ∑ i, P.t i = 1 := by
  unfold t
  rw [← sum_div,P.su,div_self P.pos.ne']

lemma s_total : ∑ j, P.s j = 1 := by
  unfold s
  rw [← sum_div,P.sv,div_self P.pos.ne']

lemma z_total : (∑ i, ∑ j, P.z i j) = P.T := by
  simp only [z,← mul_sum,P.s_total,mul_one,P.su]

lemma diagonal_bound : (∑ i, P.z i i) ≤ P.η := by
  simp only [z,s,← mul_div_assoc,← sum_div]
  exact (div_le_iff₀ P.pos).mpr P.overlap

lemma diagonal_nonneg : 0 ≤ ∑ i, P.z i i := sum_nonneg fun i _ => P.z_nonneg i i

lemma γ_nonneg : 0 ≤ P.γ := div_nonneg (Real.sqrt_nonneg _) P.pos.le

lemma γ_sq : P.γ ^ 2 * P.T = 3*P.η := by
  have := P.ep
  have := P.pos
  rw [γ,div_pow,Real.sq_sqrt (by positivity)]
  field_simp

lemma γ_bound : P.γ ≤ 3*P.η := by
  have hm : 1 ≤ 3*P.η*P.T := by linarith [P.large]
  rw [γ,div_le_iff₀ P.pos]
  exact Real.sqrt_le_left (zero_le_one.trans hm) |>.mpr (by nlinarith)

lemma t_bound (i) : P.t i ≤ P.γ :=
  div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le (P.cu i)) P.pos.le

lemma s_bound (i) : P.s i ≤ P.γ :=
  div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le (P.cv i)) P.pos.le

lemma z_bound (i j) : P.z i j ≤ 3*P.η := by
  rw [z,s,← mul_div_assoc,div_le_iff₀ P.pos]
  nlinarith [P.cu i,P.cv j,sq_nonneg (P.u i-P.v j)]

def square := ∑ i, ∑ j, P.z i j ^ 2

lemma square_eq :
    P.square = (∑ i, P.u i ^ 2) * (∑ j, P.v j ^ 2) / P.T^2 := by
  simp only [square,z,s,mul_pow,div_pow,← mul_div_assoc,← sum_div,← mul_sum,← sum_mul]

lemma square_bound : P.square ≤ 1+3*P.η := by
  have hp := P.pos
  have he := P.ep
  rw [P.square_eq,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (1+P.η)*P.T * ((1+P.η)*P.T) :=
      mul_le_mul P.au P.av (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = (1+P.η)^2 * P.T^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [P.small]) (sq_nonneg _)

lemma cross_eq (i j) : P.z i j * P.z j i = P.z i i * P.z j j := by
  unfold z
  ring

lemma cross_sum : (∑ i, ∑ j, P.z i j * P.z j i) = (∑ i, P.z i i)^2 := by
  rw [pow_two,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => P.cross_eq i j

lemma cross_bound : (∑ i, ∑ j, P.z i j * P.z j i) ≤ P.η := by
  rw [P.cross_sum]
  exact (pow_le_pow_left₀ P.diagonal_nonneg P.diagonal_bound 2).trans
    (by nlinarith [P.ep,P.small])

lemma square_off : off (fun i j => P.z i j ^ 2) ≤ P.square := by
  unfold square
  rw [mainDiagonal]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

lemma diagonal_square : (∑ i, P.z i i ^ 2) ≤ P.η := by
  have h : (∑ i, P.z i i ^ 2) ≤ ∑ i, ∑ j, P.z i j * P.z j i := by
    apply sum_le_sum
    intro i _
    rw [pow_two]
    exact single_le_sum (f := fun j => P.z i j * P.z j i)
      (fun j _ => mul_nonneg (P.z_nonneg i j) (P.z_nonneg j i)) (mem_univ i)
  exact h.trans P.cross_bound

lemma square_two : P.square ≤ 2 := P.square_bound.trans (by linarith [P.small])

lemma objective_eq : objective P.u P.v P.u P.s = fullValue P.u P.v P.T := by
  have h (j) : P.v j * Real.log (P.s j) = f (P.v j) - P.v j * Real.log P.T :=
    weighted_log fun _ => P.pos.ne'
  unfold objective fullValue
  simp only [h,sum_sub_distrib,← sum_mul,P.sv,P.su,P.s_total,mul_one]
  unfold f
  ring

end Plan

namespace Thin

variable {A : Digraph n} {η : ℝ} (h : Thin A η)

lemma full_square : 1 ≤ h.full.square := by
  rw [Plan.square_eq]
  change 1 ≤ (∑ i, out A i^2)*(∑ i, incoming A i^2) / arcCount A ^ 2
  rw [le_div_iff₀ (pow_pos h.pos _),one_mul,pow_two]
  exact mul_le_mul (sq_out_lower A) (sq_in_lower A) h.pos.le (h.pos.le.trans (sq_out_lower A))

lemma sender_square : h.sender.square ≤ 2*η := by
  have hT := h.pos
  have he := h.ep
  rw [Plan.square_eq]
  change (∑ i, out A i^2)*(∑ _i : Fin n, (arcCount A/n)^2) / arcCount A^2 ≤ _
  rw [div_le_iff₀ (by positivity)]
  have hu : (∑ i, out A i^2) ≤ 2*arcCount A :=
    h.full.au.trans (mul_le_mul_of_nonneg_right (by show 1+η ≤ 2;linarith [h.small]) hT.le)
  exact (mul_le_mul hu h.uniform_sq (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq
    (by ring)

lemma full_gap : 1/2 - 73*η ≤ dyadGap h.full.z 1 := by
  have hδ : 3*η ≤ 1/2 := by linarith [h.small]
  have hgap := correction h.full.z 1 (3*η) zero_le_one le_rfl (by linarith [h.ep]) hδ
    (fun i j => ⟨h.full.z_nonneg i j,h.full.z_bound i j⟩)
  have hl : 1-η ≤ off (fun i j => h.full.z i j ^ 2) := by
    have h' := h.full_square
    unfold Plan.square at h'
    rw [mainDiagonal] at h'
    exact sub_le_iff_le_add.mpr (h'.trans (add_le_add le_rfl h.full.diagonal_square))
  have hu := h.full.square_off.trans h.full.square_two
  have he := mul_le_mul_of_nonneg_left hu h.ep.le
  linarith [(abs_le.mp hgap).1,h.full.diagonal_nonneg,h.ep]

end Thin

end

end ReceiverTest.Isolate
