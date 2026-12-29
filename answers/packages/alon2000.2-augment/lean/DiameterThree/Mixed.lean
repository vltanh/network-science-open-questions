module

public import DiameterThree.Weights

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DiameterThree

open Matrix

variable {V : Type} [Fintype V]

def penalty (d : ℝ) := d^2/4 + 5*d + 3

private lemma local_charge (d x w t q : ℝ) (hd : 7 ≤ d) (hw : 0 ≤ w)
    (hx : w ≤ x) (hs : x+w ≤ 1) (hq : 0 ≤ q) (hqt : q ≤ t) (ht : t ≤ d) :
    (d+1)*((1-x)+w)*(d-t) ≤
      2*d*(1-x)*(d-t) + d*x*q + q*t - (d-1/4)*q + (2*d+(d-2)^2/8)*w := by
  have a : q * ((1-x-w)*(d-t)) ≤ (d-1)*((1-x-w)*(d-t)) + q/4 := by
    by_cases h : q ≤ d-1
    · have := mul_le_mul_of_nonneg_right h
        (mul_nonneg (show 0 ≤ 1-x-w by linarith) (sub_nonneg.mpr ht))
      linarith
    have c : (1-x-w)*(d-t) ≤ 1 := by nlinarith
    nlinarith
  have b : d + w*(2*t-d) ≤ (1-x-w)*(d-t) + d*x + t := by nlinarith
  have c : -(2*d+(d-2)^2/8) ≤ q*(2*t-d) - 2*(d-t) := by
    nlinarith [sq_nonneg (4*q-(d-2))]
  linarith only [a,mul_le_mul_of_nonneg_left b hq,mul_le_mul_of_nonneg_left c hw]

variable {A : Kernel V} {d : ℝ}

lemma Flat.charged (h : Flat A d) (hd : 7 ≤ d) (H : SimpleGraph V) :
    (d+1)*(incident H ⬝ᵥ A *ᵥ wt H) ≤
      2*d*(wt H ⬝ᵥ A *ᵥ (1-wt H)) + d*(theta H ⬝ᵥ A *ᵥ wt H) +
      theta H ⬝ᵥ A *ᵥ A *ᵥ (1-wt H) -
      (d-1/4)*(d * DiameterThree.total (leafMass H)) + (2*d+(d-2)^2/8)*DiameterThree.total (leafMass H) := by
  have hq : 0 ≤ theta H := fun i => (theta_range H i).1
  have hy : theta H ≤ 1-wt H := fun i => (theta_range H i).2.1
  have e : d * DiameterThree.total (leafMass H) = DiameterThree.total (A *ᵥ theta H) := by
    rw [h.total,theta_total]
  rw [e,exchange h.sym (wt H),flipDot h.sym (theta H), flipDot h.sym (theta H)]
  simp only [dotProduct, DiameterThree.total,mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have z := congrFun (congrArg (fun v => A *ᵥ v)
    (show (1-wt H)+wt H = 1 by exact sub_add_cancel _ _)) i
  simp only [mulVec_add,Pi.add_apply,h.row,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] at z
  have a := (h.pos.pos (wtpos H)) i
  have b := (h.pos.pos hq) i
  have c := h.pos.mono hy i
  have ⟨g,k⟩ := leaf_range H i
  have e' : wt H i = 1 - incident H i + leafMass H i := rfl
  have p : incident H i ≤ 1 := by unfold incident; split <;> norm_num
  rw [show incident H i = 1-wt H i + leafMass H i by linarith,
      show (A *ᵥ wt H) i = d - (A *ᵥ (1-wt H)) i by linarith]
  simp only [Pi.sub_apply, Pi.one_apply,Pi.zero_apply] at a ⊢
  linarith only [local_charge d (wt H i) (leafMass H i) _ _ hd g
    (by linarith) (by linarith) b c (by linarith)]


lemma Flat.cap (h : Flat A d) (H : SimpleGraph V) :
    A *ᵥ wt H + theta H ≤ (d+1) • (1 : V → ℝ) := by
  intro i
  have z := h.pos.mono (wtone H) i
  rw [h.row] at z
  simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] at z ⊢
  linarith [(theta_range H i).2.1, (weights H i).1]

private lemma expansion (h : Flat A d) (H : SimpleGraph V) :
    wt H ⬝ᵥ mixed A (edge H) *ᵥ wt H =
    wt H ⬝ᵥ theta H + theta H ⬝ᵥ theta H + 2*(theta H ⬝ᵥ A *ᵥ wt H) +
    2*(theta H ⬝ᵥ A *ᵥ A *ᵥ wt H) + theta H ⬝ᵥ A *ᵥ theta H +
    (A *ᵥ wt H + theta H) ⬝ᵥ edge H *ᵥ (A *ᵥ wt H + theta H) := by
  have a (x y : V → ℝ) : x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := exchange h.sym x y
  have b (x y : V → ℝ) : x ⬝ᵥ A *ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ A *ᵥ x := by
    rw [flipDot h.sym,flipDot h.sym y,dotProduct_comm]
  simp only [mixed,beginH,theta, ← mulVec_mulVec,add_mulVec,mulVec_add,dotProduct_add,
    add_dotProduct, ← flipDot h.sym,← flipDot (edge_sym H)]
  rw [a (wt H) (edge H *ᵥ wt H), b (wt H) (edge H *ᵥ wt H),
      ← flipDot (edge_sym H),← flipDot (edge_sym H)]
  ring

lemma Flat.mix_bound (h : Flat A d) (hd : 7 ≤ d) (H : SimpleGraph V) :
    wt H ⬝ᵥ mixed A (edge H) *ᵥ wt H ≤
    4*d*(wt H ⬝ᵥ A *ᵥ (1-wt H)) + penalty d * DiameterThree.total (leafMass H) +
    2*(d+1)^2 * slack H := by
  let c := A *ᵥ wt H + theta H
  have z : 0 ≤ c := fun i => add_nonneg (h.pos.pos (wtpos H) i) (theta_range H i).1
  have u := traffic_real H c z (d+1) (by linarith) (h.cap H)
  unfold c at u
  rw [dotProduct_add,dotProduct_add] at u
  have l : incident H ⬝ᵥ theta H ≤ DiameterThree.total (leafMass H) := by
    rw [← theta_total, ← onesDot]
    exact dotLE' (fun i => (theta_range H i).1) (by
      intro i; simp only [incident,Pi.one_apply]; split <;> norm_num)
  have r := h.charged hd H
  have k : theta H ⬝ᵥ A *ᵥ A *ᵥ (1-wt H) =
      d^2 * DiameterThree.total (leafMass H) - theta H ⬝ᵥ A *ᵥ A *ᵥ wt H := by
    rw [mulVec_sub,h.row,mulVec_sub,mulVec_smul,h.row,dotProduct_sub,
      dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,dotOnes,theta_total]
    ring
  rw [k] at r
  rw [expansion h, penalty]
  linarith only [u, r, h.energy (theta H), (theta_cost H).1,
    mul_le_mul_of_nonneg_left (theta_cost H).2 (show 0 ≤ d by linarith),
    mul_le_mul_of_nonneg_left l (show 0 ≤ d+1 by linarith)]


lemma Flat.begin_bound (h : Flat A d) (hd : 7 ≤ d) (H : SimpleGraph V) :
    DiameterThree.total (beginH A (edge H) *ᵥ wt H) ≤ 3*(d+1)*(#H.edgeFinset : ℝ) := by
  have z := edge_budget H _ _ (h.cap H)
  simp only [beginH,add_mulVec, ← mulVec_mulVec,total_add,h.total]
  unfold theta at z
  have e : DiameterThree.total (edge H *ᵥ wt H) ≤ #H.edgeFinset :=
    (theta_total H).trans_le (mass_edges H)
  linarith only [z,e,mul_le_mul_of_nonneg_left e (show 0 ≤ d by linarith)]

lemma Flat.lower_residual (h : Flat A d) (H : SimpleGraph V) :
    let x := wt H
    let y := 1-x
    d^2*(DiameterThree.total x - DiameterThree.total (residual H A x) -
      DiameterThree.total (leafMass H)) - 2*d*(x ⬝ᵥ A *ᵥ y) - d*(x ⬝ᵥ y) ≤
      x ⬝ᵥ ball A d *ᵥ y := by
  let x := wt H
  let y := 1-x
  let z := residual H A x
  have a : 0 ≤ x := wtpos H
  have b : 0 ≤ y := fun i => sub_nonneg.mpr (wtone H i)
  have c : 0 ≤ z := residual_pos _ _ _
  have k : x ≤ A *ᵥ y + z + leafMass H := by
    intro i
    have p : 0 ≤ (A *ᵥ y) i := h.pos.pos b i
    simp only [Pi.add_apply]
    have t : x i = 1-incident H i + leafMass H i := rfl
    by_cases e : H.degree i = 0
    · have g : 1-(A *ᵥ y) i ≤ z i := by
        simp only [z,residual,e,ite_true]; exact le_max_left _ _
      have : incident H i = 0 := by simp [incident,e]
      linarith
    · have : incident H i = 1 := by simp [incident,e]
      have g : 0 ≤ z i := c i
      linarith
  have s := dotLE a (h.pos.mono (h.pos.mono k))
  rw [mulVec_add,mulVec_add,mulVec_add,mulVec_add,dotProduct_add,dotProduct_add] at s
  have cap (u : V → ℝ) (hu : 0 ≤ u) :
      x ⬝ᵥ A *ᵥ A *ᵥ u ≤ d^2 * DiameterThree.total u := by
    have j := dotLE' (h.pos.pos (h.pos.pos hu)) (wtone H)
    rw [onesDot,h.total,h.total] at j
    exact j.trans (by ring_nf;exact le_rfl)
  have w : x ⬝ᵥ A *ᵥ A *ᵥ y = d^2 * DiameterThree.total x - x ⬝ᵥ A *ᵥ A *ᵥ x := by
    unfold y
    rw [mulVec_sub,h.row,mulVec_sub,mulVec_smul,h.row,dotProduct_sub,
      dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,dotOnes]
    ring
  change d^2 * (DiameterThree.total x - DiameterThree.total z - DiameterThree.total (leafMass H)) -
    2*d*(x ⬝ᵥ A *ᵥ y) - d*(x ⬝ᵥ y) ≤ x ⬝ᵥ ball A d *ᵥ y
  simp only [ball, add_mulVec, sub_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
  linarith only [s,w,cap z c, cap (leafMass H) (fun i => (leaf_range H i).1),
    dotPos a b,dotPos a (h.pos.pos b)]

end DiameterThree
