module

public import RankTilt.ScaleTail

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

open Filter Topology

variable {n d m k j q : ℕ} {s y b : ℝ}

namespace pointData

variable (h : pointData n d m k j s y b)

include h

theorem level_decay {t : ℕ} {α : ℝ} (ht : 2 ≤ t) (ha : 1/s^5 ≤ α) :
    levelCost m (2*d*(d+1)) t α ≤ Real.exp (-(128*s*t)) := by
  let D := 2*d*(d+1)
  let J := ⌈α*((t:ℝ)-1)⌉₊
  let K := pinFactor 200 m
  have hs := h.sp
  have ht' : 2 ≤ (t:ℝ) := by exact_mod_cast ht
  have hu : (t:ℝ) ≤ 2*s^5*J := by
    have hh : 1/s^5*((t:ℝ)-1) ≤ J :=
      (mul_le_mul_of_nonneg_right ha (by linarith)).trans (Nat.le_ceil _)
    rw [one_div,inv_mul_le_iff₀ (by positivity)] at hh
    linarith
  have hx : 256*s*t ≤ s^12*J := by
    have hh : 512*s^6 ≤ s^12 := by
      calc
        _ ≤ s*s^6 := mul_le_mul_of_nonneg_right (by linarith [h.large]) (by positivity)
        _ = s^7 := by ring
        _ ≤ _ := pow_le_pow_right₀ h.so (by decide)
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) J),
      mul_le_mul_of_nonneg_left hu hs.le]
  have hk : 0 ≤ K := h.pin_pos.le
  have h₂ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hk' : m*K ≤ Real.exp s := h.pin_le.trans_eq h.ratio.symm
  have ht₀ : (t:ℝ) ≤ Real.exp t := by linarith [Real.add_one_le_exp (t:ℝ)]
  have hv := h.pin_decay
  calc
    _ = t * (2:ℝ)^t * (m*K) * (D*K)^J := rfl
    _ ≤ Real.exp t * Real.exp 1 ^ t * Real.exp s * Real.exp (-(s^12)) ^ J := by
      have hp : D*K ≤ Real.exp (-(s^12)) := hv
      gcongr
    _ ≤ _ := by
      rw [←Real.exp_natCast_mul,←Real.exp_natCast_mul,←Real.exp_add,←Real.exp_add,
        ←Real.exp_add,Real.exp_le_exp]
      nlinarith [h.so]

theorem geometric (j : ℕ) (f : ℕ → ℝ)
    (hf : ∀ t ∈ Ioc 1 j, f t ≤ Real.exp (-s*t)) :
    ∑ t ∈ Ioc 1 j, f t ≤ 1/s := by
  have hs := h.sp
  have hy := h.yp
  have h₁ : (∑ t ∈ Ioc 1 j, (1/2:ℝ)^t) ≤ 2 := by
    have hb : Ioc 1 j ⊆ range (j+1) := by
      intro t ht
      rw [mem_range]
      exact (mem_Ioc.mp ht).2.trans_lt (Nat.lt_succ_self _)
    refine (sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => by positivity)).trans ?_
    linarith [geom_sum_mul (1/2:ℝ) (j+1),show 0 ≤ (1/2:ℝ)^(j+1) by positivity]
  have h₂ : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num
    linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ ∑ t ∈ Ioc 1 j, Real.exp (-s)*(1/2:ℝ)^t := by
      refine sum_le_sum fun t ht => (hf t ht).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (Real.exp_pos _).le h₂ t) (Real.exp_pos (-s)).le)
      rw [←Real.exp_mul_natCast,←Real.exp_add,Real.exp_le_exp]
      have ht' : 2 ≤ (t:ℝ) := by exact_mod_cast (mem_Ioc.mp ht).1
      nlinarith [h.large]
    _ = Real.exp (-s)*(∑ t ∈ Ioc 1 j, (1/2:ℝ)^t) := by rw [mul_sum]
    _ ≤ Real.exp (-s)*2 := mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le
    _ ≤ _ := by
      rw [Real.exp_neg,h.ratio]
      field_simp
      linarith [h.slow_power 1 (by decide)]

theorem visit_bound :
    visitCost m (2*d*(d+1)) (3*s) (1/s^5) ≤ 1+1/s := by
  apply add_le_add_right
  refine h.geometric m _ fun t ht => ?_
  have hu := h.level_decay (t:=t) (mem_Ioc.mp ht).1 (α:=1/s^5) le_rfl
  refine (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,Real.exp_le_exp]
  linarith [mul_nonneg h.sp.le (Nat.cast_nonneg (α:=ℝ) t)]

theorem short_small (hs : (d:ℝ)^2/n ≤ s) :
    shortCost m (2*d*(d+1)) k j (3*s) (1/s^5) ≤ (1+1/s)^2 := by
  have hp := h.sp
  have hs' := (h.fraction_small 5 (by decide)).2
  have hv := visitCost_one m (2*d*(d+1)) (3*s) (1/s^5)
  have hw := h.visit_bound
  have hn := h.small_width hs
  rw [shortCost,h.small_cut hs,Nat.cast_zero,mul_zero,Real.exp_zero,one_mul,sq]
  refine mul_le_mul ?_ ?_ (add_nonneg zero_le_one
    (sum_nonneg fun _ _ => by positivity)) (by positivity)
  · exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [show 0 ≤ 1/s by positivity]⟩
  refine add_le_add_right (h.geometric j _ (fun t ht => ?_)) _
  have hh := h.level_decay (t:=t) (mem_Ioc.mp ht).1 hs'
  have hb : Real.sqrt (levelCost m (2*d*(d+1)) t (1/2)) ≤ Real.exp (-(64*s*t)) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,hh.trans_eq ?_⟩
    rw [sq,←Real.exp_add]
    congr 1
    ring
  have ht' : (t:ℝ) ≤ b^2+1 :=
    (Nat.cast_le.mpr (mem_Ioc.mp ht).2).trans h.j2
  have hb' : 2*(t:ℝ) ≤ Real.exp (3*s) := by
    rw [show Real.exp (3*s) = y^3 by rw [←h.ratio,←Real.exp_natCast_mul]; norm_num]
    nlinarith [pow_le_pow_left₀ h.bp.le hn 2,h.ylarge,
      mul_le_mul_of_nonneg_right h.ylarge (sq_nonneg y)]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hb' t) hb (by positivity)
    (by positivity)).trans ?_
  rw [←Real.exp_mul_natCast,←Real.exp_add,Real.exp_le_exp]
  linarith [mul_nonneg h.sp.le (Nat.cast_nonneg (α:=ℝ) t)]

theorem short_large :
    shortCost m (2*d*(d+1)) k j (3*s) (1/s^5) ≤ Real.exp (3*s*k + b^6) := by
  have hp := h.sp
  have hs' := (h.fraction_small 5 (by decide)).2
  have hw := h.visit_bound
  have hr : Real.sqrt (visitCost m (2*d*(d+1)) (3*s) (1/s^5)) ≤ Real.exp 1 := by
    have hh : 1/s ≤ 1 := (div_le_one hp).mpr h.so
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,?_⟩
    nlinarith [Real.add_one_le_exp 1]
  have hf (t : ℕ) (ht : t ∈ Ioc 1 j) :
      (2*(t:ℝ))^t * Real.sqrt (levelCost m (2*d*(d+1)) t (1/2)) ≤ Real.exp (2*(j:ℝ)^2) := by
    have hi := h.level_decay (t:=t) (mem_Ioc.mp ht).1 hs'
    have hx : Real.exp (-(128*s*t)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      exact neg_nonpos.mpr (by positivity))
    have hb : Real.sqrt (levelCost m (2*d*(d+1)) t (1/2)) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one,by rw [one_pow]; exact hi.trans hx⟩
    refine (mul_le_of_le_one_right (by positivity) hb).trans ?_
    refine (pow_le_pow_left₀ (by positivity) (show 2*(t:ℝ) ≤ Real.exp (2*t) by
      linarith [Real.add_one_le_exp (2*t)]) t).trans ?_
    rw [←Real.exp_mul_natCast,Real.exp_le_exp]
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) t)
      (Nat.cast_le.mpr (mem_Ioc.mp ht).2) 2]
  have hu := sum_le_sum hf
  rw [sum_const,nsmul_eq_mul,Nat.card_Ioc] at hu
  have hv : 1+(↑(j-1):ℝ)*Real.exp (2*(j:ℝ)^2) ≤ Real.exp (j+2*(j:ℝ)^2) := by
    rw [Real.exp_add]
    have hc : (↑(j-1):ℝ) ≤ j := Nat.cast_le.mpr (Nat.sub_le _ _)
    have he : 1 ≤ Real.exp (2*(j:ℝ)^2) := Real.one_le_exp_iff.mpr (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right (hc.trans (by
      linarith [Real.add_one_le_exp (j:ℝ)] : (j:ℝ) ≤ Real.exp j-1)) (Real.exp_pos (2*(j:ℝ)^2)).le]
  have hz : 1+(j+2*(j:ℝ)^2) ≤ b^6 := by
    have hj : (j:ℝ) ≤ 2*b^2 := by nlinarith [h.j2,h.bo]
    have hh : 16*b^4 ≤ b^6 := by
      rw [show b^6=b^4*b^2 by ring]
      nlinarith [mul_le_mul_of_nonneg_left (show 16 ≤ b^2 by nlinarith [h.blarge])
        (show 0 ≤ b^4 by positivity)]
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) j) hj 2,
      pow_le_pow_right₀ h.bo (by decide : 2 ≤ 4),h.bo]
  unfold shortCost
  rw [Real.exp_add]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le)
    ((add_le_add_right hu _).trans hv) (add_nonneg zero_le_one
      (sum_nonneg fun _ _ => by positivity)) (by positivity)).trans ?_
  rw [mul_assoc,←Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz) (Real.exp_pos _).le

end pointData

/-- Short terminal tails for both the root and growing-degree regimes. -/
theorem shortScale {n d m k j : ℕ} {s y b : ℝ} (h : pointData n d m k j s y b) :
    let A := shortCost m (2*d*(d+1)) k j (3*s) (1/s^5)
    A ≤ Real.exp (3*s*k + b^6) ∧
      ((d:ℝ)^2/n ≤ s → k = 0 ∧ A ≤ (1+1/s)^2) := by
  exact ⟨h.short_large,fun hs => ⟨h.small_cut hs,h.short_small hs⟩⟩

end RankTilt
