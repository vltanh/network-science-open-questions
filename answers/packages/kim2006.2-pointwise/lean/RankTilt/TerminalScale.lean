module

public import RankTilt.MoveScale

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

theorem qwidth (hq : j < q) : b ≤ (q:ℝ)/y := by
  rw [le_div_iff₀ h.yp]
  refine le_trans ?_ (h.b2.trans (Nat.cast_le.mpr hq.le))
  rw [sq]
  exact mul_le_mul_of_nonneg_left h.yb h.bp.le

theorem doblique (hq : q ∈ Ioc j (min (4*(2*d*(d+1))) m)) :
    2*(q:ℝ)/d ≤ 8*((q:ℝ)/y) := by
  obtain ⟨hq₀,hq₁⟩ := mem_Ioc.mp hq
  have ht : (q:ℝ) ≤ 4*(↑(2*d*(d+1)):ℝ) := by exact_mod_cast (le_min_iff.mp hq₁).1
  have he : y^2 ≤ (4*(d:ℝ))^2 := by
    have hh : b^2 ≤ (q:ℝ) := h.b2.trans (Nat.cast_le.mpr hq₀.le)
    linarith [h.Dsize,pow_le_pow_left₀ h.yp.le h.yb 2]
  have hh := (pow_le_pow_iff_left₀ h.yp.le (by positivity) (by decide : 2 ≠ 0)).mp he
  rw [←mul_div_assoc,div_le_div_iff₀ h.dpos h.yp]
  nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) q)]

theorem mainZ {z : ℝ} (hq : q ∈ Ioc j (min (4*(2*d*(d+1))) m))
    (hz : 0 < z) (hu : z ≤ (2*(q:ℝ)/d)*(2*(q:ℝ)/d+1)) :
    Real.log (series 0 z) ≤ 18*((q:ℝ)/y) := by
  have hx := ((seriesBounds z hz.le).2.trans (min_le_right _ _))
  have hv : Real.sqrt z ≤ 2*(q:ℝ)/d+1 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,hu.trans ?_⟩
    nlinarith [show 0 ≤ (2*(q:ℝ)/d) by positivity]
  linarith [h.doblique hq,h.qwidth (mem_Ioc.mp hq).1,h.bo]

theorem outerParam {z : ℝ} (hz : 0 < z) :
    0 < outerParameter n d z ∧ outerParameter n d z ≤ z ∧
    Real.log (z/outerParameter n d z) ≤ y := by
  have hn := h.npos
  have hd := h.dpos
  have hh : ((d:ℝ)/n)^4 ≤ 1 := pow_le_one₀ (by positivity) (by linarith [h.xhalf])
  refine ⟨mul_pos hz (by positivity),mul_le_of_le_one_right hz.le hh,?_⟩
  rw [outerParameter,Real.log_div hz.ne' (by positivity),Real.log_mul hz.ne' (by positivity),
    Real.log_pow,h.logX,Nat.cast_ofNat]
  linarith [h.yp]

theorem outsideZ {z : ℝ} (hz : 0 < z) (hu : z ≤ (2*(q:ℝ)/d)*(2*(q:ℝ)/d+1)) :
    n * Real.log (series 0 (outerParameter n d z)) ≤ 8*((q:ℝ)/y) := by
  let θ := 2*(q:ℝ)/d
  let x := (d:ℝ)/n
  let a := outerParameter n d z
  have hn := h.npos
  have hd := h.dpos
  have hp : 0 ≤ θ := by unfold θ; positivity
  have hx : 0 < x := div_pos hd hn
  have hh := (seriesBounds a (h.outerParam hz).1.le).2
  have hf : n*(4*θ*x^2) = 8*(q:ℝ)*x := by
    unfold θ x
    field_simp
    ring
  have hg : Real.log (series 0 a) ≤ 4*θ*x^2 := by
    by_cases ht : θ ≤ 1
    · have hb : z ≤ 4*θ := hu.trans (by nlinarith)
      have hw : x^4 ≤ x^2 := by
        rw [show x^4=(x^2)^2 by ring]
        exact pow_le_of_le_one (sq_nonneg _) (pow_le_one₀ hx.le
          (show x ≤ 1 by unfold x; linarith [h.xhalf])) (by decide)
      exact (hh.trans (min_le_left _ _)).trans (mul_le_mul hb hw (by positivity) (by positivity))
    have hb : z ≤ (2*θ)^2 := hu.trans (by nlinarith)
    refine (hh.trans (min_le_right _ _)).trans ?_
    have hv : Real.sqrt a ≤ 2*θ*x^2 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      rw [mul_pow]
      change z*x^4 ≤ _
      rw [←pow_mul]
      exact mul_le_mul_of_nonneg_right hb (by positivity)
    linarith
  have h₁ := mul_le_mul_of_nonneg_left hg hn.le
  rw [hf] at h₁
  refine h₁.trans ?_
  rw [←mul_div_assoc 8 (q:ℝ) y,le_div_iff₀ h.yp,mul_assoc (8*(q:ℝ))]
  exact mul_le_of_le_one_right (by positivity) (by simpa [x] using h.xpower 1 (by decide))

theorem spill_cost {z : ℝ} (hq : j < q) (hz : 0 < z) :
    (↑⌈2*(q:ℝ)*Real.exp (-(3*s))⌉₊:ℝ)*Real.log (z/outerParameter n d z) ≤
      3*((q:ℝ)/y) := by
  have hy := h.yp
  have hh := (h.outerParam hz).2.2
  have hx : Real.exp (-(3*s)) ≤ 1/y^2 := by
    have ht : Real.exp (3*s) = y^3 := by rw [←h.ratio,←Real.exp_natCast_mul]; norm_num
    rw [Real.exp_neg,ht,←one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h.yo (by decide : 2 ≤ 3))
  have hu := (Nat.ceil_lt_add_one
    (show 0 ≤ 2*(q:ℝ)*Real.exp (-(3*s)) by positivity)).le
  refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans ?_
  have hv := hu.trans (add_le_add_left (mul_le_mul_of_nonneg_left hx
    (show 0 ≤ 2*(q:ℝ) by positivity)) 1)
  refine (mul_le_mul_of_nonneg_right hv hy.le).trans ?_
  rw [add_mul,mul_assoc (2*(q:ℝ)),show 1/y^2*y=1/y by field_simp,
    mul_assoc 2 (q:ℝ),←mul_div_assoc (q:ℝ) 1 y,mul_one]
  linarith [h.yb,h.qwidth hq]

theorem log_time (hq : q ∈ Ioc j (min (4*(2*d*(d+1))) m)) :
    Real.log (2*q) ≤ 2*b := by
  obtain ⟨ht,hv⟩ := mem_Ioc.mp hq
  have hq₀ : 0 < (q:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt ht)
  have hu := (Real.log_le_log hq₀ (Nat.cast_le.mpr (le_min_iff.mp hv).2)).trans h.logm'
  rw [Real.log_mul (by norm_num) hq₀.ne']
  linarith [h.bo,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end pointData

/-- Uniform error from the generating function, spill and factorials. -/
theorem terminalLoss {n d m k j q : ℕ} {s y b z : ℝ} (h : pointData n d m k j s y b)
    (hq : q ∈ Ioc j (min (4*(2*d*(d+1))) m))
    (hz : 0 < z) (hu : z ≤ (2*(q:ℝ)/d)*(2*(q:ℝ)/d+1)) :
    let a := outerParameter n d z
    let r := ⌈2*(q:ℝ)*Real.exp (-(3*s))⌉₊
    0 < a ∧ a ≤ z ∧ 1 + 2*Real.log (2*q) + Real.log n + r*Real.log (z/a) +
      Real.log (series 0 z) + n*Real.log (series 0 a) ≤ 90*q/s := by
  obtain ⟨ha,haz,_⟩ := h.outerParam hz
  refine ⟨ha,haz,?_⟩
  have ht := (mem_Ioc.mp hq).1
  have hh : (q:ℝ)/y ≤ (q:ℝ)/s := div_le_div_of_nonneg_left (by positivity) h.sp h.sy
  rw [mul_div_assoc 90 (q:ℝ) s]
  linarith only [h.spill_cost ht hz,h.log_time hq,h.logN,h.bo,h.qwidth ht,
    h.mainZ hq hz hu,h.outsideZ hz hu,hh]

end RankTilt
