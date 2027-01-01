module

public import ReceiverTest.CellBox

@[expose] public section

namespace ReceiverTest.Dense.Cell

open Finset Score
open scoped Classical

noncomputable section

def factor (c C : ℝ) := C + 3/c + 9/c^3
def cap (C : ℝ) := 1 + 6*C^2 + 9*C^5
def massCost (c C : ℝ) := factor c C * cap C

namespace Box

variable {c C q x y b u v : ℝ} (h : Box c C q x y b)

include h

lemma factor_pos : 0 < factor c C := by
  have := h.Cpos
  have := h.hc
  unfold factor
  positivity

lemma tilt_lower {s : ℝ} (hs : c*q ≤ s) (hu : |u| ≤ 1) :
    c*q/3 ≤ tilt s u := by
  calc
    _ = c*q*(1/3) := by ring
    _ ≤ s*Real.exp u := mul_le_mul hs (exp_lower_one hu) (by norm_num)
      ((mul_pos h.hc h.hq).le.trans hs)

lemma tilt_upper {s : ℝ} (hs : s ≤ C*q) (hu : |u| ≤ 1) :
    tilt s u ≤ 3*C^2 := by
  have hle : s ≤ C^2 :=
    hs.trans (by rw [pow_two];exact mul_le_mul_of_nonneg_left h.hqC h.Cpos.le)
  exact (mul_le_mul hle (exp_three hu) (Real.exp_pos _).le (sq_nonneg _)).trans_eq (by ring)

lemma denominator_bound (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    denom (tilt x u) (tilt y v) b ≤ cap C := by
  have hx := h.tilt_upper h.hx hu
  have hy := h.tilt_upper h.hy hv
  have htx : 0 ≤ tilt x u := (mul_pos h.xpos (Real.exp_pos _)).le
  have hty : 0 ≤ tilt y v := (mul_pos h.ypos (Real.exp_pos _)).le
  have hC := h.Cpos
  have hb := h.hb
  calc
    _ ≤ 1 + 3*C^2 + 3*C^2 + C*(3*C^2)*(3*C^2) := by unfold denom;gcongr
    _ = _ := by unfold cap;ring

lemma singleton_lower {s : ℝ} (hs : c*q ≤ s) (hu : |u| ≤ 1) :
    q ≤ factor c C * tilt s u := by
  have hc := h.hc
  have hC := h.Cpos
  have hq := h.hq
  have hf : 3/c ≤ factor c C := by
    unfold factor
    linarith [show 0 ≤ 9/c^3 by positivity]
  calc
    _ = 3/c * (c*q/3) := by field_simp
    _ ≤ _ := mul_le_mul hf (h.tilt_lower hs hu) (by positivity) h.factor_pos.le

lemma mutual_lower (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    q^2 ≤ factor c C * (b*tilt x u*tilt y v) := by
  have hc := h.hc
  have hC := h.Cpos
  have hq := h.hq
  have hf : 9/c^3 ≤ factor c C := by
    unfold factor
    linarith [show 0 ≤ 3/c by positivity]
  have hpos := h.bpos
  have hx := h.tilt_lower h.hcx hu
  have hy := h.tilt_lower h.hcy hv
  have hx' := h.hcb
  have hfac := h.factor_pos
  have htx : 0 ≤ tilt x u := (mul_pos h.xpos (Real.exp_pos _)).le
  calc
    _ = 9/c^3 * (c*(c*q/3)*(c*q/3)) := by field_simp;norm_num
    _ ≤ _ := by gcongr

lemma empty_lower : q ≤ factor c C * 1 := by
  have := h.hc
  unfold factor
  linarith [h.hqC,show 0 ≤ 3/c by positivity,show 0 ≤ 9/c^3 by positivity]

lemma mass_bound {L : ℝ} (hL : massCost c C ≤ L) (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (s : State) : (if s = (true,true) then q^2 else q) ≤
      L * dyadWeight (tilt x u) (tilt y v) b s.1 s.2 := by
  let t := if s = (true,true) then q^2 else q
  let k := if s.1 then (if s.2 then b*tilt x u*tilt y v else tilt x u)
    else if s.2 then tilt y v else 1
  let d := denom (tilt x u) (tilt y v) b
  have hpos : 0 < d := h.dtilt _ _
  have hK : t ≤ factor c C*k := by
    rcases s with ⟨_|_,_|_⟩
    · exact h.empty_lower
    · exact h.singleton_lower h.hcy hv
    · exact h.singleton_lower h.hcx hu
    exact h.mutual_lower hu hv
  have hk : 0 ≤ k := by
    by_contra! hneg
    have ht : 0 ≤ t := by unfold t;split <;> first | exact h.hq.le | exact sq_nonneg _
    exact (mul_neg_of_pos_of_neg h.factor_pos hneg).not_ge (ht.trans hK)
  have htop : factor c C * d ≤ L :=
    (mul_le_mul_of_nonneg_left (h.denominator_bound hu hv) h.factor_pos.le).trans hL
  change t ≤ L*(k/d)
  calc
    _ ≤ factor c C*k := hK
    _ = factor c C*d*(k/d) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right htop (div_nonneg hk hpos.le)

end Box

end

end ReceiverTest.Dense.Cell
