module

public import FactorObstructions.Radius
public import FactorObstructions.OptimalSlope

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

variable {d r b : ℝ} {z : E → ℝ}

lemma controlled_gain (hd : 4 ≤ d) (hg : G.Bridgeless) (hc : G.DegreeCap d)
    (hr : G.Radius d r) (ht : ∀ x, G.Feasible x → weight w x ≤ ∑ e ∈ M, w e) :
    G.Controlled (G.full d) w ((d * (∑ e ∈ M, w e) - 2 * ∑ e, w e) / r) := by
  intro z b hz hb
  rcases hb.1.eq_or_lt with he|hp
  · have hz' (e) : z e = 0 := by linarith [(hb.2 e).1,(hb.2 e).2]
    simp [he.symm,weight,hz']
  let y (e : E) := z e / b
  have hy : InBox y 1 := by
    refine ⟨zero_le_one,fun e => ⟨(le_div_iff₀ hp).mpr ?_,(div_le_iff₀ hp).mpr ?_⟩⟩
    · linarith [(hb.2 e).1]
    linarith [(hb.2 e).2]
  have hy' : G.Down (G.full d) y := by
    refine ⟨fun S a e hn hs => by simp [y,hz.1 S a e hn hs], fun v hv => ?_⟩
    unfold y
    simp only [div_eq_mul_inv,← sum_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (hz.2 _ hv) (inv_nonneg.mpr hp.le)
  have h₀ : 0 < d := by linarith
  have hl := mul_le_mul_of_nonneg_left (ht _ (hy.unit_feasible hy' hr hd hg hc)) h₀.le
  have he : d * weight w (fun e => (2 + r * y e) / d) =
      2 * (∑ e, w e) + r * (weight w z / b) := by
    conv => rhs; rhs; rhs; rw [div_eq_mul_inv,weight,sum_mul]
    simp only [weight,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [mul_left_comm,mul_div_cancel₀ _ h₀.ne']
    unfold y
    ring
  rw [he] at hl
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hr.pos).mpr
  have hh := mul_le_mul_of_nonneg_right hl hp.le
  rw [add_mul,mul_assoc r,div_mul_cancel₀ _ hp.ne'] at hh
  linarith

lemma packing_gain (gl : G.Loopless) (hd : 4 ≤ d) (hm : G.Packing M)
    (w : E → ℝ) (p : V → ℝ) (hp : ∀ v, 0 ≤ p v) :
    d * (∑ e ∈ M, w e) - 2 * (∑ e, w e) ≤ (d - 2) * G.distance d w p := by
  let z (e) := d * mark M e - 2
  have hb : InBox z (d-2) := by
    refine ⟨by linarith,fun e => ?_⟩
    by_cases he : e ∈ M <;> simp only [z,mark,he,↓reduceIte] <;> constructor <;> linarith
  have hz : G.Down (G.full d) z := by
    refine ⟨fun S a e hn hs => by simp [z,(hm.relax gl 3).paired _ _ _ hn hs], fun v hv => ?_⟩
    unfold z
    rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mem_full.mp hv]
    linarith [mul_le_mul_of_nonneg_left (hm.degree v) (show 0 ≤ d by linarith)]
  have hc : d * (∑ e ∈ M, w e) - 2 * (∑ e, w e) = weight w z := by
    rw [← mark_weight]
    simp only [weight,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun e _ => by unfold z; ring
  rw [hc,mul_comm (d-2)]
  exact distance_bound hp hz hb

/-- A maximum packing and prices controlling its gain over uniform
weight. Every nonnegative price vector gives the reverse estimate. -/
theorem stability (gl : G.Loopless) (hg : G.Bridgeless) (hc : G.DegreeCap d)
    (hd : 4 ≤ d) (hr : G.Radius d r) (w : E → ℝ) :
    ∃ M p, G.Packing M ∧ (∀ v, 0 ≤ p v) ∧
      r * G.distance d w p ≤ d * (∑ e ∈ M, w e) - 2 * (∑ e, w e) ∧
      (∀ N, G.Packing N → (∑ e ∈ N, w e) ≤ ∑ e ∈ M, w e) ∧
      ∀ q, (∀ v, 0 ≤ q v) →
        d * (∑ e ∈ M, w e) - 2 * (∑ e, w e) ≤ (d - 2) * G.distance d w q := by
  obtain ⟨M,hm,ht⟩ := packing_max gl w
  obtain ⟨p,hp,he⟩ := (controlled_gain hd hg hc hr ht).close (by linarith)
  refine ⟨M,p,hm,hp,?_,fun N hn => ?_,packing_gain gl hd hm w⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hr.pos).mp he
  simpa [mark_weight] using ht _ (hn.feasible gl)

end FactorObstructions.Graph
