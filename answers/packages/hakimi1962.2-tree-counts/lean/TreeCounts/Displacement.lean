module

public import TreeCounts.Main
public import TreeCounts.Order

@[expose] public section

open Finset Matrix
open scoped Classical

namespace TreeCounts

variable {V : Type*} [Fintype V] [DecidableEq V] {A B C G : Matrix V V ℝ} {p : V → ℝ} {d : V → ℕ}

omit [DecidableEq V] in
lemma lift_distance (D : Matrix V V ℝ) (hs : D.IsHermitian) (r : V × Bool → ℕ) :
    (∑ i, ∑ j, |(r i:ℝ)-r j| * liftFlow D i j) =
      ∑ i, ∑ j, |(r (i,true) : ℝ)-r (j,false)| * |D i j| := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,liftFlow,↓reduceIte,
    Bool.false_eq_true,mul_zero,sum_const_zero,add_zero,zero_add,sum_add_distrib]
  rw [sum_comm (f := fun i j => |(r (i,false) : ℝ)-r (j,true)| * max (-D i j) 0),
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [abs_sub_comm (r (j,false) : ℝ),show D j i = D i j from hs.apply i j,←mul_add]
  rcases le_total 0 (D i j) with h|h
  · simp [h,abs_of_nonneg h]
  simp [h,abs_of_nonpos h]

lemma optimal_order {h : V} (hp : ∀ i, 0 < p i) (ha : Maximizes p h A)
    (he : energy (deviation p A) ≤ 1/9) :
    ∃ r, OrderedOn (flux p A) (limit p A) univ r := by
  apply sink_order
  intro S hn
  by_contra! hs
  obtain ⟨G,hg⟩ := step_of_states hp ha.toFeasible ⟨S,hn,hs⟩
  exact (hg.improves hp ha.toFeasible he h).not_ge
    (ha.greatest _ (hg.feasible hp ha.toFeasible) (hg.whole ha.integral))

theorem displacement {h : V} (hc : Calibrated p d) (ha : Winner d h A)
    (ht : 72 * pairs V ≤ total p) :
    ∃ r : V × Bool → ℕ, Function.Injective r ∧ (∀ i, r i < 2 * Fintype.card V) ∧
      (∑ i, ∑ j, |(r (i,true) : ℝ)-r (j,false)| * |A i j - centre p i j|) ≤
        64 * Fintype.card V * pairs V := by
  have hm : Maximizes p h A :=
    ⟨(same_rows hc A).mp ha.toRealizes,ha.integral,
      fun Y hy => ha.greatest Y ((same_rows hc Y).mpr hy)⟩
  obtain ⟨Y,hy,hw,he⟩ := round_centre hc
  obtain ⟨hu,hv⟩ := small_error hc.pos hm hy hw he ht
  obtain ⟨r,hr⟩ := optimal_order hc.pos hm hv
  refine ⟨r,fun {i j} => hr.2.1 i (mem_univ _) j (mem_univ _),fun i => ?_,?_⟩
  · simpa [Fintype.card_prod,mul_comm] using hr.1 i (mem_univ _)
  have hb := budget (flux_conserved hm.toFeasible) (flux_nonneg _ _) (limit_nonneg hc.pos _) hr
  unfold flux at hb
  rw [lift_distance _ (ha.symm.sub (centre_feasible p).symm),Fintype.card_prod,
    Fintype.card_bool] at hb
  push_cast at hb
  apply hb.trans
  have hs := ((lift_sum (A-centre p) (cutoff_nn hc.pos A)).trans (cutoff_total A hu))
  unfold limit
  apply (mul_le_mul_of_nonneg_left hs (by positivity)).trans
  exact le_of_eq (by ring)

end TreeCounts
