module

public import MatchingRatio.Cut
public import MatchingRatio.Gap

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] [Fintype V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

omit [Fintype V] in
theorem Model.freq_nn (h : Model G b K) (A E : Finset V) : 0 ≤ freq G b A E :=
  sum_nonneg fun _ m => h.wt_nn (state_ens (mem_filter.mp m).1)

theorem Model.low_edge (h : Model G b K) (ne : u ≠ z) (eg : ({v,w} : Finset V) ∈ G) :
    -diff G b {u,z} {v,w} ≤ K * (2 * (height G b v * height G b w)) := by
  have kp := h.pos
  have hv := h.h_nn v
  have hw := h.h_nn w
  rw [diff,neg_sub]
  by_cases d : Disjoint ({u,z} : Finset V) {v,w}
  · have vw : v ≠ w := by rintro rfl; simpa using h.graph _ eg
    have vn := disjoint_right.mp d (mem_insert_self _ _)
    have wn := disjoint_right.mp d (mem_insert_of_mem (mem_singleton_self _))
    simp only [mem_insert,mem_singleton,not_or] at vn wn
    have four := h.four ne (Ne.symm vn.1) (Ne.symm wn.1) (Ne.symm vn.2) (Ne.symm wn.2) vw
    have av := mul_le_mul (le_C G b u v) (le_C G b z w) (h.C_nn _ _) hv
    have aw := mul_le_mul (le_C G b u w) (le_C G b z v) (h.C_nn _ _) hw
    have ub : ({u,z} : Finset V) ∪ {v,w} = {u,z,v,w} := by ext; simp; tauto
    rw [freq,freq,edge_mass h.graph eg d,edge_mass h.graph eg (disjoint_empty_left _),
      empty_union,ub,mul_assoc,← mul_sub]
    exact (mul_le_mul_of_nonneg_left (by unfold C at four av aw; linarith :
      ratio G b {u,z,v,w} - ratio G b {v,w} * ratio G b {u,z} ≤
        2 * (height G b v * height G b w)) (h.edge_nn _ eg)).trans
      (mul_le_mul_of_nonneg_right (h.upper _ eg) (by positivity))
  have f : freq G b {u,z} {v,w} = 0 := by
    obtain ⟨x,xa,xe⟩ := not_disjoint_iff.mp d
    unfold freq
    exact sum_eq_zero fun _ e => (fresh (mem_filter.mp e).1 xa xe (mem_filter.mp e).2).elim
  rw [f,zero_sub]
  exact le_trans (neg_nonpos.mpr (mul_nonneg (h.freq_nn _ _) (h.ratio_nn _))) (by positivity)

theorem Model.low (h : Model G b K) (ne : u ≠ z) {F : Edges V} {m P : ℝ}
    (sub : F ⊆ G) (pm : 0 ≤ m) (p : 0 ≤ P)
    (small : ∀ v w : V, ({v,w} : Finset V) ∈ F → height G b v * height G b w * P ≤ m) :
    -gain G b {u,z} F * P ≤ #G * (K * (2 * m)) := by
  have kp := h.pos
  rw [gain_sum,← sum_neg_distrib,sum_mul]
  apply le_trans (b := ∑ _ ∈ F, K * (2 * m))
  · apply sum_le_sum
    intro e he
    obtain ⟨v,w,_,rfl⟩ := card_eq_two.mp (h.graph _ (sub he))
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right (h.low_edge ne (sub he)) p
      _ = K * (2 * (height G b v * height G b w * P)) := by ring
      _ ≤ _ := by gcongr; exact small _ _ he
  rw [sum_const,nsmul_eq_mul]
  gcongr

end MatchingRatio
