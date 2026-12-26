module

public import FactorObstructions.Extremes
public import FactorObstructions.Slope

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

variable {d B s : ℝ} {h m : ℕ} {y : E → ℝ} {A : Finset E}

omit [Fintype V] in
lemma Relax.singleton (r : G.Relax B h y) (gl : G.Loopless)
    (hd : G.DegreeCap d) (hh : d < (h : ℝ)) (e : E) : y e ≤ 1 := by
  let v := G.left e
  have he : e ∈ G.star v := mem_star.mpr (.inl rfl)
  have hm : (G.cut {v}).card < h := by
    rw [singleton_cut gl]
    exact_mod_cast (hd v).trans_lt hh
  have hs : ({e} : Finset E) ⊆ G.cut {v} := by
    rw [singleton_cut gl,singleton_subset_iff]
    exact he
  have hv := r.valid _ hm _ hs (by simp)
  rw [blossom,singleton_cut gl,← add_sum_erase _ _ he] at hv
  have hu := r.degree v
  rw [← add_sum_erase _ _ he] at hu
  have h₁ : (∑ a ∈ (G.star v).erase e, if a ∈ ({e} : Finset E) then 1-y a else y a) =
      ∑ a ∈ (G.star v).erase e, y a := by
    exact sum_congr rfl fun a ha => ite_eq_right (mt mem_singleton.mp (mem_erase.mp ha).1)
  rw [h₁,ite_eq_left (mem_singleton_self _)] at hv
  linarith

omit [Fintype V] in
theorem capped (gl : G.Loopless) (hd : G.DegreeCap d) (hh : d < (h : ℝ))
    (r : G.Relax B h y) : G.Relax 1 h y :=
  ⟨r.nonneg,r.singleton gl hd hh,r.degree,r.valid⟩

omit [Fintype V] in
lemma Relax.expanded (r : G.Relax B h y) (p : Envelope d B s h m) (hg : G.Bridgeless)
    (ha : A ⊆ G.cut S) (ho : Odd A.card) :
    1 ≤ G.blossom (blend d 1 s y) S A := by
  apply le_of_mul_le_mul_left _ p.den
  rw [blend_blossom p.den _ ha,mul_one]
  have hc : 2 ≤ (G.cut S).card := by exact_mod_cast (hg.pair ha ho).1
  by_cases ht : (G.cut S).card < h
  · have h₁ := base_slack p.cap hc ho (card_le_card ha)
    have h₂ := mul_le_mul_of_nonneg_left (r.valid S ht _ ha ho) p.nonneg
    linarith
  have h₁ := p.interval (le_of_not_gt ht) ho (card_le_card ha)
  have h₂ := mul_le_mul_of_nonneg_left (r.weak_blossom ha) p.nonneg
  linarith

omit [Fintype V] in
lemma Relax.expanded_feasible (r : G.Relax B h y) (p : Envelope d B s h m)
    (hg : G.Bridgeless) (hd : G.DegreeCap d) : G.Feasible (blend d 1 s y) := by
  refine ⟨?_,?_,?_,fun _ _ ha ho => r.expanded p hg ha ho⟩
  · intro e
    exact div_nonneg (add_nonneg (by norm_num) (mul_nonneg p.nonneg (r.nonneg _))) p.den.le
  · intro e
    apply (div_le_iff₀ p.den).mpr
    linarith [p.width,mul_le_mul_of_nonneg_left (r.bound e) p.nonneg]
  intro v
  apply le_of_mul_le_mul_left _ p.den
  rw [blend_sum p.den]
  linarith [hd v,mul_le_mul_of_nonneg_left (r.degree v) p.nonneg]

/-- Weighted guarantee with both endpoint tests for the omitted blossoms. -/
theorem weighted (gl : G.Loopless) (hg : G.Bridgeless) (hd : G.DegreeCap d)
    (p : Envelope d B s h m) (w : E → ℝ) :
    ∃ M, G.Packing M ∧ ∀ y, G.Relax B h y →
      2 * (∑ e, w e) + s * weight w y ≤ (d + s) * ∑ e ∈ M, w e := by
  obtain ⟨M,hm,hb⟩ := packing_max gl w
  refine ⟨M,hm,fun y hy => ?_⟩
  have he := mul_le_mul_of_nonneg_left (hb _ (hy.expanded_feasible p hg hd)) p.den.le
  rw [blend_weight p.den] at he
  simpa using he

end FactorObstructions.Graph
