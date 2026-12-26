module

public import FactorObstructions.Packing

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

noncomputable def blend (d B k : ℝ) (y : E → ℝ) (e : E) : ℝ :=
  (2 * B + k * y e) / (d * B + k)

variable {d B k : ℝ} {h : ℕ} {y : E → ℝ} {A : Finset E}

structure Params (d B k : ℝ) (h : ℕ) : Prop where
  cap : 4 ≤ d
  positive : 1 ≤ B
  lower : 0 ≤ k
  size : k ≤ 2 * ((h : ℝ) - 2)
  box : k * (B - 1) ≤ (d - 4) * B

lemma Params.pos (p : Params d B k h) : 0 < B := by linarith [p.positive]

lemma Params.den (p : Params d B k h) : 0 < d * B + k :=
  add_pos_of_pos_of_nonneg (mul_pos (by linarith [p.cap]) p.pos) p.lower

omit [Fintype V] in
lemma blend_weight (p : 0 < d * B + k) (w y : E → ℝ) :
    (d * B + k) * weight w (blend d B k y) =
      2 * B * (∑ e, w e) + k * weight w y := by
  simp only [weight,blend,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_left_comm,mul_div_cancel₀ _ p.ne']
  ring

omit [Fintype V] [Fintype E] in
lemma blend_sum (p : 0 < d * B + k) (y : E → ℝ) (M : Finset E) :
    (d * B + k) * (∑ e ∈ M, blend d B k y e) =
      2 * B * M.card + k * ∑ e ∈ M, y e := by
  simp only [mul_sum,blend,mul_div_cancel₀ _ p.ne',sum_add_distrib,
    sum_const,nsmul_eq_mul]
  ring

omit [Fintype V] in
lemma blend_blossom (p : 0 < d * B + k) (y : E → ℝ) (ha : A ⊆ G.cut S) :
    (d * B + k) * G.blossom (blend d B k y) S A =
      B * (2 * (G.cut S).card + (d - 4) * A.card) + k * G.blossom y S A := by
  have eq (e : E) :
      (d * B + k) * (if e ∈ A then 1 - blend d B k y e else blend d B k y e) =
        (2 * B + (d - 4) * B * (if e ∈ A then 1 else 0)) +
          k * (if e ∈ A then 1 - y e else y e) := by
    by_cases he : e ∈ A <;>
      simp only [blend,he,↓reduceIte,mul_sub,mul_div_cancel₀ _ p.ne'] <;> ring
  unfold blossom
  rw [mul_sum]
  simp only [eq,sum_add_distrib, ← mul_sum,sum_ite_mem,inter_eq_right.mpr ha,sum_const,
    nsmul_eq_mul]
  ring

omit [Fintype V] in
lemma Relax.weak_blossom (r : G.Relax B h y) (ha : A ⊆ G.cut S) :
    (1 - B) * A.card ≤ G.blossom y S A := by
  have he : (1 - B) * A.card =
      ∑ e ∈ G.cut S, if e ∈ A then 1 - B else 0 := by
    rw [sum_ite_mem,inter_eq_right.mpr ha,sum_const,nsmul_eq_mul,mul_comm]
  rw [he]
  apply sum_le_sum
  intro e _
  split
  · exact sub_le_sub_left (r.bound _) _
  exact r.nonneg e

omit [Fintype V] in
lemma Bridgeless.pair (hg : G.Bridgeless) (ha : A ⊆ G.cut S) (ho : Odd A.card) :
    (2 : ℝ) ≤ (G.cut S).card ∧ (1 : ℝ) ≤ A.card := by
  have h₁ := hg S
  have h₂ := card_le_card ha
  rw [Nat.odd_iff] at ho
  exact_mod_cast (show 2 ≤ (G.cut S).card ∧ 1 ≤ A.card by omega)

omit [Fintype V] in
lemma Relax.blossoms (r : G.Relax B h y) (p : Params d B k h) (hg : G.Bridgeless)
    (ha : A ⊆ G.cut S) (ho : Odd A.card) :
    1 ≤ G.blossom (blend d B k y) S A := by
  apply le_of_mul_le_mul_left _ p.den
  rw [blend_blossom p.den _ ha,mul_one]
  obtain ⟨hc,ha'⟩ := hg.pair ha ho
  by_cases ht : (G.cut S).card < h
  · have hb := mul_nonneg (sub_nonneg.mpr p.cap) p.pos.le
    have ht' := mul_nonneg hb (sub_nonneg.mpr ha')
    have hs := mul_nonneg p.pos.le (sub_nonneg.mpr hc)
    have hk := mul_le_mul_of_nonneg_left (r.valid S ht _ ha ho) p.lower
    linarith
  have hle : k ≤ 2 * ((G.cut S).card - (2 : ℝ)) := by
    have hv : (h : ℝ) ≤ (G.cut S).card := by exact_mod_cast le_of_not_gt ht
    linarith [p.size]
  have h₁ := mul_nonneg (sub_nonneg.mpr p.box) (sub_nonneg.mpr ha')
  have h₂ := mul_le_mul_of_nonneg_left hle p.pos.le
  have h₃ := mul_le_mul_of_nonneg_left (r.weak_blossom ha) p.lower
  linarith

omit [Fintype V] in
lemma Relax.blended (r : G.Relax B h y) (p : Params d B k h) (hg : G.Bridgeless)
    (hd : G.DegreeCap d) : G.Feasible (blend d B k y) := by
  refine ⟨?_,?_,?_,fun _ _ ha ho => r.blossoms p hg ha ho⟩
  · intro e
    exact div_nonneg (add_nonneg (by linarith [p.pos]) (mul_nonneg p.lower (r.nonneg _)))
      p.den.le
  · intro e
    apply (div_le_iff₀ p.den).mpr
    linarith [p.box,p.pos,mul_le_mul_of_nonneg_left (r.bound e) p.lower]
  intro v
  apply le_of_mul_le_mul_left _ p.den
  rw [blend_sum p.den]
  linarith [mul_le_mul_of_nonneg_left (hd v) p.pos.le,
    mul_le_mul_of_nonneg_left (r.degree v) p.lower]

end FactorObstructions.Graph
