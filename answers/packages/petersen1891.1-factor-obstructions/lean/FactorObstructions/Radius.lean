module

public import FactorObstructions.Residual

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

variable {d r b : ℝ} {z : E → ℝ} {A : Finset E}

/-- How far the uniform solution can move along every paired direction
of unit norm whose full rows have nonpositive sum. -/
structure Radius (G : Graph V E) (d r : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ 2
  row : ∀ v, ((G.star v).card : ℝ) < d →
    r * (G.star v).card ≤ 2 * (d - (G.star v).card)
  cut : ∀ S, 3 ≤ (G.cut S).card →
    r * (G.cut S).card ≤ 2 * ((G.cut S).card - (2 : ℝ))

omit [Fintype V] in
theorem uniform_radius (G : Graph V E) (k : ℕ) (hk : 4 ≤ k) :
    G.Radius k (2 / (k - (1 : ℝ))) := by
  have hh : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0 : ℝ) < k - (1 : ℝ) := by linarith
  refine ⟨by positivity, (div_le_iff₀ hp).mpr (by linarith), ?_, ?_⟩
  · intro v hv
    have hv' : (G.star v).card < k := by exact_mod_cast hv
    have hs : ((G.star v).card : ℝ) + 1 ≤ k := by exact_mod_cast hv'
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ k - (G.star v).card - 1 by linarith) hp.le]
  intro S hS
  have hs : (3 : ℝ) ≤ (G.cut S).card := by exact_mod_cast hS
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hp).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hs)]

omit [Fintype V] in
lemma InBox.unit_cut (hb : InBox z 1) (hr : G.Radius d r) (hd : 4 ≤ d)
    (hc : 3 ≤ (G.cut S).card) (ha : A ⊆ G.cut S) (ho : Odd A.card) :
    1 ≤ G.blossom (fun e => (2 + r * z e) / d) S A := by
  have h₀ : 0 < d := by linarith
  have h₁ : 1 ≤ (A.card : ℝ) := by
    rw [Nat.odd_iff] at ho
    exact_mod_cast (show 1 ≤ A.card by omega)
  have hh : 2 * (G.cut S).card + (d - 4) * A.card - r * (G.cut S).card ≤
      d * G.blossom (fun e => (2 + r * z e) / d) S A := by
    have hleft : 2 * (G.cut S).card + (d - 4) * A.card - r * (G.cut S).card =
        ∑ e ∈ G.cut S, ((2-r) + (if e ∈ A then d - 4 else 0)) := by
      rw [sum_add_distrib,sum_ite_mem,inter_eq_right.mpr ha,sum_const,sum_const]
      simp only [nsmul_eq_mul]
      ring
    rw [hleft,blossom,mul_sum]
    refine sum_le_sum fun e _ => ?_
    split
    · rw [mul_sub,mul_div_cancel₀ _ h₀.ne']
      linarith [mul_le_mul_of_nonneg_left (hb.2 e).2 hr.pos.le]
    rw [mul_div_cancel₀ _ h₀.ne']
    linarith [mul_le_mul_of_nonneg_left (hb.2 e).1 hr.pos.le]
  have ht := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr h₁)
  apply le_of_mul_le_mul_left _ h₀
  linarith [hr.cut S hc]

lemma InBox.unit_feasible (hb : InBox z 1) (hz : G.Down (G.full d) z)
    (hr : G.Radius d r) (hd : 4 ≤ d) (hg : G.Bridgeless) (hc : G.DegreeCap d) :
    G.Feasible (fun e => (2 + r * z e) / d) := by
  have h₀ : 0 < d := by linarith
  have hp : G.paired (fun e => (2 + r * z e) / d) :=
    fun S a b hn he => by simp only [hz.1 _ _ _ hn he]
  have h : G.Relax 1 3 (fun e => (2 + r * z e) / d) := by
    refine hp.relax hg (fun e => div_nonneg ?_ h₀.le)
      (fun e => (div_le_iff₀ h₀).mpr ?_) (fun v => ?_)
    · linarith [mul_le_mul_of_nonneg_left (hb.2 e).1 hr.pos.le,hr.small]
    · linarith [mul_le_mul_of_nonneg_left (hb.2 e).2 hr.pos.le,hr.small]
    apply le_of_mul_le_mul_left _ h₀
    rw [affine_sum h₀]
    rcases (hc v).eq_or_lt with he|hlt
    · linarith [mul_nonpos_of_nonneg_of_nonpos hr.pos.le (hz.2 v (mem_full.mpr he))]
    have hv : (∑ e ∈ G.star v, z e) ≤ ((G.star v).card : ℝ) := by
      simpa using sum_le_sum (s := G.star v) (fun e _ => (hb.2 e).2)
    linarith [mul_le_mul_of_nonneg_left hv hr.pos.le,hr.row v hlt]
  refine ⟨h.nonneg,h.bound,h.degree,fun S A ha ho => ?_⟩
  rcases lt_or_ge (G.cut S).card 3 with hs|hs
  · exact h.valid _ hs _ ha ho
  exact hb.unit_cut hr hd hs ha ho

end FactorObstructions.Graph
