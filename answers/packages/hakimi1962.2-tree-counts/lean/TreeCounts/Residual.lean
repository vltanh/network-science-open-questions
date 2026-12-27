module

public import TreeCounts.Replicate

@[expose] public section

open Finset
open scoped Classical

namespace TreeCounts.Graph.Bundle

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x : E → ℝ}
  {b : V → ℕ} {e : E} {v : V}

noncomputable def lower (G : Graph V E) (x : E → ℝ) (v : V) :=
  ∑ e ∈ G.star v, low (x e)

noncomputable def residual (G : Graph V E) (x : E → ℝ) (b : V → ℕ) (v : V) :=
  b v - lower G x v

lemma lower_lt (h : G.Target x b) (v : V) : lower G x v < b v := by
  have hn : (G.star v).Nonempty := by
    by_contra! he
    have hd := h.degree v
    rw [he,sum_empty] at hd
    have := h.d_pos v
    exact (show 0 < (b v : ℝ) by exact_mod_cast this).ne hd
  have ht := sum_lt_sum_of_nonempty hn (fun e _ => low_lt (h.x_pos e))
  rw [h.degree,← Nat.cast_sum] at ht
  exact_mod_cast ht

lemma handshaking (G : Graph V E) (hg : G.Loopless) (f : E → ℕ) :
    (∑ v, ∑ e ∈ G.star v, f e) = 2 * (∑ e, f e) := by
  simp only [star,sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  have hv (v : V) : (if G.hits v e then f e else 0) =
      (if G.left e = v then f e else 0) + (if G.right e = v then f e else 0) := by
    by_cases hl : G.left e = v <;> by_cases hr : G.right e = v
    · exact (hg e (hl.trans hr.symm)).elim
    all_goals simp [hits,hl,hr]
  simp [hv,sum_add_distrib,two_mul]

lemma residual_even (h : G.Target x b) : Even (∑ v, residual G x b v) := by
  have he : (∑ v, residual G x b v) + (∑ v, lower G x v) = ∑ v, b v := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => Nat.sub_add_cancel (lower_lt h v).le
  have hl : Even (∑ v, lower G x v) := by
    unfold lower
    rw [handshaking G h.loopless]
    exact even_two_mul _
  rw [← Nat.add_sub_cancel (∑ v, residual G x b v) (∑ v, lower G x v),he]
  exact (Nat.even_sub (show (∑ v, lower G x v) ≤ ∑ v, b v by omega)).mpr (iff_of_true h.even hl)

lemma residual_sum (h : G.Target x b) (v : V) :
    ∑ a ∈ (graph G x).star v, value x a = residual G x b v := by
  rw [aggregate,residual,Nat.cast_sub (lower_lt h v).le]
  simp only [full,sum_sub_distrib,h.degree,lower,Nat.cast_sum]

lemma cut_sum (h : G.Target x b) (S : Finset V) (hs : S.Nonempty) (hc : Sᶜ.Nonempty) :
    1 ≤ ∑ a ∈ (graph G x).cut S, min (value x a) (1 - value x a) := by
  have h1 : 1 ≤ ∑ e ∈ G.cut S, min 1 (x e) := by
    by_cases ht : ∃ e ∈ G.cut S, 1 ≤ x e
    · obtain ⟨e,he,hh⟩ := ht
      exact (min_eq_left hh).ge.trans (single_le_sum (f := fun e => min 1 (x e))
        (fun e _ => le_min zero_le_one (h.x_pos e).le) he)
    push Not at ht
    exact (h.cuts S hs hc).trans_eq (sum_congr rfl fun e he => (min_eq_right (ht e he).le).symm)
  apply h1.trans
  rw [cut,sum_filter,cut,sum_filter,Fintype.sum_sigma]
  refine sum_le_sum fun e _ => ?_
  change (if G.crosses S e then _ else _) ≤
    ∑ _ : Fin (slots (x e)), if G.crosses S e then min (fill (x e)) (1-fill (x e)) else 0
  by_cases hs : G.crosses S e
  · simpa [hs] using fee (x e) (h.x_pos e)
  simp [hs]

theorem demands (h : G.Target x b) : (graph G x).Demands (value x) (residual G x b) :=
  ⟨fun a => h.loopless a.1, fun a => (fill_pos (h.x_pos a.1)).le,
    fun a => fill_le (h.x_pos a.1), fun v => Nat.sub_pos_of_lt (lower_lt h v),
    residual_sum h,residual_even h,cut_sum h⟩

end TreeCounts.Graph.Bundle
