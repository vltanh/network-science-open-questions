module

public import FixedEdges.Saddle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A bound on the largest component at very small densities. -/

public noncomputable section
open SimpleGraph Finset Filter Topology
open scoped Classical

namespace FixedEdges

variable {n m : ℕ}

private lemma small (G : SimpleGraph (Fin n))
    (h : ∀ u v w, G.Adj u v → G.Adj u w → v = w) : bounded 2 G := by
  have hreach {x y} (p : G.Walk x y) : x = y ∨ G.Adj x y := by
    induction p with
    | nil => exact .inl rfl
    | cons ha _ ih =>
      rcases ih with rfl|hb
      · exact .inr ha
      · exact .inl (h _ _ _ ha.symm hb)
  intro c
  obtain ⟨x, hx⟩ := c.nonempty_supp
  by_cases ha : ∃ y, G.Adj x y
  · obtain ⟨y, hy⟩ := ha
    have hs : c.supp ⊆ {x,y} := by
      intro z hz
      obtain ⟨p⟩ := c.reachable_of_mem_supp hx hz
      rcases hreach p with rfl|ha
      · exact Set.mem_insert _ _
      · exact .inr (h _ _ _ ha hy)
    exact (Set.ncard_le_ncard hs).trans_eq (Set.ncard_pair hy.ne)
  · have hs : c.supp ⊆ {x} := by
      intro z hz
      obtain ⟨p⟩ := c.reachable_of_mem_supp hx hz
      exact ((hreach p).resolve_right (fun h => ha ⟨z,h⟩)).symm
    exact (Set.ncard_le_ncard hs).trans (by simp)

private lemma wedge_bound (hn : 2 ≤ n) (hm : m ≤ n.choose 2) :
    prob n m (fun G => ¬bounded 2 G) ≤ (n : ℝ)^3 * (m / (n.choose 2 : ℝ))^2 := by
  let P := fun (t : Fin n × Fin n × Fin n) (G : SimpleGraph (Fin n)) =>
    G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ t.2.1 ≠ t.2.2
  have h : prob n m (fun G => ¬bounded 2 G) ≤ prob n m (fun G => ∃ t, P t G) := by
    apply prob_sub
    intro G _ hlarge
    by_contra hn
    exact hlarge (small G (fun u v w hv hw => by_contra fun h => hn ⟨(u,v,w), hv, hw, h⟩))
  apply (h.trans (prob_exists n m P)).trans
  calc
    _ ≤ ∑ _ : Fin n × Fin n × Fin n, ((m : ℝ) / n.choose 2) ^ 2 := by
      apply sum_le_sum
      rintro ⟨u,v,w⟩ _
      by_cases he : v = w
      · rw [prob_empty (P := P (u,v,w)) (fun _ _ h => h.2.2 he)]
        positivity
      have he' : s(u,v) ≠ s(u,w) := by
        rw [Ne, Sym2.eq_iff]
        exact fun h => h.elim (fun h => he h.2) (fun h => he (h.2.trans h.1))
      have hs := contains_bound hn hm {s(u,v),s(u,w)}
      rw [card_pair he'] at hs
      apply le_trans _ hs
      apply prob_sub
      intro G _ h
      exact insert_subset_iff.mpr ⟨mem_edgeFinset.mpr ((G.mem_edgeSet).mpr h.1),
        singleton_subset_iff.mpr (mem_edgeFinset.mpr ((G.mem_edgeSet).mpr h.2.1))⟩
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      ring

/-- Finite error probability for the matching regime. -/
theorem matching_bound (hn : 2 ≤ n) (hm : m ≤ n.choose 2) :
    prob n m (fun G => ¬bounded 2 G) ≤
      4 * ((m : ℝ)^2 / n) / (1 - 1 / (n : ℝ))^2 := by
  apply (wedge_bound hn hm).trans_eq
  have hn₁ : 1 < (n : ℝ) := by exact_mod_cast hn
  have hn₀ : (n : ℝ) ≠ 0 := by linarith
  have hd : 1 - 1/(n : ℝ) ≠ 0 :=
    (sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ)<n)).mpr hn₁)).ne'
  rw [show (n : ℝ)^3 * (m / (n.choose 2 : ℝ))^2 =
    n * (n * (m / (n.choose 2 : ℝ)))^2 by ring, express_b hn]
  field_simp
  ring

/-- If m squared is sublinear then every component has order at most two
with probability tending to one. -/
theorem sparse_order (m : ℕ → ℕ) (hm : ∀ n, m n ≤ n.choose 2)
    (h : Tendsto (fun n => (m n : ℝ)^2 / n) atTop (𝓝 0)) :
    Tendsto (fun n => prob n (m n) (fun G => ¬ bounded 2 G)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hh := ((tendsto_const_nhds (x := 4)).mul h).div
    (((tendsto_const_nhds (x := 1)).sub h₁).pow 2) (by simp)
  rw [mul_zero, zero_div] at hh
  refine squeeze_zero' (.of_forall ?_) ?_ hh
  · intro n
    unfold prob
    positivity
  · exact (eventually_ge_atTop 2).mono (fun n hn => matching_bound hn (hm n))

end FixedEdges
