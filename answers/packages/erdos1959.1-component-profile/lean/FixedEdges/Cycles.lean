module

public import FixedEdges.Sampling
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite bound on departure from the forest law. -/

public noncomputable section
open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

namespace FixedEdges

variable {n m k : ℕ}

private def prescribed (w : List.Vector (Fin n) k) : Finset (Sym2 (Fin n)) :=
  if h : w.toList ≠ [] then
    (List.zipWith (fun x y => s(x, y)) (w.toList.getLast h :: w.toList) w.toList).toFinset
  else ∅

private def hit (k : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ w : List.Vector (Fin n) k, (prescribed w).card = k ∧ prescribed w ⊆ G.edgeFinset

private lemma cycle_hit {G : SimpleGraph (Fin n)} {v : Fin n} {p : G.Walk v v} (h : p.IsCycle) :
    hit p.length G := by
  have ht : p.support.tail.length = p.length := by simp
  have he : p.support.tail ≠ [] := by
    intro hnil
    rw [hnil, List.length_nil] at ht
    have := h.three_le_length
    omega
  let w : List.Vector (Fin n) p.length := ⟨p.support.tail, ht⟩
  have hw : prescribed w = p.edges.toFinset := by
    simp only [prescribed, w, List.Vector.toList_mk, dite_eq_left he, List.getLast_tail he,
      getLast_support, cons_tail_support, edges_eq_zipWith_support]
  refine ⟨w, ?_⟩
  rw [hw, List.toFinset_card_of_nodup h.edges_nodup, length_edges]
  exact ⟨rfl, fun _ he => mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))⟩

private lemma prob_hit (hn : 2 ≤ n) (hm : m ≤ n.choose 2) (k : ℕ) :
    prob n m (hit k) ≤ (n * ((m : ℝ) / n.choose 2)) ^ k := by
  let P := fun (w : List.Vector (Fin n) k) (G : SimpleGraph (Fin n)) =>
    (prescribed w).card = k ∧ prescribed w ⊆ G.edgeFinset
  apply (prob_exists n m P).trans
  calc
    _ ≤ ∑ _ : List.Vector (Fin n) k, ((m : ℝ) / n.choose 2) ^ k := by
      apply sum_le_sum
      intro w _
      by_cases he : (prescribed w).card = k
      · exact (prob_sub (Q := fun G => prescribed w ⊆ G.edgeFinset)
          (fun _ _ h => h.2)).trans (by simpa only [he] using contains_bound hn hm (prescribed w))
      · rw [prob_empty (P := P w) (fun _ _ h => he h.1)]
        positivity
    _ = _ := by simp [card_vector, mul_pow]

/-- A union bound for cycles indexed by cyclic words. -/
theorem cycle_bound (hn : 2 ≤ n) (hm : m ≤ n.choose 2) {b : ℝ}
    (hb : b = n * ((m : ℝ) / n.choose 2)) (hlt : b < 1) :
    prob n m (fun G => ¬G.IsAcyclic) ≤ b^3 / (1-b) := by
  have h₀ : 0 ≤ b := by rw [hb]; positivity
  let P := fun (i : Fin m) (G : SimpleGraph (Fin n)) => hit (i.val + 3) G
  have h : prob n m (fun G => ¬G.IsAcyclic) ≤ prob n m (fun G => ∃ i, P i G) := by
    apply prob_sub
    intro G hg hcy
    obtain ⟨v, p, hp⟩ := not_isAcyclic_iff_exists_isCycle.mp hcy
    have h₁ := hp.three_le_length
    have h₂ := hp.isTrail.length_le_ncard_edgeSet.trans_eq (mem_filter.mp hg).2
    refine ⟨⟨p.length - 3, by omega⟩, ?_⟩
    change hit (p.length - 3 + 3) G
    rw [Nat.sub_add_cancel h₁]
    exact cycle_hit hp
  apply (h.trans (prob_exists n m P)).trans
  calc
    _ ≤ ∑ i : Fin m, b^(i.val+3) := by
      rw [hb]
      exact sum_le_sum (fun i _ => prob_hit hn hm (i.val+3))
    _ = (∑ i ∈ range m, b^i) * b^3 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => b^(i+3)), sum_mul]
      exact sum_congr rfl (fun _ _ => pow_add _ _ _)
    _ ≤ _ := by
      rw [le_div_iff₀ (sub_pos.mpr hlt), mul_right_comm, geom_sum_mul_neg]
      exact mul_le_of_le_one_left (pow_nonneg h₀ _) (sub_le_self _ (pow_nonneg h₀ _))

/-- When m is sublinear the component count equals n−m with high probability. -/
theorem count_error (hn : 2 ≤ n) (hm : m ≤ n.choose 2) {b : ℝ}
    (hb : b = n * ((m : ℝ) / n.choose 2)) (hlt : b < 1) :
    prob n m (fun G => Nat.card G.ConnectedComponent ≠ n-m) ≤ b^3 / (1-b) := by
  apply le_trans _ (cycle_bound hn hm hb hlt)
  apply prob_sub
  intro G hg h ha
  have he := ha.ncard_edgeSet_add_card_connectedComponent
  rw [Nat.card_fin, show G.edgeSet.ncard = m from (mem_filter.mp hg).2] at he
  omega

open Filter Topology

lemma express_b (hn : 2 ≤ n) (m : ℕ) :
    (n : ℝ) * (m / (n.choose 2 : ℝ)) = 2 * ((m : ℝ) / n) / (1 - 1 / n) := by
  have hn₁ : 1 < (n : ℝ) := by exact_mod_cast hn
  have hn₀ : (n : ℝ) ≠ 0 := by linarith
  have hd : 1 - 1/(n : ℝ) ≠ 0 :=
    (sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ)<n)).mpr hn₁)).ne'
  have he : ((n.choose 2 : ℕ) : ℝ) = (n-1 : ℝ)*n/2 := by
    have h : (n-1)*n = 2 * n.choose 2 := by
      simpa [Nat.descFactorial_succ, Nat.factorial_succ] using
        Nat.descFactorial_eq_factorial_mul_choose n 2
    have hc := congrArg (fun i : ℕ => (i : ℝ)) h
    rw [Nat.cast_mul, Nat.cast_sub (by omega)] at hc
    push_cast at hc
    linarith
  rw [he]
  have hn' : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-- The probability of an error in the deterministic count vanishes throughout
the range m = o(n). -/
theorem sparse_count (m : ℕ → ℕ) (hm : ∀ n, m n ≤ n.choose 2)
    (h : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n => prob n (m n) (fun G => Nat.card G.ConnectedComponent ≠ n-m n))
      atTop (𝓝 0) := by
  let b : ℕ → ℝ := fun n => n * ((m n : ℝ) / n.choose 2)
  have h₁ : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hb : Tendsto b atTop (𝓝 0) := by
    have hh := ((tendsto_const_nhds (x := 2)).mul h).div
      ((tendsto_const_nhds (x := 1)).sub h₁) (by simp)
    rw [mul_zero, zero_div] at hh
    apply hh.congr'
    exact (eventually_ge_atTop 2).mono (fun n hn => (express_b hn (m n)).symm)
  have hh := (hb.pow 3).div ((tendsto_const_nhds (x := 1)).sub hb) (by simp)
  rw [zero_pow (by decide : 3 ≠ 0), zero_div] at hh
  refine squeeze_zero' (.of_forall ?_) ?_ hh
  · intro n
    unfold prob
    positivity
  · filter_upwards [eventually_ge_atTop 2, hb.eventually (gt_mem_nhds zero_lt_one)] with n hn h'
    exact count_error hn (hm n) rfl h'

end FixedEdges
