module

public import FixedEdges.Edges
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-! Inclusion probabilities under sampling without replacement. -/

public noncomputable section
open SimpleGraph Finset
open scoped Classical

namespace FixedEdges

variable {n m : ℕ}

private lemma falling (N m k : ℕ) (hm : m ≤ N) :
    m.descFactorial k * N ^ k ≤ N.descFactorial k * m ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : (m - k) * N ≤ (N - k) * m := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm m N]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left k hm) _
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    calc
      _ = ((m-k)*N)*(m.descFactorial k * N^k) := by ring
      _ ≤ ((N-k)*m)*(N.descFactorial k * m^k) := Nat.mul_le_mul hs ih
      _ = _ := by ring

private lemma choose_bound (N m k : ℕ) (hm : m ≤ N) (hk : k ≤ m) :
    (N-k).choose (m-k) * N ^ k ≤ N.choose m * m ^ k := by
  have hg : m.choose k * N^k ≤ N.choose k * m^k := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos k)
    have h := falling N m k hm
    simpa only [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc] using h
  apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos (hk.trans hm))
  calc
    _ = N.choose m * (m.choose k * N^k) := by
      rw [← mul_assoc, ← Nat.choose_mul hk, mul_assoc]
    _ ≤ N.choose m * (N.choose k * m^k) := Nat.mul_le_mul_left _ hg
    _ = _ := by ring

lemma prob_empty {P : SimpleGraph (Fin n) → Prop}
    (h : ∀ G ∈ graphs n m, ¬ P G) : prob n m P = 0 := by
  have he : (graphs n m).filter P = ∅ := filter_eq_empty_iff.mpr h
  simp [prob, he]

/-- Joint inclusion is bounded by the corresponding power of m divided by
the number of possible edges in the inclusion bound. -/
theorem contains_bound (hn : 2 ≤ n) (hm : m ≤ n.choose 2) (s : Finset (Sym2 (Fin n))) :
    prob n m (fun G => s ⊆ G.edgeFinset) ≤ ((m : ℝ) / n.choose 2) ^ s.card := by
  by_cases h : ∃ G ∈ graphs n m, s ⊆ G.edgeFinset
  · obtain ⟨G, hg, hs⟩ := h
    have hk := (card_le_card hs).trans_eq (graph_edges hg)
    have ha := specified_edges s (hs.trans (edges_sub G)) m
    have hb := Nat.mul_le_mul_right ((n.choose 2) ^ s.card) ha
    have hc := hb.trans (choose_bound _ _ _ hm hk)
    have hp : 0 < ((n.choose 2 : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hn
    have hm' : 0 < (((n.choose 2).choose m : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hm
    rw [prob, graph_count, div_pow, div_le_div_iff₀ hm' (pow_pos hp _), mul_comm ((m : ℝ) ^ _)]
    have hh := @Nat.cast_le ℝ _ _ _ _ _ _ |>.mpr hc
    push_cast at hh
    convert! hh using 1
    congr! 6
  · push Not at h
    rw [prob_empty (P := fun G => s ⊆ G.edgeFinset) h]
    positivity

lemma prob_sub {P Q : SimpleGraph (Fin n) → Prop} (h : ∀ G ∈ graphs n m, P G → Q G) :
    prob n m P ≤ prob n m Q := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro G hg
  obtain ⟨hg, hp⟩ := mem_filter.mp hg
  exact mem_filter.mpr ⟨hg, h G hg hp⟩

lemma prob_exists {X : Type} [Fintype X] (n m : ℕ) (P : X → SimpleGraph (Fin n) → Prop) :
    prob n m (fun G => ∃ x, P x G) ≤ ∑ x, prob n m (P x) := by
  have he : @filter _ (fun G => ∃ x, P x G) (Classical.decPred _) (graphs n m) =
      univ.biUnion (fun x => (graphs n m).filter (P x)) := by
    ext G
    simp
  unfold prob
  rw [← sum_div, he]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr card_biUnion_le

end FixedEdges
