module

public import DiameterThree.Reps

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DiameterThree

variable {V : Type} [Fintype V]

private lemma flip (H : SimpleGraph V) (f : V → V → ℕ) :
    (∑ u, ∑ v ∈ H.neighborFinset u, f v u) =
      ∑ u, ∑ v ∈ H.neighborFinset u, f u v := by
  simp_rw [SimpleGraph.neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by
    simp only [H.adj_comm v u]

private lemma two (H : SimpleGraph V) (u v : V) :
    charge H u v + charge H v u = 2 := by
  unfold charge
  split_ifs <;> decide

private lemma loadSum (H : SimpleGraph V) : ∑ u, loadAt H u = 2 * #H.edgeFinset := by
  have a : (∑ u, loadAt H u) + (∑ u, loadAt H u) = 2 * ∑ u, H.degree u := by
    unfold loadAt
    conv_lhs => rhs; rw [← flip H (charge H)]
    simp_rw [← sum_add_distrib, two, sum_const, smul_eq_mul,
      SimpleGraph.card_neighborFinset_eq_degree, ← sum_mul]
    ring
  rw [H.sum_degrees_eq_twice_card_edges] at a
  omega

private lemma loadOutside (H : SimpleGraph V) (u : V) (hu : u ∉ ports H) :
    2 ≤ loadAt H u := by
  have d : H.degree u ≠ 0 := fun h => hu (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)
  have z : loadAt H u = H.degree u * ((if H.degree u = 1 then 1 else 0) + 1) := by
    unfold loadAt
    trans ∑ _v ∈ H.neighborFinset u, ((if H.degree u = 1 then 1 else 0) + 1)
    · apply sum_congr rfl
      intro v hv
      have hn : H.degree v ≠ 1 := fun e =>
        hu (mem_filter.mpr ⟨mem_univ _, Or.inr ⟨v, (H.mem_neighborFinset u v).mp hv, e⟩⟩)
      simp only [charge, ite_eq_right hn]
    · simp
  rw [z]
  split <;> omega

private lemma assign (H : SimpleGraph V) (c : V → ℕ) (M : ℕ) (hc : ∀ v, c v ≤ M) :
    traffic H c ≤ M * ∑ u, loadAt H u * c u := by
  let f := fun u v => charge H u v * c u
  have b : 2 * traffic H c ≤ M *
      ((∑ u, ∑ v ∈ H.neighborFinset u, f u v) + ∑ u, ∑ v ∈ H.neighborFinset u, f v u) := by
    unfold traffic
    simp_rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    dsimp [f]
    calc
      _ = (charge H u v + charge H v u) * (c u * c v) := by rw [two]
      _ = (charge H u v * c u) * c v + (charge H v u * c v) * c u := by ring
      _ ≤ (charge H u v * c u) * M + (charge H v u * c v) * M := by gcongr <;> apply hc
      _ = _ := by ring
  rw [flip H f, mul_add] at b
  simp only [f, ← sum_mul] at b
  unfold loadAt
  omega

/-- The two endpoint charges control the weighted contribution of the added edges. See `lem:weighted`. -/
theorem weighted (V : Type) [Fintype V] (H : SimpleGraph V)
    (c : V → ℕ) (M : ℕ) (hc : ∀ v, c v ≤ M) :
    Fintype.card V ≤ #H.edgeFinset + (ports H).card ∧
    traffic H c + 2*M^2*Fintype.card V ≤
      2*M*(∑ v, c v) + 2*M^2*(#H.edgeFinset + (ports H).card) := by
  have a : ∀ v, 2 ≤ loadAt H v + 2 * (if v ∈ ports H then 1 else 0) := by
    intro v
    split
    · omega
    · exact le_trans (loadOutside H v ‹_›) (by omega)
  have z := sum_le_sum (s := univ) (fun v _ => a v)
  simp only [sum_const, smul_eq_mul, card_univ, sum_add_distrib, loadSum, ← mul_sum,
    sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter] at z
  refine ⟨by omega, ?_⟩
  have b : ∀ v, loadAt H v * c v + 2*M ≤
      2*c v + M*loadAt H v + 2*M*(if v ∈ ports H then 1 else 0) := by
    intro v
    have h := a v
    have e := hc v
    split_ifs at * <;> nlinarith
  have U := sum_le_sum (s := univ) (fun v _ => b v)
  simp only [sum_add_distrib, sum_const, smul_eq_mul, card_univ, ← mul_sum, loadSum,
    sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter] at U
  have w := Nat.mul_le_mul_left M U
  linarith [assign H c M hc]

end DiameterThree
