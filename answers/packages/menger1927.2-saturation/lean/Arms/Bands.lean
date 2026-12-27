module

public import Arms.Cover

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace Arms


open Metric
variable {X : Type} [MetricSpace X] {p : X} {o : Prop}
  {n : ℕ} {A : Fin n → Set X}

theorem bands (h : Family o p A) (i : ℕ → Fin n) :
    ∃ (D U : ℕ → Set X), (∀ k, IsOpen (D k)) ∧
      (∀ k l, k < l → Disjoint (D k) (D l)) ∧
      ∀ k, allowed o p (U k) ∧ U k ⊆ ball p (1 / (k + 1 : ℝ)) ∧
        frontier (U k) ⊆ D k ∧ IsPreconnected (rim (A (i k)) (U k)) := by
  have step : ∀ (k : ℕ) (r : {r : ℝ // 0 < r}), ∃ (s : {r : ℝ // 0 < r}) (U : Set X),
      s < r ∧ allowed o p U ∧ U ⊆ ball p (1 / (k + 1 : ℝ)) ∧
      frontier U ⊆ ball p r \ closedBall p s ∧ IsPreconnected (rim (A (i k)) U) := by
    intro k r
    have pos := r.property
    obtain ⟨U, a, sub, pre⟩ := (h.1 (i k)).2.2
      (ball p (1 / (k + 1 : ℝ)) ∩ ball p (r / 2 : ℝ))
      (Filter.inter_mem (ball_mem_nhds _ (by positivity)) (ball_mem_nhds _ (by positivity)))
    obtain ⟨s, sp, sm⟩ := nhds_basis_closedBall.mem_iff.mp
      (Filter.inter_mem (interior_mem_nhds.mpr a.1) (ball_mem_nhds p pos))
    have t := min_le_right s (r / 2 : ℝ)
    refine ⟨⟨min s (r / 2 : ℝ), by positivity⟩, U,
      t.trans_lt (half_lt_self pos), a, sub.trans inter_subset_left, ?_, pre⟩
    rintro x ⟨cl, nt⟩
    refine ⟨closedBall_subset_ball (half_lt_self pos)
      (closure_ball_subset_closedBall (closure_mono (sub.trans inter_subset_right) cl)), ?_⟩
    exact fun m => nt (sm (closedBall_subset_closedBall (min_le_left _ _) m)).1
  choose s U hs using step
  let r : ℕ → {r : ℝ // 0 < r} := Nat.rec ⟨1, one_pos⟩ s
  have anti : StrictAnti r := strictAnti_nat_of_succ_lt fun k => (hs k (r k)).1
  let D (k : ℕ) : Set X := ball p (r k).val \ closedBall p (r (k + 1)).val
  refine ⟨D, fun k => U k (r k), fun _ => isOpen_ball.sdiff isClosed_closedBall,
    ?_, fun k => (hs k (r k)).2⟩
  intro k l kl
  exact disjoint_left.mpr fun _ hx hy => hx.2 (le_trans (mem_ball.mp hy.1).le
    (show (r l).val ≤ (r (k + 1)).val from anti.antitone kl))

/-- Fill the complement by assigning each point away from a protected frontier. See `thm:extend`. -/
theorem extend {X : Type} [MetricSpace X] {p : X} {o : Prop}
    {n : ℕ} {A : Fin n → Set X} (hn : 2 ≤ n) (h : Family o p A) :
    ∃ B, A ≤ B ∧ Saturated o p B := by
  have hn' : 0 < n := by omega
  let i : ℕ → Fin n := fun k => ⟨k % n, Nat.mod_lt k hn'⟩
  obtain ⟨D, U, op, sep, cut⟩ := bands h i
  have assign : ∀ x : X, ∃ j : Fin n, ∀ k, x ∈ D k → j ≠ i k := by
    intro x
    by_cases ex : ∃ k, x ∈ D k
    · obtain ⟨k, xk⟩ := ex
      have other : ∃ j : Fin n, j ≠ i k := by
        by_cases e : (i k).val = 0
        · exact ⟨⟨1, hn⟩, fun q => by simp [← q] at e⟩
        · exact ⟨⟨0, hn'⟩, fun q => e (congrArg Fin.val q.symm)⟩
      obtain ⟨j, ne⟩ := other
      refine ⟨j, fun l xl => ?_⟩
      rcases lt_trichotomy k l with lt | rfl | gt
      · exact (disjoint_left.mp (sep k l lt) xk xl).elim
      · exact ne
      · exact (disjoint_left.mp (sep l k gt) xl xk).elim
    · exact ⟨i 0, fun k xk => (ex ⟨k, xk⟩).elim⟩
  choose f hf using assign
  let B (j : Fin n) := A j ∪ {x | f x = j ∧ ∀ l, x ∉ A l}
  have sub : A ≤ B := fun _ => subset_union_left
  have adm : Family o p B := by
    constructor
    · intro j
      refine (h.1 j).larger (sub j) fun O m => ?_
      obtain ⟨δ, pos, sm⟩ := Metric.mem_nhds_iff.mp m
      obtain ⟨N, lt⟩ := exists_nat_one_div_lt pos
      let k := n * N + j.val
      have kj : i k = j := Fin.ext (by simp [k, i, Nat.mod_eq_of_lt j.isLt])
      have nk : N ≤ k := (Nat.le_mul_of_pos_left N hn').trans (Nat.le_add_right _ _)
      obtain ⟨a, t, fnt, pre⟩ := cut k
      rw [kj] at pre
      have le : 1 / (k + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      refine ⟨U k, a, t.trans ((ball_subset_ball (le.trans lt.le)).trans sm), ?_⟩
      have clean : D k ∩ B j ⊆ A j := fun x h =>
        h.2.resolve_right fun b => hf x k h.1 (b.1.trans kj.symm)
      rwa [rim_same (sub j) (op k) clean fnt]
    · rintro j k jk x (xj | ⟨fj, mj⟩) (xk | ⟨fk, mk⟩)
      · exact h.2 j k jk x xj xk
      · exact (mk j xj).elim
      · exact (mj k xk).elim
      · exact (jk (fj.symm.trans fk)).elim
  refine ⟨B, sub, (maximal hn' adm).mpr fun x => ?_⟩
  by_cases b : ∃ i, x ∈ A i
  · exact b.imp fun i w => sub i w
  · exact ⟨f x, Or.inr ⟨rfl, fun j xj => b ⟨j, xj⟩⟩⟩

end Arms
