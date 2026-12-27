module

public import Arms.Steps

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace Arms


open Metric

/-- Extract a shrinking chain from the finite frontier covers inside an open tube. See `lem:access`. -/
theorem access {X : Type} [MetricSpace X] [LocallyConnectedSpace X] {p : X}
    {G B : Set X} (h : Approach p G B) :
    ∃ V, Chain p V ∧ (⋃ k, V k) ⊆ G := by
  choose f hf using advance h
  let s : ℕ → Stage p G B := Nat.rec (Classical.choice (initial h)) f
  let V : ℕ → Set X := fun k => (s (k+1)).L
  have step : ∀ k, closure (s (k+1)).U ⊆ (s k).U ∩ (closure (s k).L)ᶜ ∩
      ball p (1 / (k + 1 : ℝ)) ∧ V k ⊆ G ∩ (s k).U ∧ IsOpen (V k) ∧
      IsConnected (V k) ∧ (s k).z ∈ V k ∧ (s (k+1)).z ∈ V k :=
    fun k => hf k (s k)
  have anti : Antitone (fun k => (s k).U) := antitone_nat_of_succ_le fun k =>
    fun _ v => ((step k).1 (subset_closure v)).1.1
  have inc : ∀ k, V k ⊆ (s k).U := fun k => (step k).2.1.trans inter_subset_right
  refine ⟨V, ⟨fun k => ⟨(step k).2.2.1, (step k).2.2.2.1, (s (k+1)).away⟩,
    fun k => ⟨(s (k+1)).z, (step k).2.2.2.2.2, (step (k+1)).2.2.2.2.1⟩, ?_, ?_⟩,
    iUnion_subset fun k => (step k).2.1.trans inter_subset_left⟩
  · intro i j lt
    refine disjoint_left.mpr fun x u v => ?_
    have a : V j ⊆ (s (i+1+1)).U := (inc j).trans (anti lt)
    exact ((step (i+1)).1 (closure_mono a v)).1.2 u
  · intro O m
    obtain ⟨δ, pos, sub⟩ := Metric.mem_nhds_iff.mp m
    obtain ⟨k, t⟩ := exists_nat_one_div_lt pos
    refine ⟨k+1, fun j le x b => ?_⟩
    have v := (step k).1 (subset_closure (anti le (inc j b)))
    exact sub (ball_subset_ball t.le v.2)

/-- Disjoint open tubes with finite frontier covers yield a saturated family. See `cor:tubes`. -/
theorem fromTubes {X : Type} [MetricSpace X] [LocallyConnectedSpace X] {p : X}
    (o : Prop) {n : ℕ} (hn : 2 ≤ n) {G B : Fin n → Set X}
    (h : ∀ i, Approach p (G i) (B i)) (d : ∀ i j, i ≠ j → Disjoint (G i) (G j)) :
    ∃ A : Fin n → Set X, Saturated o p A := by
  choose V c s using fun i => access (h i)
  exact fromChains o hn c fun i j ne => (d i j ne).mono (s i) (s j)

end Arms
