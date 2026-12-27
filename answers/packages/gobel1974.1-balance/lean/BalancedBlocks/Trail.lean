module

public import BalancedBlocks.Projection

@[expose] public section
open Finset Module Filter
open scoped Classical Topology
noncomputable section

namespace BalancedBlocks

variable {V E : Type}

namespace Net

variable (G : Net V E) (e : E) (allow : E → ℝ → Prop)

private def arc (f : E) (r : ℝ) (x y : V) : Prop :=
  (x = G.src f ∧ y = G.dst f ∧ r = 1) ∨ (x = G.dst f ∧ y = G.src f ∧ r = -1)

private inductive Trail : V → Finset E → Prop
  | start : Trail (G.dst e) ∅
  | step {x y S f r} (prev : Trail x S) (new : f ∉ S) (other : f ≠ e)
      (ok : allow f r) (side : G.arc f r x y) : Trail y (insert f S)

private def reached (x : V) : Prop := ∃ S, G.Trail e allow x S

variable {G e allow}

private theorem Trail.visited {x : V} {S : Finset E} (p : G.Trail e allow x S) :
    ∀ f ∈ S, G.reached e allow (G.src f) ∧ G.reached e allow (G.dst f) := by
  induction p with
  | start => simp
  | @step a b T g r prev new other ok side ih =>
    intro f hf
    rcases mem_insert.mp hf with rfl | hold
    · have ha : G.reached e allow a := ⟨_, prev⟩
      have hb : G.reached e allow b := ⟨_, .step prev new other ok side⟩
      rcases side with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · exact ⟨ha, hb⟩
      · exact ⟨hb, ha⟩
    · exact ih f hold

private theorem advance {x y : V} {f : E} {r : ℝ} (h : G.reached e allow x)
    (other : f ≠ e) (ok : allow f r) (side : G.arc f r x y) : G.reached e allow y := by
  obtain ⟨S, p⟩ := h
  by_cases hf : f ∈ S
  · have seen := p.visited f hf
    rcases side with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
    · exact seen.2
    · exact seen.1
  exact ⟨_, .step p hf other ok side⟩

variable [Fintype E]

private theorem insert_sum (G : Net V E) (z : E → ℝ) (f : E) (r : ℝ) (hz : z f = 0)
    (u : V → ℝ) : ∑ a, (if a = f then r else z a) * G.grad u a =
      (∑ a, z a * G.grad u a) + r * G.grad u f := by
  have ins (a : E) : (if a = f then r else z a) = z a + (if a = f then r else 0) := by
    by_cases h : a = f <;> simp [h, hz]
  simp [ins, add_mul, sum_add_distrib, ite_mul]

private theorem Trail.flow {x : V} {S : Finset E} (p : G.Trail e allow x S) :
    ∃ z : E → ℝ, Signed z ∧ (∀ f, z f ≠ 0 → f ∈ S ∧ f ≠ e ∧ allow f (z f)) ∧
      ∀ u, ∑ f, z f * G.grad u f = u (G.dst e) - u x := by
  induction p with
  | start => exact ⟨0, by simp [Signed], by simp, by simp⟩
  | @step a b T g r prev new other ok side ih =>
    obtain ⟨z, hs, use, val⟩ := ih
    have hz : z g = 0 := by
      by_contra ne
      exact new (use g ne).1
    refine ⟨fun f => if f = g then r else z f, ?_, ?_, ?_⟩
    · intro f
      by_cases hf : f = g
      · rcases side with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp [hf, h]
      · simpa [hf] using hs f
    · intro f
      by_cases hf : f = g
      · simp [hf, other, ok]
      simp only [ite_eq_right hf]
      intro nz
      exact ⟨mem_insert_of_mem (use f nz).1, (use f nz).2⟩
    · intro u
      rw [G.insert_sum z g r hz u, val]
      rcases side with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> unfold grad <;> ring

theorem augment (G : Net V E) (e : E) (allow : E → ℝ → Prop)
    (cut : ∀ u : V → ℝ, (∀ x, u x = 0 ∨ u x = 1) → G.grad u e = -1 →
      ∃ f, f ≠ e ∧ G.grad u f ≠ 0 ∧ allow f (G.grad u f)) :
    ∃ z ∈ G.cycles, Signed z ∧ z e = 1 ∧ ∀ f, f ≠ e → z f ≠ 0 → allow f (z f) := by
  have path : G.reached e allow (G.src e) := by
    by_contra no
    have yes : G.reached e allow (G.dst e) := ⟨_, .start⟩
    let u : V → ℝ := fun x => if G.reached e allow x then 1 else 0
    have b (x : V) : u x = 0 ∨ u x = 1 := by unfold u; split <;> simp
    have ne : G.grad u e = -1 := by simp [grad, u, no, yes]
    obtain ⟨f, other, cross, ok⟩ := cut u b ne
    by_cases a : G.reached e allow (G.src f) <;> by_cases d : G.reached e allow (G.dst f)
    · exact cross (by simp [grad, u, a, d])
    · exact d (advance a other ok (Or.inl ⟨rfl, rfl, by simp [grad, u, a, d]⟩))
    · exact a (advance d other ok (Or.inr ⟨rfl, rfl, by simp [grad, u, a, d]⟩))
    · exact cross (by simp [grad, u, a, d])
  obtain ⟨_, trail⟩ := path
  obtain ⟨z, hs, use, val⟩ := trail.flow
  have zero : z e = 0 := by
    by_contra ne
    exact (use e ne).2.1 rfl
  refine ⟨fun f => if f = e then 1 else z f, ?_, ?_, by simp, ?_⟩
  · intro u
    rw [G.insert_sum z e 1 zero u, val]
    unfold grad
    ring
  · intro f
    by_cases h : f = e
    · simp [h]
    simpa [h] using hs f
  · intro f hf
    simp only [ite_eq_right hf]
    exact fun h => (use f h).2.2

end Net

end BalancedBlocks
