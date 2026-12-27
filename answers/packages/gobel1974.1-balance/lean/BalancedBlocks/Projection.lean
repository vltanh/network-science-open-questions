module

public import BalancedBlocks.Walk

@[expose] public section
open Finset Module Filter
open scoped Classical Topology
noncomputable section

namespace BalancedBlocks

variable {V E C : Type} [Fintype V] [Fintype E] [Fintype C]

/-- Commute times recover the diagonal of the orthogonal cycle projection. See `thm:projection`. -/
theorem walk_projection (G : Net V E) [Nonempty E] (h : G.Connected) :
    ∃ P, Response G.cycles (fun _ => 1) P ∧
    ∀ e, G.commute e = 2 * (Fintype.card E : ℝ) * (1 - P e e) := by
  let c : ℝ := 2 * (Fintype.card E : ℝ)
  have pos : 0 < c := by unfold c; positivity
  let P : E → E → ℝ := fun e f => (if f = e then 1 else 0) -
    (G.grad (G.hit (G.dst e)) f - G.grad (G.hit (G.src e)) f) / c
  have dot (e : E) (z : E → ℝ) :
      ∑ f, P e f * z f = z e -
      ((∑ f, z f * G.grad (G.hit (G.dst e)) f) -
        (∑ f, z f * G.grad (G.hit (G.src e)) f)) / c := by
    have delta : z e = ∑ f, (if f = e then 1 else 0) * z f := by simp [ite_mul]
    conv_rhs => lhs; rw [delta]
    rw [← sum_sub_distrib, div_eq_mul_inv, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun f _ => by unfold P; ring
  refine ⟨P, fun e => ⟨?_, ?_⟩, ?_⟩
  · intro u
    rw [dot, G.hit_weak h, G.hit_weak h]
    rw [sub_eq_zero, eq_div_iff pos.ne']
    unfold Net.grad c
    ring
  · intro z hz
    simp only [one_mul, dot, hz _, sub_self, zero_div, sub_zero]
  · intro e
    change G.commute e = c * (1 - P e e)
    simp only [P, ite_true, Net.grad, G.self_hit h, Net.commute]
    field_simp
    ring

theorem balanced_response (G : Net V E) [Nonempty E] (h : G.Connected)
    {P : E → E → ℝ} (p : Response G.cycles (fun _ => 1) P) :
    G.Balanced ↔ ∀ e f, P e e = P f f := by
  obtain ⟨Q, q, eq⟩ := walk_projection G h
  obtain rfl := p.ext q (fun _ => one_pos)
  have pos : 0 < 2 * (Fintype.card E : ℝ) := by positivity
  unfold Net.Balanced
  simp_rw [eq, mul_right_inj' pos.ne', sub_right_inj]

theorem positive_diagonal (G : Net V E) [Nonempty E] (h : G.Connected)
    {P : E → E → ℝ} (p : Response G.cycles (fun _ => 1) P)
    (hb : G.Balanced) (hn : G.cycles ≠ ⊥) (e : E) : 0 < P e e := by
  have sq (f : E) : ∑ a, P f a * P f a = P f f := by
    simpa using (p f).2 _ (p f).1
  have nn : 0 ≤ P e e := by rw [← sq]; exact sum_nonneg fun _ _ => mul_self_nonneg _
  refine nn.lt_of_ne fun hz => hn ?_
  refine eq_bot_iff.mpr fun z hz' => ?_
  change z = 0
  funext f
  have v := (sq f).trans (((balanced_response G h p).mp hb f e).trans hz.symm)
  simpa [zero_squares v] using ((p f).2 z hz').symm

theorem balanced_active (G : Net V E) [Nonempty E] (h : G.Connected)
    (hb : G.Balanced) (hn : G.cycles ≠ ⊥) (e : E) : ∃ z ∈ G.cycles, z e ≠ 0 := by
  obtain ⟨P, p, _⟩ := walk_projection G h
  exact ⟨P e, (p e).1, (positive_diagonal G h p hb hn e).ne'⟩

end BalancedBlocks
