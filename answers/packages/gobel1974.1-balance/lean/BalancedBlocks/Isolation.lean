module

public import BalancedBlocks.Signed

@[expose] public section
open Finset Module Filter
open scoped Classical Topology
noncomputable section

namespace BalancedBlocks

variable {V E C : Type} [Fintype V] [Fintype E] [Fintype C]

omit [Fintype V]

private theorem single_cut (G : Net V E) (e f : E) (u : V → ℝ) (he : G.grad u e = -1)
    (hf : G.grad u f ≠ 0) (hne : f ≠ e)
    (only : ∀ g, g ≠ e → G.grad u g ≠ 0 → g = f) :
    G.signature f = G.signature e := by
  have flux (z : E → ℝ) (hz : z ∈ G.cycles) : z f * G.grad u f = z e := by
    have term : ∑ g ∈ univ.erase e, z g * G.grad u g = z f * G.grad u f := by
      refine sum_eq_single_of_mem f (mem_erase.mpr ⟨hne, mem_univ _⟩) fun g hg hgf => ?_
      have zero : G.grad u g = 0 := by_contra fun h => hgf (only g (mem_erase.mp hg).1 h)
      simp [zero]
    rw [sum_erase_eq_sub (mem_univ e), hz u, he] at term
    linarith
  ext z
  refine ⟨fun ⟨hz, ne⟩ => ⟨hz, ?_⟩, fun ⟨hz, ne⟩ => ⟨hz, ?_⟩⟩
  · rw [← flux z hz]
    exact mul_ne_zero ne hf
  · intro zero
    exact ne (by rw [← flux z hz, zero, zero_mul])

private theorem reroute (G : Net V E) (e : E) {x : E → ℝ} (hx : x ∈ G.cycles)
    (sx : Signed x) (one : x e = 1) :
    ∃ y ∈ G.cycles, Signed y ∧ y e = 1 ∧
      ∀ f, f ≠ e → y f ≠ 0 → G.signature f = G.signature e ∨ x f ≠ y f := by
  apply G.augment e (fun f r => G.signature f = G.signature e ∨ x f ≠ r)
  intro u _ he
  by_contra no
  have bad (f : E) (ne : f ≠ e) (cross : G.grad u f ≠ 0) :
      G.signature f ≠ G.signature e ∧ x f = G.grad u f := by
    have neg : ¬ (G.signature f = G.signature e ∨ x f ≠ G.grad u f) :=
      fun h => no ⟨f, ne, cross, h⟩
    simpa using neg
  have cnt : #((univ.erase e).filter (fun f => G.grad u f ≠ 0)) = 1 := by
    have sum : ∑ f ∈ univ.erase e, x f * G.grad u f = 1 := by
      rw [sum_erase_eq_sub (mem_univ e), hx u, one, he]
      norm_num
    have cast : (↑(#((univ.erase e).filter (fun f => G.grad u f ≠ 0))) : ℝ) = 1 := by
      rw [← sum, card_filter, Nat.cast_sum]
      refine sum_congr rfl fun f hf => ?_
      by_cases c : G.grad u f = 0
      · simp [c]
      have val := (bad f (mem_erase.mp hf).1 c).2
      rcases sx f with z | z | z <;> rw [← val] at c ⊢ <;> norm_num [z] at c <;> norm_num [z]
    exact_mod_cast cast
  obtain ⟨f, eq⟩ := card_eq_one.mp cnt
  have hf : f ∈ (univ.erase e).filter (fun f => G.grad u f ≠ 0) := eq.symm ▸ mem_singleton_self f
  obtain ⟨mem, cross⟩ := mem_filter.mp hf
  have ne := (mem_erase.mp mem).1
  refine (bad f ne cross).1 (single_cut G e f u he cross ne ?_)
  intro g ge nz
  apply mem_singleton.mp
  rw [← eq]
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨ge, mem_univ _⟩, nz⟩

private theorem split_one {a b c : ℝ}
    (ha : a = 0 ∨ a = 1 ∨ a = -1) (hb : b = 0 ∨ b = 1 ∨ b = -1)
    (hc : c = 0 ∨ c = 1 ∨ c = -1) (new : b ≠ 0 → a ≠ b)
    (align : c ≠ 0 → 0 < (1 + 1) * (a + b) * c) : c * (a + b - c) = 0 := by
  rcases hc with rfl | rfl | rfl
  · ring
  all_goals
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      norm_num at new <;> norm_num at align <;> norm_num

/-- A pair of circulations isolates each active signature class. See `thm:isolation`. -/
theorem isolation (G : Net V E) (e : E) (he : ∃ z ∈ G.cycles, z e ≠ 0) :
    ∃ u ∈ G.cycles, ∃ v ∈ G.cycles, ∀ f,
      u f * v f = if G.signature f = G.signature e then 1 else 0 := by
  obtain ⟨z, hz, nz⟩ := he
  obtain ⟨x, hx, sx, xe, _⟩ := G.conformal e hz nz
  obtain ⟨y, hy, sy, ye, avoid⟩ := reroute G e hx sx xe
  have sum := G.cycles.add_mem hx hy
  have sume : (x + y) e ≠ 0 := by norm_num [xe, ye]
  obtain ⟨u, hu, su, ue, align⟩ := G.conformal e sum sume
  refine ⟨u, hu, x + y - u, G.cycles.sub_mem sum hu, fun f => ?_⟩
  by_cases same : G.signature f = G.signature e
  · have vx := G.same_value same hx hu ue
    have vy := G.same_value same hy hu ue
    rcases G.same_sign same hu su ue with p | p <;> norm_num [same, vx, vy, xe, ye, p]
  have ne : f ≠ e := fun h => same (congrArg _ h)
  rw [ite_eq_right same]
  refine split_one (sx f) (sy f) (su f) (fun n => (avoid f ne n).resolve_left same) ?_
  simpa only [Pi.add_apply, xe, ye] using align f ne

end BalancedBlocks
