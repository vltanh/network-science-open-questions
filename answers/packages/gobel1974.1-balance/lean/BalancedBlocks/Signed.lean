module

public import BalancedBlocks.Trail

@[expose] public section
open Finset Module Filter
open scoped Classical Topology
noncomputable section

namespace BalancedBlocks

variable {V E C : Type} [Fintype V] [Fintype E] [Fintype C]

namespace Net

omit [Fintype V]

variable (G : Net V E)

theorem conformal (e : E) {z : E → ℝ} (hz : z ∈ G.cycles) (nz : z e ≠ 0) :
    ∃ x ∈ G.cycles, Signed x ∧ x e = 1 ∧ ∀ f, f ≠ e → x f ≠ 0 → 0 < z e * z f * x f := by
  apply G.augment e (fun f r => 0 < z e * z f * r)
  intro u _ he
  have pos : 0 < ∑ f ∈ univ.erase e, z e * z f * G.grad u f := by
    rw [sum_erase_eq_sub (mem_univ e)]
    simp only [mul_assoc, ← mul_sum, hz u, he]
    nlinarith [sq_pos_of_ne_zero nz]
  by_contra neg
  refine pos.not_ge (sum_nonpos fun f hf => le_of_not_gt fun h => neg ?_)
  exact ⟨f, (mem_erase.mp hf).1, fun h' => by simp [h'] at h, h⟩

theorem signed_span : G.cycles = Submodule.span ℝ {z | z ∈ G.cycles ∧ Signed z} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ h => h.1)
  let B := Submodule.span ℝ {z | z ∈ G.cycles ∧ Signed z}
  suffices aux : ∀ S : Finset E, ∀ z ∈ G.cycles, (∀ f ∉ S, z f = 0) → z ∈ B from
    fun z hz => aux univ z hz (fun _ h => (h (mem_univ _)).elim)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro z hz hs
    by_cases h : ∀ e, z e = 0
    · rw [show z = 0 from funext h]
      exact B.zero_mem
    push Not at h
    obtain ⟨e, ne⟩ := h
    have mem : e ∈ S := by_contra fun no => ne (hs e no)
    obtain ⟨x, hx, signed, one, aligned⟩ := G.conformal e hz ne
    have sub : z - z e • x ∈ B := by
      refine ih _ (erase_ssubset mem) _ (G.cycles.sub_mem hz (G.cycles.smul_mem _ hx)) ?_
      intro f hf
      by_cases ef : f = e
      · simp [ef, one]
      have zero := hs f (fun m => hf (mem_erase.mpr ⟨ef, m⟩))
      have zero' : x f = 0 := by
        by_contra nz
        have pos := aligned f ef nz
        simp [zero] at pos
      simp [zero, zero']
    have hx' : x ∈ B := Submodule.subset_span ⟨hx, signed⟩
    simpa using B.add_mem sub (B.smul_mem (z e) hx')

theorem same_zero {e f : E} (s : G.signature f = G.signature e) {z : E → ℝ}
    (hz : z ∈ G.cycles) (ze : z e = 0) : z f = 0 := by
  by_contra nz
  have mem : z ∈ G.signature f := ⟨hz, nz⟩
  rw [s] at mem
  exact mem.2 ze

theorem same_sign {e f : E} (s : G.signature f = G.signature e) {z : E → ℝ}
    (hz : z ∈ G.cycles) (sz : Signed z) (one : z e = 1) :
    z f = 1 ∨ z f = -1 := by
  apply (sz f).resolve_left
  intro zero
  have h := G.same_zero s.symm hz zero
  simp [one] at h

theorem same_value {e f : E} (s : G.signature f = G.signature e) {z x : E → ℝ}
    (hz : z ∈ G.cycles) (hx : x ∈ G.cycles) (one : x e = 1) :
    z f = z e * x f := by
  exact sub_eq_zero.mp (G.same_zero s (G.cycles.sub_mem hz (G.cycles.smul_mem (z e) hx))
    (by simp [one]))

end Net

end BalancedBlocks
