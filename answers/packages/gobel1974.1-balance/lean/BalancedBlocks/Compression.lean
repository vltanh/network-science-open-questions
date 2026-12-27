module

public import BalancedBlocks.Isolation

@[expose] public section
open Finset Module Filter
open scoped Classical Topology
noncomputable section

namespace BalancedBlocks

variable {V E C : Type} [Fintype V] [Fintype E] [Fintype C]

def liftRows (a : E → C) (s : E → ℝ) : (C → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun z e := s e * z (a e)
  map_add' := by intros; ext; simp [mul_add]
  map_smul' := by intros; ext; simp [mul_left_comm]

private def restrictRows (r : C → E) : (E → ℝ) →ₗ[ℝ] (C → ℝ) where
  toFun z i := z (r i)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

omit [Fintype V] [Fintype C] in
private theorem orient (G : Net V E) (active : ∀ e, ∃ z ∈ G.cycles, z e ≠ 0)
    (a : E → C) (r : C → E) (inv : ∀ i, a (r i) = i)
    (tag : ∀ e f, a e = a f ↔ G.signature e = G.signature f) :
    ∃ s : E → ℝ, (∀ e, s e ^ 2 = 1) ∧
      ∀ z ∈ G.cycles, liftRows a s (restrictRows r z) = z := by
  have signed (i : C) : ∃ z ∈ G.cycles, Signed z ∧ z (r i) = 1 := by
    obtain ⟨z, hz, nz⟩ := active (r i)
    obtain ⟨x, hx, sx, val, _⟩ := G.conformal _ hz nz
    exact ⟨x, hx, sx, val⟩
  choose x hx sx one using signed
  have same (e : E) := (tag e (r (a e))).mp (inv _).symm
  refine ⟨fun e => x (a e) e, fun e => ?_, ?_⟩
  · rcases G.same_sign (same e) (hx _) (sx _) (one _) with v | v <;> norm_num [v]
  · intro z hz
    funext e
    change x (a e) e * z (r (a e)) = z e
    rw [mul_comm, ← G.same_value (same e) hz (hx _) (one _)]

omit [Fintype V] [Fintype C] in
private theorem reduced (G : Net V E) (active : ∀ e, ∃ z ∈ G.cycles, z e ≠ 0)
    (r : C → E) (tag : ∀ i j, G.signature (r i) = G.signature (r j) ↔ i = j) :
    Template (G.cycles.map (restrictRows r)) := by
  constructor
  · refine le_antisymm ?_ (Submodule.span_le.mpr fun _ h => h.1)
    conv_lhs => rw [G.signed_span, Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨z, ⟨hz, sz⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, fun i => sz (r i)⟩
  · intro i
    obtain ⟨u, hu, v, hv, prod⟩ := isolation G (r i) (active _)
    refine ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, fun j => ?_⟩
    change u (r j) * v (r j) = _
    simp [prod, tag]

/-- An active network has a template with its signature classes as colours. See `thm:compression`. -/
theorem compression (G : Net V E) [Nonempty V] (h : G.Connected)
    (active : ∀ e, ∃ z ∈ G.cycles, z e ≠ 0) :
    ∃ (k : ℕ) (Z : Submodule ℝ (Fin k → ℝ)) (a : E → Fin k) (s : E → ℝ),
      Template Z ∧ Drawing G Z a s ∧ ∀ e f, a e = a f ↔ G.signature e = G.signature f := by
  let : Fintype (Set.range G.signature) := Fintype.ofFinite _
  let idx := Fintype.equivFin (Set.range G.signature)
  let a := idx ∘ Set.rangeFactorization G.signature
  have onto : Function.Surjective a := idx.surjective.comp Set.rangeFactorization_surjective
  have tag (e f : E) : a e = a f ↔ G.signature e = G.signature f := by
    change idx _ = idx _ ↔ _
    rw [idx.injective.eq_iff, Subtype.ext_iff]
    rfl
  obtain ⟨r, inv⟩ := onto.hasRightInverse
  have rep (i j) : G.signature (r i) = G.signature (r j) ↔ i = j := by
    rw [← tag, inv, inv]
  obtain ⟨s, signs, back⟩ := orient G active a r inv tag
  let Z := G.cycles.map (restrictRows r)
  have localFlow : ∀ y ∈ Z, liftRows a s y ∈ G.cycles := by
    rintro _ ⟨z, hz, rfl⟩
    rwa [back z hz]
  have all : Z.map (liftRows a s) = G.cycles := by
    refine le_antisymm ?_ fun z hz => ⟨_, ⟨z, hz, rfl⟩, back z hz⟩
    rintro _ ⟨y, hy, rfl⟩
    exact localFlow y hy
  have dim : finrank ℝ Z = finrank ℝ G.cycles := by
    refine le_antisymm (Submodule.finrank_map_le _ _) ?_
    conv_lhs => rw [← all]
    exact Submodule.finrank_map_le _ _
  refine ⟨_, Z, a, s, reduced G active r rep, ⟨onto, signs, ?_, localFlow⟩, tag⟩
  rw [dim, rank_formula G h]

end BalancedBlocks
