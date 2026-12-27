module

public import BalancedBlocks.Recurrence

@[expose] public section
open Finset Module Filter
open scoped Classical Topology
noncomputable section

namespace BalancedBlocks

variable {V E C : Type} [Fintype V] [Fintype E] [Fintype C]

namespace Wheel

variable (σ : Equiv.Perm C)

def seed (i : C) (j : Bool × C) : ℝ :=
  (if j.2 = i then 1 else 0) - (if j.1 then if σ j.2 = i then 1 else 0 else 0)

variable (Z : Submodule ℝ ((Bool × C) → ℝ))
variable (pattern : ∀ z, z ∈ Z ↔ ∀ i, z (true, i) = z (false, i) - z (false, σ i))
include pattern

omit [Fintype C] in
theorem seed_mem (i : C) : seed σ i ∈ Z := (pattern _).mpr fun j => by simp [seed]

theorem template (next : ∀ i, σ i ≠ i) (second : ∀ i, σ (σ i) ≠ i) : Template Z := by
  constructor
  · let Y := Submodule.span ℝ {z | z ∈ Z ∧ Signed z}
    have mem (i : C) : seed σ i ∈ Y := by
      refine Submodule.subset_span ⟨seed_mem σ Z pattern i, fun j => ?_⟩
      unfold seed
      split_ifs <;> norm_num
    refine le_antisymm ?_ (Submodule.span_le.mpr fun _ h => h.1)
    intro z hz
    have eq : z = ∑ i, z (false, i) • seed σ i := by
      funext ⟨b, j⟩
      cases b
      · simp [seed, mul_ite]
      · simp [seed, mul_sub, mul_ite, sum_sub_distrib, (pattern z).mp hz]
    rw [eq]
    exact Y.sum_mem fun i _ => Y.smul_mem _ (mem i)
  · rintro ⟨b, i⟩
    cases b
    · let u : Bool × C → ℝ := fun j => if j.1 then 0 else 1
      have hu : u ∈ Z := (pattern _).mpr fun _ => by simp [u]
      refine ⟨seed σ i, seed_mem σ Z pattern i, u, hu, ?_⟩
      rintro ⟨b, j⟩
      cases b <;> simp [seed, u]
    · refine ⟨seed σ i, seed_mem σ Z pattern i, -seed σ (σ i),
        Z.neg_mem (seed_mem σ Z pattern _), ?_⟩
      rintro ⟨b, j⟩
      by_cases h : j = i
      · subst j
        cases b <;> norm_num [seed, next, (next i).symm]
      have not_next : σ j ≠ σ i := fun e => h (σ.injective e)
      by_cases ne : j = σ i
      · subst j
        cases b <;> norm_num [seed, next, second]
      · cases b <;> simp [seed, h, ne, not_next]

theorem rotate (w : Bool × C → ℝ) (hw : Shape Z w)
    (next : ∀ i, σ i ≠ i) (second : ∀ i, σ (σ i) ≠ i)
    (orbit : ∀ i j : C, ∃ k : ℕ, (⇑σ)^[k] i = j) :
    ∀ d i j, w (d, i) = w (d, j) := by
  let ρ := Equiv.prodCongr (Equiv.refl Bool) σ
  have rotated : Shape Z (w ∘ ρ) := by
    obtain ⟨pos, R, resp, diag⟩ := hw
    refine ⟨fun j => pos _, fun i j => R (ρ i) (ρ j), fun i => ⟨?_, ?_⟩, fun i => diag _⟩
    · exact (pattern _).mpr fun j => (pattern _).mp (resp (ρ i)).1 (σ j)
    · intro z hz
      have back : z ∘ ρ.symm ∈ Z := by
        apply (pattern _).mpr
        intro j
        change z (true, σ.symm j) = z (false, σ.symm j) - z (false, σ.symm (σ j))
        rw [(pattern _).mp hz, σ.apply_symm_apply, σ.symm_apply_apply]
      have h := (resp (ρ i)).2 _ back
      rw [← ρ.sum_comp] at h
      simpa only [Function.comp_apply, ρ.symm_apply_apply] using h
  have unique := shape_unique Z (template σ Z pattern next second) _ _ hw rotated
  intro d i j
  obtain ⟨k, rfl⟩ := orbit i j
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (congrFun unique (d, (⇑σ)^[n] i))

end Wheel

end BalancedBlocks
