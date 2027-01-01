module

public import CliqueSubdivisions.BranchGraph

@[expose] public section

namespace CliqueSubdivisions.Bare

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Simplicity Branch

/-- A probability estimate for a length-limited router in the pairing transfers
to the original graph on the specified degree event. -/
theorem short_router_bound (B L n : ℕ) (p : ℝ) (hp : 0 ≤ p)
    (w : EdgeSet n → ℝ) (hw : ∀ S, 0 ≤ w S) (hw₁ : ∑ S, w S = 1)
    (hc : ∀ S T, S.card = T.card → w S = w T)
    (P : EdgeSet n → Prop)
    (hs : ∀ S, P S → 32 ≤ coreSize S ∧ 160*coreCost S ≤ coreSize S)
    (h : ∀ (s m : ℕ) (v : Word s m) (S : EdgeSet n), P S → Branch.Records v S →
      avg (fun π => bit (¬ Nonempty (Router (wordGraph v π) B L))) ≤ p) :
    prob w (fun S => P S ∧ ¬ Nonempty (Router (host S) B L)) ≤ 16*p := by
  refine event_probability hp w hw hw₁ hc (fun _ hP => hs _ hP.1) ?_
  intro A m v S hS hv
  refine (avg_mono ?_).trans (h _ m v S hS.1 hv)
  intro π
  apply bit_mono
  rintro ⟨hu,T,ha,ht,_,hn⟩ ⟨R⟩
  have hr : Realizes A (within A T) (v ∘ π.symm) := ht.symm ▸ read_realizes hu.1
  have hrec := records_of_shuffle ha hr hu
  exact hn (lift_router (name_inj A) (fun x y => (word_adj hr x y).mp)
    (fun d => (word_supply hr hrec d).le) R)

end

end CliqueSubdivisions.Bare
