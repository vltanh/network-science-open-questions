module

public import FactorObstructions.Project
public import FactorObstructions.Ports
public import FactorObstructions.Parity

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

/-- Rounding with all cut inequalities. The labels of parallel edges
remain distinct throughout the perfect matching reduction. -/
theorem Feasible.round (h : G.Feasible x) (hg : G.Loopless) (w : E → ℝ) :
    ∃ M, G.Packing M ∧ weight w x ≤ ∑ e ∈ M, w e := by
  obtain ⟨N,hm,hs⟩ := (Gadget.fractional hg h).integral (Gadget.cost w)
  exact ⟨Gadget.project N,Gadget.packing hg hm,Gadget.gain G x w N hs⟩

theorem packing_max (hg : G.Loopless) (w : E → ℝ) :
    ∃ M, G.Packing M ∧ ∀ x, G.Feasible x → weight w x ≤ ∑ e ∈ M, w e := by
  let F := (univ : Finset E).powerset.filter G.Packing
  have hf (M) : M ∈ F ↔ G.Packing M := by simp [F]
  have h0 : G.Packing ∅ := fun v => .inl (by simp)
  obtain ⟨M,hm,hb⟩ := exists_max_image F (fun N => ∑ e ∈ N, w e)
    ⟨∅,(hf _).mpr h0⟩
  refine ⟨M,(hf _).mp hm,?_⟩
  intro x hx
  obtain ⟨N,hn,hs⟩ := hx.round hg w
  exact hs.trans (hb _ ((hf _).mpr hn))

end FactorObstructions.Graph
