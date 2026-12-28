module

public import BipartiteWalk.Completion

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace BipartiteWalk

variable {V : Type} [LinearOrder V] {c : V → Bool} {s : Finset V}
  {p : V → V} {x y z a b u v : V} [Fintype V]

lemma weighted (hx : x ∈ s) {l : List (Step V)} {f : State V} (h : Legal c s x l f)
    (d : State V → ℕ) (w : (V → V) → ℕ) (hd : ∀ g ∈ decorated c s x, d g = w g.1) :
    flow c s x d l f = slots c s x l * w (rebuild l f.1) := by
  induction l generalizing s x d w with
  | nil =>
    rw [Legal] at h
    rw [flow,slots,rebuild,one_mul,hd f h]
  | cons e l ih =>
    rw [Legal] at h
    rw [flow,slots,rebuild]
    refine (ih (mem_insert_self ..) h.2 _
      (fun q ↦ #(spare c s x e.1) * w (Function.update q e.2.2 e.2.1)) ?_).trans (by ring)
    intro g hg
    rw [← multiplicity hx h.1 hg]
    apply sum_const_nat
    intro t ht
    obtain ⟨hmem,he,hg⟩ := mem_filter.mp ht
    obtain ⟨hpar,hcap⟩ := (transport (c := c) hx).2.2 t hmem
    change (advance c s x t).2.1.1 = _ at hcap
    rw [hg,he] at hcap
    rw [he] at hpar
    rw [hd _ (mem_product.mp hmem).1,hcap,close,Function.update_idem,
      Function.update_eq_self_iff.mpr hpar.symm]

/-- All histories with given labelled discoveries and final state reconstruct one forest.
Their multiplicity is the product of the spare alphabet sizes. `thm:transcript` -/
theorem transcript {V : Type} [LinearOrder V] [Fintype V] {c : V → Bool}
    {s : Finset V} {x : V} (hx : x ∈ s)
    {l : List (Step V)} {f : State V} (h : Legal c s x l f) (w : (V → V) → ℕ) :
    flow c s x (fun g ↦ w g.1) l f = slots c s x l * w (rebuild l f.1) := by
  exact weighted hx h _ w (fun _ _ ↦ rfl)

end BipartiteWalk
