module

public import OddDiameter.Model

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter

variable {V : Type*} [Fintype V] {G : V → Finset V} {x b y z u v w c a : V} {k s n t i j : ℕ}
  {T : Search G x (2*k+1)}

open Search Short

namespace Short.Arms

variable {R : Root T s t b w} (A : Arms R y z a)

include A

lemma model : Nonempty (Triangle.Model G s) := by
  let f : Fin 3 ≃ ↥(OddDiameter.branches G) := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin, Fintype.card_coe, A.branch_count])
  let label := fun i => (f i).val
  have inj : Function.Injective label := fun _ _ h => f.injective (Subtype.ext h)
  have hb : ∀ i, Branch G (label i) := fun i => mem_branches.mp (f i).property
  have path : ∀ e : Triangle.Edge, ∃ p : ℕ → V,
      p 0 ∈ G (label e.val.1) ∧ Run G (p 0) (label e.val.2) s ∧
      p s = label e.val.2 ∧ ∀ i < s, G (p i) = {p (i+1)} := by
    intro e
    have hn : label e.val.1 ≠ label e.val.2 := fun h => e.property (inj h)
    obtain ⟨u, hu, hr⟩ := A.pair (hb _) (hb _) hn
    obtain ⟨p, hp, he, ht⟩ := Triangle.trace_run hr
    exact ⟨p, hp.symm ▸ hu, hp.symm ▸ hr, he, ht⟩
  let p := fun e => Classical.choose (path e)
  have h := fun e => Classical.choose_spec (path e)
  exact ⟨R.hs, label, inj, fun i => (A.all_binary (hb i)).1.1, p, fun e => (h e).1,
    fun e => (h e).2.1, fun e => (h e).2.2.1, fun e => (h e).2.2.2⟩

lemma uniform :
    ∃ f : Triangle.Vertex (2*k/3) ≃ V,
      ∀ u v, v ∈ Triangle.graph (2*k/3) u ↔ f v ∈ G (f u) := by
  obtain ⟨M⟩ := A.model
  have := A.triangle
  have := R.eq
  have := A.order
  rw [show 2*k/3 = s by omega]
  exact M.iso R.h.close (by omega)

end Short.Arms

theorem below_flower_unique (hk : 2 ≤ k) (h : Budget G (2*k+1)) (hm : 2*k+1 < Fintype.card V)
    (hp : size G < Fintype.card V + (Fintype.card V - 3)/k) :
    ∃ f : Triangle.Vertex (2*k/3) ≃ V,
      ∀ u v, v ∈ Triangle.graph (2*k/3) u ↔ f v ∈ G (f u) := by
  obtain ⟨s, t, C, b, hb⟩ := bad_case hk h hm hp
  obtain ⟨c, ⟨x, hx⟩, hc⟩ := binary_terminal C hb
  obtain ⟨T, w, R⟩ := C.root hx
  obtain ⟨y, z, a, A⟩ := R.arms hc
  exact A.uniform

end OddDiameter
