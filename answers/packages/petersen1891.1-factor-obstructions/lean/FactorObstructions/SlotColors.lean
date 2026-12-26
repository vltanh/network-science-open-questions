module

public import FactorObstructions.Frame
public import FactorObstructions.Regions

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

namespace Frame

open Gadget Barrier

variable {I : Type*} [Fintype I] {f : Nodes V E → Option I} {i j : I} {b k : Bool}

noncomputable def diff (f : Nodes V E → Option I) : Finset V :=
  univ.filter fun v => f (slot v false) ≠ f (slot v true)

noncomputable def both (f : Nodes V E → Option I) : Finset V :=
  univ.filter fun v => f (slot v false) = none

noncomputable def zone (f : Nodes V E → Option I) (i : I) : Finset V :=
  univ.filter fun v => f (slot v false) = some i ∧ f (slot v true) = some i

omit [Fintype E] [Fintype I] in
lemma mem_diff : v ∈ diff f ↔ f (slot v false) ≠ f (slot v true) := by simp [diff]

omit [Fintype E] [Fintype I] in
lemma mem_both : v ∈ both f ↔ f (slot v false) = none := by simp [both]

omit [Fintype E] [Fintype I] in
lemma mem_zone : v ∈ zone f i ↔ f (slot v false) = some i ∧ f (slot v true) = some i :=
  by simp [zone]

lemma port_iff (hf : Normal (frame G) f) (e : E) (b : Bool) :
    owner G e b ∈ diff f ↔ f (port e b) = none := by
  rw [mem_diff]
  refine ⟨fun hn => ?_,fun h => (deleted hf e b h).2⟩
  by_contra hp
  have hi (j) : f (slot (owner G e b) j) ≠ none := by
    intro h
    exact hn ((twins hf _ _ _ h).trans (twins hf _ _ _ h).symm)
  have he (j) := (hf.agrees _ _ (link_adj G e b j)).resolve_left (hi j) |>.resolve_left hp
  exact hn ((he false).trans (he true).symm)

lemma independent (hf : Normal (frame G) f) : G.Independent (diff f) := by
  rintro v hv u hu ⟨e,ha⟩
  have hn : ¬ (G.left e ∈ diff f ∧ G.right e ∈ diff f) := by
    rintro ⟨hl,hr⟩
    exact (deleted hf e false ((port_iff hf _ false).mp hl)).1 ((port_iff hf _ true).mp hr)
  rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hn ⟨hv,hu⟩
  exact hn ⟨hu,hv⟩

lemma zone_port (hf : Normal (frame G) f) (e : E) (b : Bool)
    (hv : owner G e b ∈ zone f i) : f (port e b) = some i := by
  obtain ⟨hl,hr⟩ := mem_zone.mp hv
  have hn : owner G e b ∉ diff f := fun h => mem_diff.mp h (hl.trans hr.symm)
  have hp := mt (port_iff hf e b).mpr hn
  have he := hf.agrees _ _ (link_adj G e b false)
  rw [hl] at he
  exact ((he.resolve_left (by simp)).resolve_left hp).symm

lemma regions (hf : Normal (frame G) f) : G.Regions (diff f) (both f) (zone f) := by
  refine ⟨independent hf,?_,?_,?_,?_,?_⟩
  · intro v ha hb
    have hn := mem_both.mp hb
    exact mem_diff.mp ha (hn.trans (twins hf _ _ _ hn).symm)
  · intro i v hv
    obtain ⟨hl,hr⟩ := mem_zone.mp hv
    simp [mem_diff,mem_both,hl,hr]
  · intro i j v hv hu
    exact Option.some.inj ((mem_zone.mp hv).1.symm.trans (mem_zone.mp hu).1)
  · intro v
    by_cases hn : f (slot v false) = f (slot v true)
    · cases hh : f (slot v false) with
      | none => exact .inr (.inl (mem_both.mpr hh))
      | some i => exact .inr (.inr ⟨i,mem_zone.mpr ⟨hh,hn.symm.trans hh⟩⟩)
    exact .inl (mem_diff.mpr hn)
  intro i j e hl hr
  have he := hf.agrees _ _ (pair_adj G e)
  rw [zone_port hf _ false hl,zone_port hf _ true hr] at he
  simpa using he

end Frame

end FactorObstructions.Graph
