module

public import CliqueSubdivisions.BranchAverage
public import CliqueSubdivisions.BranchPath

@[expose] public section

namespace CliqueSubdivisions.Bare.Branch

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Arms Simplicity Pivot

variable {m n s B k : ℕ} {v : Word s m} {A : Finset (Fin n)} {S : EdgeSet n}

def failure (B k : ℕ) (S : EdgeSet n) :=
  ready B k S ∧ ¬ ∃ L, Nonempty (Router (host S) B L)

/-- The same injection of the highest degrees serves for every graph
whose internal word is this shuffle. -/
lemma root_router {v : Word A.card m} {π : Shuffle m} {ρ : Fin B ↪ Fin A.card}
    {r : Port (freq v ∘ ρ) → Slot m} (hd : ∀ i, 3 ≤ freq v (ρ i))
    (hr : ∀ i d, i.val < (heavy v d).card → d ≤ freq v (ρ i))
    (he : ∀ a, v (r a) = ρ a.1) (hb : Branches B v r (branches v))
    (hg : Routed v r (compressed v π)) (ha : verts S = A)
    (hw : Realizes A (within A S) (v ∘ π.symm)) :
    Nonempty (Router (host S) B n) := by
  have hedge (i : Slot m) :
      (host S).Adj (name A (v i)) (name A (v (mate π i))) :=
    host_mono (filter_subset _ S) ((realized_adj hw _ _).mpr ⟨π i,by simp,rfl⟩)
  have hl := routed_labels (G := fun x y => (host S).Adj (name A x) (name A y))
    (through_seam v) (mate_mate π) hedge hb.separate
    (fun a => (branch_iff v _).mp (hb.here a)) hg
  rw [show v ∘ r = fun a : Port (freq v ∘ ρ) => ρ a.1 from funext he] at hl
  refine ports_router (d := freq v ∘ ρ) (name_inj A) ρ hd ?_ hl
  intro i d ht
  have hfreq : freq (v ∘ π.symm) = freq v := funext (freq_change π v)
  have hc := heavy_supply ha hw d
  rw [heavy,hfreq] at hc
  exact hr i _ (ht.trans_eq hc.symm)

lemma shuffle_bound (hk : 65536*(B+1)^4 ≤ k) (v : Word A.card m)
    (h : ready B k S) (hs : Records v S) :
    avg (fun π => bit (wordEvent (failure B k) A (v ∘ π.symm))) ≤ risk B k := by
  obtain ⟨hu,_,_,h₃,hB⟩ := h
  have hh := hs.max_degree hB
  obtain ⟨ρ,hr⟩ := sorted_roots (h₃.trans_eq (hs.supply_eq 3))
  have hd (i) : 3 ≤ freq v (ρ i) := hr i 3 ((i.isLt.trans_le h₃).trans_eq (hs.supply_eq 3))
  obtain ⟨r,he,hb⟩ := allocate_ports hs.low hh ρ hd
  have hcard := port_count (d := freq v ∘ ρ) (fun _ => hh _)
  have hlarge := (hu.trans_eq hs.total).trans (branches_bound hs.low (sum_extra v hs.low))
  rw [avg,div_le_iff₀ (by positivity),mass_eq,mul_comm,← card_univ]
  refine (mass_mono ?_).trans (search hk hlarge hcard (law_branches v) hb)
  rintro π _ ⟨hw,T,ha,ht,_,hn⟩ hg
  have hw' : Realizes A (within A T) (v ∘ π.symm) := ht.symm ▸ read_realizes hw.1
  exact hn ⟨n,root_router hd hr he hb hg ha hw'⟩

end

end CliqueSubdivisions.Bare.Branch
