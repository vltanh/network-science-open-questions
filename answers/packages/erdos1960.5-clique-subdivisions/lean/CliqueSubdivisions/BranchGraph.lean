module

public import CliqueSubdivisions.BranchAverage
public import CliqueSubdivisions.BranchWord

@[expose] public section

namespace CliqueSubdivisions.Bare.Branch

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Arms Simplicity Pivot

variable {m n s B : ℕ} {A : Finset (Fin n)} {S : EdgeSet n}

variable {L : ℕ} {π : Shuffle m} {v : Word A.card m}

/-- The graph of a simple pairing is the induced graph on its core labels. -/
lemma word_adj (hr : Realizes A (within A S) (v ∘ π.symm)) (x y : Fin A.card) :
    (wordGraph v π).Adj x y ↔ (host S).Adj (name A x) (name A y) := by
  constructor
  · rintro ⟨_,i,hx,hy⟩
    apply host_mono (show within A S ⊆ S from filter_subset _ S)
    exact (realized_adj hr _ _).mpr ⟨π i,by simp [hx],congrArg (name A) hy⟩
  intro h
  have ht : name A y ∈ nbr (host (within A S)) A (name A x) := by
    rw [internal_neighbors _ _ (name_mem A x)]
    exact (nbr_mem _ _ _ _).mpr ⟨name_mem A y,h⟩
  obtain ⟨i,hx,hy⟩ := (realized_adj hr _ _).mp (mem_filter.mp ht).2
  refine ⟨fun he => h.ne (congrArg _ he),π.symm i,name_inj A hx,?_⟩
  rw [mate,π.apply_symm_apply]
  exact name_inj A hy

lemma word_degree (hr : Realizes A (within A S) (v ∘ π.symm)) (x : Fin A.card) :
    deg (wordGraph v π) x = freq v x := by
  rw [← show freq (v ∘ π.symm) x = freq v x from freq_change π v x,
    realized_degree hr, internal_neighbors _ _ (name_mem A x),deg]
  apply card_bij (fun y _ => name A y)
  · intro y hy
    exact mem_filter.mpr ⟨name_mem A y,(word_adj hr _ _).mp (mem_filter.mp hy).2⟩
  · exact fun _ _ _ _ he => name_inj A he
  intro u hu
  obtain ⟨hu,he⟩ := mem_filter.mp hu
  obtain ⟨y,rfl⟩ := name_surj hu
  exact ⟨y,mem_filter.mpr ⟨mem_univ _,(word_adj hr _ _).mpr he⟩,rfl⟩

lemma word_supply (hr : Realizes A (within A S) (v ∘ π.symm))
    (h : Records v S) (d : ℕ) :
    supply (host S) d = supply (wordGraph v π) d := by
  have hc : core (wordGraph v π) = univ := eq_univ_iff_forall.mpr fun x =>
    subset_core (S := univ) (fun i _ => (h.low i).trans_eq (word_degree hr i).symm)
      (mem_univ x)
  rw [h.supply_eq,supply,hc,heavy]
  exact congrArg card (filter_congr fun i _ => by rw [← word_degree hr i,deg])

lemma lift_router {G : SimpleGraph (Fin s)} {H : SimpleGraph (Fin n)} {ι : Fin s → Fin n}
    (hi : Function.Injective ι) (he : ∀ x y, G.Adj x y → H.Adj (ι x) (ι y))
    (hs : ∀ d, supply H d ≤ supply G d) (R : Router G B L) : Nonempty (Router H B L) := by
  let label := Function.extend ι R.label (fun _ => none)
  have hel (x) : label (ι x) = R.label x := hi.extend_apply _ _ _
  refine ⟨⟨⟨ι ∘ R.root,hi.comp R.root.injective⟩,R.cap,
    fun i d h => R.enough i d (h.trans_le (hs _)),label,fun i => (hel _).trans (R.free i),?_⟩⟩
  intro i j hij a b ha hb
  obtain ⟨p,hp⟩ := R.link i j hij a b ha hb
  refine ⟨⟨p.len,p.pos,p.bound,ι ∘ p.atStep,congrArg ι p.start,congrArg ι p.finish,
    fun _ ht => he _ _ (p.adj _ ht),fun _ _ hx hy h => p.inj _ _ hx hy (hi h)⟩,?_⟩
  rintro _ ⟨t,h₀,h₁,rfl⟩
  change label (ι (p.atStep t)) = _ ∨ label (ι (p.atStep t)) = _
  rw [hel]
  exact hp _ ⟨t,h₀,h₁,rfl⟩

end

end CliqueSubdivisions.Bare.Branch
