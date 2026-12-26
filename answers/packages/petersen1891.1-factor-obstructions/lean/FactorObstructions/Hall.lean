module

public import FactorObstructions.Packing
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

def Adjacent (G : Graph V E) (v u : V) :=
  ∃ e, G.left e = v ∧ G.right e = u ∨ G.right e = v ∧ G.left e = u

def Independent (G : Graph V E) (S : Finset V) :=
  ∀ v ∈ S, ∀ u ∈ S, ¬ G.Adjacent v u

noncomputable def nbrs (G : Graph V E) (S : Finset V) : Finset V :=
  univ.filter fun u => ∃ v ∈ S, G.Adjacent v u

def DeficiencyCap (G : Graph V E) (k : ℕ) :=
  ∀ S, G.Independent S → S.card ≤ (G.nbrs S).card + k

omit [Fintype V] [Fintype E] in
lemma Adjacent.symm (ha : G.Adjacent v u) : G.Adjacent u v := by
  obtain ⟨e,h⟩ := ha
  exact ⟨e, by tauto⟩

omit [Fintype E] in
lemma mem_nbrs : u ∈ G.nbrs S ↔ ∃ v ∈ S, G.Adjacent v u := by simp [nbrs]

variable {k : ℕ}

omit [Fintype E] in
lemma DeficiencyCap.all (hd : G.DeficiencyCap k) (S : Finset V) :
    S.card ≤ (G.nbrs S).card + k := by
  let T := S \ G.nbrs S
  have hi : G.Independent T := by
    intro v hv u hu ha
    exact (mem_sdiff.mp hu).2 (mem_nbrs.mpr ⟨v,(mem_sdiff.mp hv).1,ha⟩)
  have hs : G.nbrs T ⊆ G.nbrs S \ S := by
    intro u hu
    obtain ⟨v,hv,ha⟩ := mem_nbrs.mp hu
    exact mem_sdiff.mpr ⟨mem_nbrs.mpr ⟨v,(mem_sdiff.mp hv).1,ha⟩,
      fun h => (mem_sdiff.mp hv).2 (mem_nbrs.mpr ⟨u,h,ha.symm⟩)⟩
  have h₁ := hd T hi
  have h₂ := card_le_card hs
  have h₃ := card_sdiff_add_card_inter S (G.nbrs S)
  have h₄ := card_sdiff_add_card_inter (G.nbrs S) S
  rw [inter_comm] at h₄
  unfold T at *
  omega

omit [Fintype E] in
lemma DeficiencyCap.inject (hd : G.DeficiencyCap k) :
    ∃ f : V → V ⊕ Fin k, Function.Injective f ∧
      ∀ v u, f v = .inl u → G.Adjacent v u := by
  let t (v : V) := (univ.filter (G.Adjacent v)).disjSum (univ : Finset (Fin k))
  have hall (S : Finset V) : S.card ≤ (S.biUnion t).card := by
    rcases S.eq_empty_or_nonempty with rfl|⟨v,hv⟩
    · simp
    have he : S.biUnion t = (G.nbrs S).disjSum (univ : Finset (Fin k)) := by
      ext i
      cases i with
      | inl u => simp [mem_biUnion,t,mem_nbrs]
      | inr a => simp [mem_biUnion,t]; exact ⟨v,hv⟩
    rw [he,card_disjSum,card_univ,Fintype.card_fin]
    exact hd.all S
  obtain ⟨f,hf,ht⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  refine ⟨f,hf,fun v u he => ?_⟩
  have h := ht v
  rw [he] at h
  exact (mem_filter.mp (inl_mem_disjSum.mp h)).2

omit [Fintype E] in
lemma DeficiencyCap.witness (hd : G.DeficiencyCap k) :
    ∃ T : Finset V, ∃ f : T → V, ∃ a : T → E,
      Fintype.card V ≤ Fintype.card ↥T + k ∧ Function.Injective f ∧
      ∀ i, (G.left (a i) = i.val ∧ G.right (a i) = f i) ∨
        (G.right (a i) = i.val ∧ G.left (a i) = f i) := by
  obtain ⟨g,hg,ha⟩ := hd.inject
  let T := univ.filter fun v => ∃ u, g v = .inl u
  choose f hf using fun i : T => (mem_filter.mp i.property).2
  choose a he using fun i : T => ha i.val (f i) (hf i)
  refine ⟨T,f,a,?_,?_,he⟩
  · have hs : Tᶜ.image g ⊆ (univ : Finset (Fin k)).image (Sum.inr : _ → V ⊕ Fin k) := by
      intro y hy
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      cases hx : g v with
      | inl u => exact (mem_compl.mp hv (mem_filter.mpr ⟨mem_univ _,u,hx⟩)).elim
      | inr i => exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    have hle := (card_le_card hs).trans card_image_le
    rw [card_image_of_injective _ hg,card_univ,Fintype.card_fin] at hle
    rw [Fintype.card_coe]
    have := card_add_card_compl T
    omega
  intro i j hij
  exact Subtype.ext (hg ((hf i).trans ((congrArg Sum.inl hij).trans (hf j).symm)))

end FactorObstructions.Graph
