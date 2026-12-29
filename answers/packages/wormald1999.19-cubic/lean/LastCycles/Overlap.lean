module

public import LastCycles.Witness

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {V : Type} {n d l r t i I y : ℕ} {G J : Graph V}
  {x h : ℝ} {v w : V}
variable {L : List ℕ} {S : ℝ} {p : Fin l ↪ V}
open Filter Topology
variable {A : Type} {m k : ℕ} {q : Fin m ↪ V} {f : A ↪ V}
  {E : Finset (V × V)} {T : Finset V}

def vertices [Fintype A] (f : A ↪ V) := univ.map f

def arrow (p : Fin l ↪ V) (i : Fin l) := (p i,p (finRotate l i))

def arrows (p : Fin l ↪ V) := univ.image (arrow p)

def along (p : Fin l ↪ V) (v w : V) : Prop :=
  (v,w) ∈ arrows p ∨ (w,v) ∈ arrows p

def newcomers (p : Fin l ↪ V) (q : Fin m ↪ V) :=
  (arrows q).filter fun e => ¬ along p e.1 e.2

def cross [Fintype A] (p : Fin l ↪ V) (f : A ↪ V) := ∃ i, p i ∈ vertices f

lemma mem_vertices [Fintype A] {f : A ↪ V} :
    v ∈ vertices f ↔ ∃ a, f a = v := by simp [vertices]

lemma in_vertices [Fintype A] (f : A ↪ V) (a : A) : f a ∈ vertices f :=
  mem_vertices.mpr ⟨a,rfl⟩

lemma vertex_size (p : Fin l ↪ V) : #(vertices p) = l := by simp [vertices]

lemma cross_iff [Fintype A] : cross p f ↔ ∃ i a, p i = f a := by
  simp only [cross,mem_vertices,eq_comm]

lemma cross_rev (h : cross p q) : cross q p := by
  obtain ⟨i,j,h⟩ := cross_iff.mp h
  exact cross_iff.mpr ⟨j,i,h.symm⟩

lemma mem_arrows {e : V × V} :
    e ∈ arrows p ↔ ∃ a, arrow p a = e := by simp [arrows]

lemma arrow_size (p : Fin l ↪ V) : #(arrows p) = l := by
  rw [arrows,card_image_of_injective _ (fun _ _ h => p.injective (congrArg Prod.fst h)),
    card_univ,Fintype.card_fin]

lemma arrow_step (p : Fin l ↪ V) (i : Fin l) :
    along p (p i) (p (finRotate l i)) := Or.inl (mem_arrows.mpr ⟨i,rfl⟩)

lemma along_rev (h : along p v w) : along p w v := h.symm

lemma along_start (h : along p v w) : v ∈ vertices p := by
  rcases h with h|h <;> obtain ⟨i,hi⟩ := mem_arrows.mp h
  · exact mem_vertices.mpr ⟨i,congrArg Prod.fst hi⟩
  exact mem_vertices.mpr ⟨finRotate l i,congrArg Prod.snd hi⟩

lemma arrows_oriented (hl : 3 ≤ l) (p : Fin l ↪ V) : oriented (arrows p) := by
  intro e h hh
  obtain ⟨i,rfl⟩ := mem_arrows.mp h
  obtain ⟨j,hj⟩ := mem_arrows.mp hh
  have h₁ : j = finRotate l i := p.injective (congrArg Prod.fst hj)
  have h₂ : finRotate l j = i := p.injective (congrArg Prod.snd hj)
  exact nxt_twice_ne hl ((0:Fin 1),i) (Prod.ext rfl (by rw [h₁] at h₂; exact h₂))

lemma newcomers_disjoint (p : Fin l ↪ V) (q : Fin m ↪ V) :
    Disjoint (arrows p) (newcomers p q) :=
  disjoint_left.mpr fun _ h hg => (mem_filter.mp hg).2 (Or.inl h)

lemma both_oriented (hl : 3 ≤ l) (hm : 3 ≤ m) (p : Fin l ↪ V) (q : Fin m ↪ V) :
    oriented (arrows p ∪ newcomers p q) := by
  intro e he hh
  rcases mem_union.mp he with h|h <;> rcases mem_union.mp hh with h'|h'
  · exact arrows_oriented hl p e h h'
  · exact (mem_filter.mp h').2 (Or.inr h)
  · exact (mem_filter.mp h).2 (Or.inr h')
  exact arrows_oriented hm q e (mem_filter.mp h).1 (mem_filter.mp h').1

lemma arrows_support [Fintype V] (hp : p ∈ roots l G) :
    supports (vertices p) G (arrows p) := by
  intro e he
  obtain ⟨i,rfl⟩ := mem_arrows.mp he
  exact ⟨in_vertices p i,in_vertices p _,root_edge hp i⟩

lemma both_support [Fintype V] (hp : p ∈ roots l G) (hq : q ∈ roots m G) :
    supports (vertices p ∪ vertices q) G (arrows p ∪ newcomers p q) := by
  intro e he
  rcases mem_union.mp he with h|h
  · obtain ⟨u,v,w⟩ := arrows_support hp e h
    exact ⟨mem_union_left _ u,mem_union_left _ v,w⟩
  obtain ⟨u,v,w⟩ := arrows_support hq e (mem_filter.mp h).1
  exact ⟨mem_union_right _ u,mem_union_right _ v,w⟩

lemma outside_sources (p : Fin l ↪ V) (q : Fin m ↪ V) :
    vertices q \ vertices p ⊆ (newcomers p q).image Prod.fst := by
  intro v h
  obtain ⟨hv,hv'⟩ := mem_sdiff.mp h
  obtain ⟨i,rfl⟩ := mem_vertices.mp hv
  exact mem_image.mpr ⟨arrow q i,mem_filter.mpr
    ⟨mem_arrows.mpr ⟨i,rfl⟩,fun h => hv' (along_start h)⟩,rfl⟩

variable [Fintype V]

lemma newcomers_exact (hg : thin k G) (hk : l+m ≤ k) (hl : 3 ≤ l) (hm : 3 ≤ m)
    (hp : p ∈ roots l G) (hq : q ∈ roots m G) :
    vertices q \ vertices p = (newcomers p q).image Prod.fst := by
  apply eq_of_subset_of_card_le (outside_sources p q)
  have h₀ := (card_union_le (vertices p) (vertices q)).trans
    ((congrArg₂ (· + ·) (vertex_size p) (vertex_size q)).le.trans hk)
  have h := hg _ h₀ _ (both_oriented hl hm p q) (both_support hp hq)
  rw [card_union_of_disjoint (newcomers_disjoint p q),arrow_size,union_comm,
    ← card_sdiff_add_card_eq_card (show vertices p ⊆ vertices q ∪ vertices p from subset_union_right)] at h
  rw [union_sdiff_right,vertex_size] at h
  exact card_image_le.trans (by omega)

lemma along_overlap (hg : thin k G) (hk : l+m ≤ k) (hl : 3 ≤ l) (hm : 3 ≤ m)
    (hp : p ∈ roots l G) (hq : q ∈ roots m G) (hc : cross q p) :
    ∀ j, along p (q j) (q (finRotate m j)) := by
  have h (j : Fin m) (hj : q j ∈ vertices p) : along p (q j) (q (finRotate m j)) := by
    by_contra he
    have ha : arrow q j ∈ newcomers p q :=
      mem_filter.mpr ⟨mem_arrows.mpr ⟨j,rfl⟩,he⟩
    have ht : q j ∈ (newcomers p q).image Prod.fst := mem_image.mpr ⟨_,ha,rfl⟩
    rw [← newcomers_exact hg hk hl hm hp hq] at ht
    exact (mem_sdiff.mp ht).2 hj
  obtain ⟨i,hi⟩ := hc
  exact fun j => h j (cycle_induction (fun j => q j ∈ vertices p) i hi
    (fun a ha => along_start (along_rev (h a ha))) j)

lemma subset_overlap (hg : thin k G) (hk : l+m ≤ k) (hl : 3 ≤ l) (hm : 3 ≤ m)
    (hp : p ∈ roots l G) (hq : q ∈ roots m G) (hc : cross q p) :
    vertices q ⊆ vertices p := by
  intro v hv
  obtain ⟨i,rfl⟩ := mem_vertices.mp hv
  exact along_start (along_overlap hg hk hl hm hp hq hc i)

lemma length_overlap (hg : thin k G) (hk : l+m ≤ k) (hl : 3 ≤ l) (hm : 3 ≤ m)
    (hp : p ∈ roots l G) (hq : q ∈ roots m G) (hc : cross q p) :
    m = l := by
  have h₁ := subset_overlap hg hk hl hm hp hq hc
  have h₂ := subset_overlap hg (by omega : m+l ≤ k) hm hl hq hp (cross_rev hc)
  rw [← vertex_size p,← vertex_size q,Subset.antisymm h₁ h₂]

end LastCycles
