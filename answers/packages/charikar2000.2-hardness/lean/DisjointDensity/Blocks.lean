module

public import DisjointDensity.Arithmetic

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

variable {V C : Type}

theorem mem_block [Fintype V] {X : Finset V} {x : Point V} :
    x ∈ block X ↔ x.1 ∈ X := by simp [block]

theorem card_block [Fintype V] (X : Finset V) : #(block X) = #X * width V := by
  rw [block, card_product, card_univ, width]

private theorem erase_bound [DecidableEq V] {A : Finset V} {x : V} {q : ℕ}
    (h : #(A.erase x) ≤ q) : #A ≤ q + 1 := by
  by_cases hx : x ∈ A
  · have := card_erase_add_one hx
    omega
  · rw [erase_eq_of_notMem hx] at h
    omega

private theorem split_bound [Fintype V] (H : Arc V) {S T : Finset (Point V)}
    (h : Disjoint S T) (hc : S ∪ T = univ) {x y : Point V}
    (hx : x ∈ S) (hy : y ∈ T) (he : x.1 = y.1) :
    width V ≤ 2 * missing (build H) S T + 2 := by
  let A := block {x.1}
  have hav (z : Point V) (hz : z ∈ A) : z.1 = x.1 :=
    mem_singleton.mp (mem_block.mp hz)
  have hu : #(A ∩ S) + #(A ∩ T) = width V := by
    have hd : Disjoint (A ∩ S) (A ∩ T) :=
      disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right h)
    rw [← card_union_of_disjoint hd, ← inter_union_distrib_left, hc, inter_univ]
    simp [A, card_block]
  have ht : #(A ∩ T) ≤ missing (build H) S T + 1 := by
    apply erase_bound (x := mate x)
    apply card_le_card_of_injOn (fun z => (x,z))
    · intro z hz
      obtain ⟨hne, hz⟩ := mem_erase.mp hz
      obtain ⟨ha, ht⟩ := mem_inter.mp hz
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hx, ht⟩, ?_⟩
      rintro (⟨h₁, _⟩|⟨_, h₂⟩)
      · exact h₁ (hav z ha).symm
      · exact hne h₂
    · exact fun _ _ _ _ e => congrArg Prod.snd e
  have hs : #(A ∩ S) ≤ missing (build H) S T + 1 := by
    apply erase_bound (x := mate y)
    apply card_le_card_of_injOn (fun z => (z,y))
    · intro z hz
      obtain ⟨hne, hz⟩ := mem_erase.mp hz
      obtain ⟨ha, hs⟩ := mem_inter.mp hz
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hs, hy⟩, ?_⟩
      rintro (⟨h₁, _⟩|⟨_, h₂⟩)
      · exact h₁ ((hav z ha).trans he)
      · exact hne ((mate_mate z).symm.trans (congrArg mate h₂.symm))
    · exact fun _ _ _ _ e => congrArg Prod.fst e
  omega

/-- Every cut with small deficit consists of whole blocks. See `lem:blocks`. -/
theorem blocks (V : Type) [Fintype V] (H : Arc V) (S T : Finset (Point V))
    (h : Disjoint S T) (hc : S ∪ T = univ)
    (hq : 2 * missing (build H) S T + 2 < width V) :
    ∃ X : Finset V, S = block X ∧ T = block Xᶜ := by
  let X := univ.filter fun v => ∃ x ∈ S, x.1 = v
  have hs (x : Point V) : x ∈ S ↔ x.1 ∈ X := by
    refine ⟨fun hx => mem_filter.mpr ⟨mem_univ _, x, hx, rfl⟩, fun hx => ?_⟩
    obtain ⟨y, hy, he⟩ := (mem_filter.mp hx).2
    have hu : x ∈ S ∪ T := hc.symm ▸ mem_univ _
    exact (mem_union.mp hu).resolve_right fun ht =>
      (not_le.mpr hq) (split_bound H h hc hy ht he)
  refine ⟨X, by ext x; rw [mem_block, hs], ?_⟩
  ext x
  rw [mem_block, mem_compl, ← hs]
  have hu : x ∈ S ∪ T := hc.symm ▸ mem_univ _
  exact ⟨fun ht => disjoint_left.mp h.symm ht, fun hn => (mem_union.mp hu).resolve_left hn⟩

private theorem miss_across (H : Arc V) {x y : Point V} (hne : x.1 ≠ y.1) :
    ¬ build H x y ↔ active H x ∧ y = across x := by
  have hm : y ≠ mate x := fun hy => hne (show (mate x).1 = y.1 from congrArg Prod.fst hy.symm)
  simp [build, hne, hm]

/-- The missing arcs of a whole-block partition correspond to signed cut edges. See `lem:cost`. -/
theorem cost (V : Type) [Fintype V] (H : Arc V) (X : Finset V) :
    missing (build H) (block X) (block Xᶜ) = 2 * edges H X Xᶜ := by
  let A := (X ×ˢ Xᶜ).filter fun p => H p.1 p.2
  let D := A ×ˢ (univ : Finset Bool)
  have hd : 2 * edges H X Xᶜ = #D := by
    simp [edges, D, A, mul_comm]
  rw [hd]
  unfold missing
  refine card_bij' (fun p _ => ((p.1.1,p.2.1),p.1.2.2.2))
    (fun p _ => ((p.1.1,p.1.2,none,p.2),(p.1.2,p.1.1,none,p.2))) ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩ hp
    obtain ⟨hh, ht⟩ := mem_filter.mp hp
    obtain ⟨hx, hy⟩ := mem_product.mp hh
    have hn : x.1 ≠ y.1 := fun e => (mem_compl.mp (mem_block.mp hy)) (e ▸ mem_block.mp hx)
    obtain ⟨ha, rfl⟩ := (miss_across H hn).mp ht
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_block.mp hx, mem_block.mp hy⟩, ha.1⟩, mem_univ _⟩
  · rintro ⟨⟨u,v⟩,b⟩ hp
    obtain ⟨hh, ht⟩ := mem_filter.mp (mem_product.mp hp).1
    obtain ⟨hu, hv⟩ := mem_product.mp hh
    have hn : u ≠ v := fun e => mem_compl.mp hv (e ▸ hu)
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_block.mpr hu, mem_block.mpr hv⟩, ?_⟩
    exact (miss_across H hn).mpr ⟨⟨ht, rfl⟩, rfl⟩
  · rintro ⟨x,y⟩ hp
    obtain ⟨hh, ht⟩ := mem_filter.mp hp
    obtain ⟨hx, hy⟩ := mem_product.mp hh
    have hn : x.1 ≠ y.1 := fun e => (mem_compl.mp (mem_block.mp hy)) (e ▸ mem_block.mp hx)
    obtain ⟨ha, rfl⟩ := (miss_across H hn).mp ht
    rcases x with ⟨u,v,z,b⟩
    have he : z = none := ha.2
    simp [across, he]
  · rintro ⟨⟨u,v⟩,b⟩ _
    rfl

end DisjointDensity
