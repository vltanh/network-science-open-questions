module

public import FourSets.Incidences
public import FourSets.Tiles

@[expose] public section

namespace FourSets

open Finset
variable {V W X T A B C D F S U : Pts} {E G H M R L : Fam} {x y z t b m k p : ℕ}

namespace Dual

/-- Exchanging a paired edge with the common unmatched edge. -/
private theorem front_swap (hu : Uniform V (insert A (insert B M) ∪ G))
    (hd : Sparse V (insert A (insert B M) ∪ G))
    (h : Pairs M p) (hs : Disjoint M G) (ne : A ≠ B)
    (ha : A ∉ M ∪ G) (hb : B ∉ M ∪ G) (_adj : Meets A B)
    (hm : Maximum (insert A (insert B M) ∪ G) (p+1))
    (he : Sharp V (insert A (insert B M) ∪ G))
    (hc : C ∈ G) (h₁ : Meets A C) (h₂ : Meets B C) :
    B ⊆ A ∪ C := by
  let G' := insert B (G.erase C)
  have eq : insert A (insert C M) ∪ G' = insert A (insert B M) ∪ G := by
    ext
    simp only [G',mem_union,mem_insert,mem_erase]
    grind
  have hd' : Disjoint M G' :=
    disjoint_insert_right.mpr ⟨by grind, hs.mono_right (erase_subset ..)⟩
  have ne' : A ≠ C := by grind
  have ha' : A ∉ M ∪ G' := by unfold G'; grind
  have cn := disjoint_right.mp hs hc
  have hc' : C ∉ M ∪ G' := by unfold G'; grind
  rw [← eq] at hu hd hm he
  obtain ⟨f,hf,hA,hC,hf'⟩ := front hu hd h hd' ne' ha' hc' h₁ hm he
  have hx : B ∈ G' := mem_insert_self ..
  exact no_path h hd' ne' ha' hc' hm hf hx hA h₂.symm ▸ hf'

private theorem make_triangle (hu : Uniform V E) (hd : Sparse V E)
    (ha : A ∈ E) (hb : B ∈ E) (hc : C ∈ E)
    (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C)
    (sa : A ⊆ B ∪ C) (sb : B ⊆ A ∪ C) (sc : C ⊆ A ∪ B) :
    ∃ c : Tri, c.edges = {A,B,C} := by
  have none := disjoint_left.mp (hd.sep hu ha hb hc hab hac hbc)
  have pq : Disjoint (A ∩ B) (A ∩ C) :=
    disjoint_left.mpr fun _ hx hy => none hx (mem_inter.mp hy).2
  have pr : Disjoint (A ∩ B) (B ∩ C) :=
    disjoint_left.mpr fun _ hx hy => none hx (mem_inter.mp hy).2
  have qr : Disjoint (A ∩ C) (B ∩ C) :=
    disjoint_left.mpr fun _ hx hy =>
      none (mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_inter.mp hy).1⟩) (mem_inter.mp hx).2
  have ae : A ∩ B ∪ A ∩ C = A := by ext; grind
  have be : A ∩ B ∪ B ∩ C = B := by ext; grind
  have ce : A ∩ C ∪ B ∩ C = C := by ext; grind
  have h₁ := card_union_of_disjoint pq
  have h₂ := card_union_of_disjoint pr
  have h₃ := card_union_of_disjoint qr
  rw [ae,(hu _ ha).2] at h₁
  rw [be,(hu _ hb).2] at h₂
  rw [ce,(hu _ hc).2] at h₃
  exact ⟨⟨_,_,_,by omega,by omega,by omega,pq,pr,qr⟩,by simp only [Tri.edges,ae,be,ce]⟩

private theorem saturated_triangle (hu : Uniform V (insert A (insert B M) ∪ G))
    (hd : Sparse V (insert A (insert B M) ∪ G))
    (h : Pairs M p) (hs : Disjoint M G) (ne : A ≠ B)
    (ha : A ∉ M ∪ G) (hb : B ∉ M ∪ G) (adj : Meets A B)
    (hm : Maximum (insert A (insert B M) ∪ G) (p+1))
    (he : Sharp V (insert A (insert B M) ∪ G)) :
    ∃ c : Tri, c.edges ⊆ insert A (insert B M) ∪ G := by
  obtain ⟨C,hc,h₁,h₂,sc⟩ := front hu hd h hs ne ha hb adj hm he
  have sb := front_swap hu hd h hs ne ha hb adj hm he hc h₁ h₂
  have sa : A ⊆ B ∪ C := by
    rw [insert_comm A B] at hu hd hm he
    exact front_swap hu hd h hs ne.symm hb ha adj.symm hm he hc h₂ h₁
  obtain ⟨c,hc'⟩ := make_triangle hu hd (by simp) (by simp) (mem_union_right _ hc)
    ne (by grind) (by grind) sa sb sc
  exact ⟨c,by rw [hc']; grind⟩

private theorem triangle_component (hu : Uniform V E) (hd : Sparse V E)
    (c : Tri) (hs : c.edges ⊆ E) : Piece V E c.base c.edges := by
  refine ⟨?_,hs,?_⟩
  · intro x hx
    obtain ⟨f,hf,hfx,_⟩ := (c.neighborhood hx).2 x hx
    exact (hu _ (hs hf)).1 hfx
  · intro f hf
    by_cases sep : Disjoint f c.base
    · exact .inr sep
    obtain ⟨x,hx,hm⟩ := not_disjoint_iff.mp sep
    have h : star c.edges x = star E x := eq_of_subset_of_card_le (star_le hs)
      (by rw [(c.neighborhood hm).1]; exact hd x ((hu _ hf).1 hx))
    exact .inl (mem_star.mp (show f ∈ star c.edges x by
      rw [h]; exact mem_star.mpr ⟨hf,hx⟩)).1

theorem Sharp.sparse (hu : Uniform V E) (he : Sharp V E) : Sparse V E := by
  intro x hx
  have hv := card_erase_add_one hx
  have hc := core_single E x
  obtain ⟨T,ht,hb⟩ := chvatal_mcdiarmid _ _ (core_uniform (S := {x}) hu)
  have h₁ := he _ (covers_lift ht)
  have h₂ := card_union_le T {x}
  rw [card_singleton] at h₂
  rw [sdiff_singleton_eq_erase] at hb
  omega

theorem component (hu : Uniform V E) (he : Sharp V E) (hh : E.Nonempty) :
    (∃ A, #A = 4 ∧ Piece V E A {A}) ∨ (∃ c : Tri, Piece V E c.base c.edges) := by
  obtain ⟨M,G,p,h,hs,rfl,hm⟩ := packing E
  have hd := he.sparse hu
  cases h with
  | empty =>
    rw [empty_union] at hu hh he hd ⊢
    have hpair := free_disjoint Pairs.empty hs hm
    obtain ⟨A,ha⟩ := hh
    refine .inl ⟨A,(hu _ ha).2,(hu _ ha).1,singleton_subset_iff.mpr ha,?_⟩
    intro f hf
    by_cases hf' : f = A
    · exact .inl (mem_singleton.mpr hf')
    · exact .inr (hpair hf ha hf')
  | @cons M A B p adj ne ha hb h =>
    obtain ⟨ha',hs⟩ := disjoint_insert_left.mp hs
    obtain ⟨hb',hs⟩ := disjoint_insert_left.mp hs
    obtain ⟨c,hc⟩ := saturated_triangle hu hd h hs ne (by simp [ha,ha'])
      (by simp [hb,hb']) adj hm he
    exact .inr ⟨_,triangle_component hu hd c hc⟩


theorem residual (hu : Uniform V E) (he : Sharp V E)
    (hc : Piece V E W G) (hg : Uniform W G) :
    Uniform (V \ W) (E \ G) ∧ Sharp (V \ W) (E \ G) := by
  refine ⟨?_,?_⟩
  · intro f hf
    obtain ⟨hf,hn⟩ := mem_sdiff.mp hf
    have sep := (hc.2.2 f hf).resolve_left hn
    exact ⟨fun _ hx => mem_sdiff.mpr ⟨(hu _ hf).1 hx,disjoint_left.mp sep hx⟩,(hu _ hf).2⟩
  · intro T ht
    obtain ⟨S,hs,hb⟩ := chvatal_mcdiarmid _ _ hg
    have h := hs.union ht
    rw [union_sdiff_of_subset hc.2.1] at h
    have := he _ h
    have := card_union_le S T
    have := card_sdiff_add_card_eq_card hc.1
    have := card_sdiff_add_card_eq_card hc.2.1
    omega

theorem decomposition (hu : Uniform V E) (he : Sharp V E) : ∃ b t, Tiles V E b t := by
  induction E using Finset.strongInductionOn generalizing V with
  | _ E ih =>
    rcases eq_empty_or_nonempty E with he'|he'
    · subst E
      have hv := he ∅ (by simp [Covers])
      simp at hv
      subst V
      exact ⟨_,_,Tiles.nil⟩
    rcases component hu he he' with ⟨A,ha,hc⟩|⟨c,hc⟩
    · obtain ⟨ur,er⟩ := residual hu he hc (by simp [Uniform,ha])
      have hr : E \ {A} ⊂ E := by
        rw [sdiff_singleton_eq_erase]
        exact erase_ssubset (hc.2.1 (mem_singleton_self _))
      obtain ⟨b,t,h⟩ := ih _ hr ur er
      have h' := Tiles.block A ha sdiff_disjoint.symm h
      have hG := union_sdiff_of_subset hc.2.1
      rw [singleton_union] at hG
      rw [union_sdiff_of_subset hc.1,hG] at h'
      exact ⟨_,_,h'⟩
    · obtain ⟨ur,er⟩ := residual hu he hc c.uniform
      have hr : E \ c.edges ⊂ E := by
        obtain ⟨f,hf⟩ := card_pos.mp (show 0 < #c.edges by rw [c.count]; decide)
        exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hc.2.1 hf))).2 hf⟩
      obtain ⟨b,t,h⟩ := ih _ hr ur er
      have h' := Tiles.triangle c sdiff_disjoint.symm h
      rw [union_sdiff_of_subset hc.1,union_sdiff_of_subset hc.2.1] at h'
      exact ⟨_,_,h'⟩

end Dual

theorem henning_lowenstein : HenningLowenstein :=
  fun _ _ hu _ he => Dual.decomposition hu he

end FourSets
