module

public import FourSets.Swap

@[expose] public section

namespace FourSets

open Finset
variable {V W X T A B C D F S U : Pts} {E G H : Fam} {x y z t b m k : ℕ}

private theorem exchanged_neighbor (ha : A ∈ core E S) (hu : Uniform V E)
    (hy : y ∈ A) (hn : y ≠ z) : y ∈ V \ exch S x z := by
  obtain ⟨hv,hs⟩ := mem_sdiff.mp ((core_uniform hu _ ha).1 hy)
  exact mem_sdiff.mpr ⟨hv,by simp [exch,hs,hn]⟩

private theorem lost (hz : z ∈ A) : A ∉ core E (exch S x z) :=
  fun ha => (disjoint_insert_right.mp (mem_core.mp ha).2).1 hz

/-- Two core edges through a marked point cannot share another point. -/
theorem Mark.unique (s : Terminal V E S) (q : Setting m V E) (h : Mark E S x z)
    (ha : A ∈ star (core E S) z) (hb : B ∈ star (core E S) z)
    (hy : y ∈ A) (hy' : y ∈ B) (hn : y ≠ z) : A = B := by
  obtain ⟨ns,hx,gain⟩ := h.replacement s q
  obtain ⟨ha,hza⟩ := mem_star.mp ha
  obtain ⟨hb,hzb⟩ := mem_star.mp hb
  have near := exchanged_neighbor (x := x) ha q.unif hy hn
  have hy₀ := s.along q ha hza hy h.2.1
  have ha' : A ∉ star (core E (exch S x z)) y :=
    fun hm => lost hza (mem_star.mp hm).1
  have hb' : B ∉ star (core E (exch S x z)) y :=
    fun hm => lost hzb (mem_star.mp hm).1
  have hc := card_insert_of_notMem ha'
  have he : B ∈ insert A (star (core E (exch S x z)) y) := by
    by_cases big : #(star (core E (exch S x z)) y) = 3
    · have hq := q.deg _ (mem_sdiff.mp near).1
      have hh : insert A (star (core E (exch S x z)) y) = star E y :=
        eq_of_subset_of_card_le (insert_subset_iff.mpr
          ⟨mem_star.mpr ⟨core_sub ha,hy⟩,star_le core_sub⟩) (by omega)
      rw [hh]
      exact mem_star.mpr ⟨core_sub hb,hy'⟩
    · have inc : star (core E (exch S x z)) y ⊆ star (core E S) y := by
        intro f hf
        obtain ⟨hf,hfy⟩ := mem_star.mp hf
        exact mem_star.mpr ⟨(gain _ hf).resolve_right
          (fun hfx => big (ns.along q hf hfx hfy hx)),hfy⟩
      have := ns.floor q near
      have hh : insert A (star (core E (exch S x z)) y) = star (core E S) y :=
        eq_of_subset_of_card_le (insert_subset_iff.mpr
          ⟨mem_star.mpr ⟨ha,hy⟩,inc⟩) (by omega)
      rw [hh]
      exact mem_star.mpr ⟨hb,hy'⟩
  exact ((mem_insert.mp he).resolve_right hb').symm

private theorem no_old_triangle (s : Terminal V E S) (q : Setting m V E)
    (c : Tri) (hc : c.edges ⊆ core E S)
    (hd : ∀ u ∈ c.base, #(star (core E S) u) = 3) : False := by
  obtain ⟨z,hz,x,h⟩ := s.some_mark q (by rw [c.size]; decide) hd
  obtain ⟨y,_,hne,hstar⟩ := c.twin hz
  obtain ⟨A,B,hAB,he⟩ := card_eq_two.mp (c.neighborhood hz).1
  have ha : A ∈ star c.edges z := by rw [he]; simp
  have hb : B ∈ star c.edges z := by rw [he]; simp
  have hy := (mem_star.mp (show A ∈ star c.edges y by rw [hstar]; exact ha)).2
  have hy' := (mem_star.mp (show B ∈ star c.edges y by rw [hstar]; exact hb)).2
  exact hAB (h.unique s q (star_le hc ha) (star_le hc hb) hy hy' hne)

/-- Every neighbor in the core is marked by the same star. -/
theorem Mark.along (s : Terminal V E S) (q : Setting m V E) (h : Mark E S x z)
    (ha : A ∈ core E S) (hz : z ∈ A) (hy : y ∈ A) : Mark E S x y := by
  by_cases hn : y = z
  · exact hn.symm ▸ h
  obtain ⟨ns,hx,gain⟩ := h.replacement s q
  have near := exchanged_neighbor (x := x) ha q.unif hy hn
  have hy₀ := s.along q ha hz hy h.2.1
  refine ⟨h.1,hy₀,?_⟩
  by_contra bad
  have hs : star (core E (exch S x z)) y ⊆ star (core E S) y := by
    intro f hf
    obtain ⟨hf,hfy⟩ := mem_star.mp hf
    exact mem_star.mpr ⟨(gain _ hf).resolve_right
      (fun hfx => bad ⟨f,mem_star.mpr ⟨core_sub hf,hfx⟩,hfy⟩),hfy⟩
  rcases ns.kind q near with he|⟨c,hcy,hp⟩
  · have eq := eq_of_subset_of_card_le hs (by omega)
    have hA : A ∈ star (core E (exch S x z)) y := by
      rw [eq]
      exact mem_star.mpr ⟨ha,hy⟩
    exact lost hz (mem_star.mp hA).1
  · have hc : c.edges ⊆ core E S := by
      intro f hf
      apply (gain _ (hp.2.1 hf)).resolve_right
      intro hm
      have hx' := (c.uniform _ hf).1 hm
      rw [hp.same hx',(c.neighborhood hx').1] at hx
      contradiction
    refine no_old_triangle s q c hc ?_
    intro u hu
    obtain ⟨f,hf,hyf,huf⟩ := (c.neighborhood hcy).2 _ hu
    exact s.along q (hc hf) hyf huf hy₀

end FourSets
