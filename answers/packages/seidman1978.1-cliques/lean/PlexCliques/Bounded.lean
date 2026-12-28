module

public import PlexCliques.Colors

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PlexCliques

variable {V : Type} {G : SimpleGraph V} {D U : Set V} {x y : V} {d : ℕ}

def Paint (G : SimpleGraph V) (D : Set V) (d : ℕ) : Prop :=
  ∃ c : V → Fin d, ∀ x ∈ D, ∀ y ∈ D, Gᶜ.Adj x y → c x ≠ c y

theorem free_color [Fintype V] (hg : Plex G (d + 1)) (c : V → Fin d) (e : Gᶜ.Adj x y) :
    ∃ a : Fin d, ∀ z, z ≠ x → Gᶜ.Adj y z → c z ≠ a := by
  let N := (Gᶜ.neighborFinset y).erase x
  have small : #(N.image c) < #(univ : Finset (Fin d)) := by
    have sub := (degree_iff G d).mp hg y
    have mem := (Gᶜ.mem_neighborFinset y x).mpr e.symm
    apply lt_of_le_of_lt card_image_le
    dsimp only [N]
    rw [card_erase_of_mem mem,SimpleGraph.card_neighborFinset_eq_degree,
      card_univ,Fintype.card_fin]
    have pos : 0 < Gᶜ.degree y := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨_,mem⟩
    omega
  obtain ⟨a,_,ok⟩ := exists_mem_notMem_of_card_lt_card small
  exact ⟨a,fun z ne h eq ↦ ok (mem_image.mpr
    ⟨z,mem_erase.mpr ⟨ne,(Gᶜ.mem_neighborFinset y z).mpr h⟩,eq⟩)⟩

theorem other_color (hd : 2 ≤ d) (a : Fin d) : ∃ b : Fin d, b ≠ a := by
  by_cases h : a.val = 0
  · exact ⟨⟨1,by omega⟩,by intro he; have := congrArg Fin.val he; simp [h] at this⟩
  · exact ⟨⟨0,by omega⟩,fun e ↦ h (congrArg Fin.val e.symm)⟩

theorem grow [Fintype V] (hd : 2 ≤ d) (hg : Plex G (d + 1))
    (h : Paint G D d) (miss : ¬hit G D x) (e : Gᶜ.Adj x y) :
    Paint G (insert y D) d := by
  have out : y ∉ D := fun hy ↦ miss ⟨y,hy,e⟩
  obtain ⟨c,proper⟩ := h
  obtain ⟨a,free⟩ := free_color hg c e
  obtain ⟨b,ne⟩ := other_color hd a
  let f : V → Fin d := fun z ↦ if z = y then a else if z = x then b else c z
  have old {z : V} (hz : z ∈ D) (u : z ≠ x) : f z = c z := by
    have v : z ≠ y := fun h ↦ out (h ▸ hz)
    simp [f,v,u]
  have fresh {z : V} (hz : z ∈ D) (u : Gᶜ.Adj y z) : f y ≠ f z := by
    by_cases j : z = x
    · subst z
      simpa [f,e.ne] using ne.symm
    · rw [old hz j]
      simpa [f] using (free z j u).symm
  refine ⟨f,?_⟩
  rintro z (rfl | hz) w (rfl | hw) u
  · exact (u.ne rfl).elim
  · exact fresh hw u
  · exact (fresh hz u.symm).symm
  · have j : z ≠ x := by rintro rfl; exact miss ⟨w,hw,u⟩
    have k : w ≠ x := by rintro rfl; exact miss ⟨z,hz,u.symm⟩
    rw [old hz j,old hw k]
    exact proper z hz w hw u

/-- **Lemma 8** (`lem:paint`). A maximal colorable induced subset totally
    dominates a residual graph without isolated vertices. -/
theorem paint_total [Fintype V] (hd : 2 ≤ d) (hg : Plex G (d + 1))
    (localHit : ∀ x ∈ residual G U, hit G (residual G U) x) :
    Palette G U d := by
  let F : Set (Set V) := {D | D ⊆ residual G U ∧ Paint G D d}
  have empty : ∅ ∈ F :=
    ⟨Set.empty_subset _,fun _ ↦ ⟨0,by omega⟩,fun _ h ↦ h.elim⟩
  obtain ⟨D,⟨inc,c⟩,maximal⟩ := F.toFinite.exists_maximal ⟨∅,empty⟩
  refine ⟨D,inc,?_,c⟩
  intro x hx
  by_contra miss
  obtain ⟨y,hy,e⟩ := localHit x hx
  have z : insert y D ∈ F :=
    ⟨Set.insert_subset hy inc,grow hd hg c miss e⟩
  exact miss ⟨y,maximal z (Set.subset_insert _ _) (Set.mem_insert _ _),e⟩

/-- **Theorem 9** (`thm:arity`). The residual isolate test is exact at the
    maximum allowed complement degree. -/
theorem threshold {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hd : 2 ≤ d) (hg : Plex G (d + 1)) (U : Set V) :
    Realized G U d ↔ Closed G U := by
  rw [colors G U (show 0 < d by omega)]
  constructor
  · rintro ⟨h,D,inc,total,_⟩
    exact ⟨h,fun x hx ↦ hit_mono inc (total x hx)⟩
  · exact fun h ↦ ⟨h.1,paint_total hd hg h.2⟩

end PlexCliques
