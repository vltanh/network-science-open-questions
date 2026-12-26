module

public import FourSets.Basic

@[expose] public section

namespace FourSets

open Finset
variable {V W X T A B C D F S U : Pts} {E G H : Fam} {x y z t b m k : ℕ}

theorem Tiles.uniform (h : Tiles V E b t) : Uniform V E := by
  induction h with
  | nil => simp [Uniform]
  | block A hc _ _ ih =>
    have ha : Uniform A {A} := by simp [Uniform, hc]
    simpa using ha.union ih
  | triangle c _ _ ih => exact c.uniform.union ih

theorem Tiles.count (h : Tiles V E b t) : #V = 3*t+b ∧ 2 * #E + b = 3*t := by
  induction h with
  | nil => simp
  | @block W G d u A hc hs h ih =>
    have hi : A ∉ G := by
      have ha : Uniform A {A} := by simp [Uniform, hc]
      exact disjoint_left.mp (ha.separate h.uniform hs) (mem_singleton_self _)
    rw [card_insert_of_notMem hi,card_union_of_disjoint hs]
    omega
  | triangle c hs h ih =>
    rw [card_union_of_disjoint hs,card_union_of_disjoint (c.uniform.separate h.uniform hs),
      c.size,c.count]
    omega

theorem Tiles.block_out (h : Tiles V E b t) (hb : 0 < b) :
    ∃ A W G d u, #A = 4 ∧ Disjoint A W ∧ V = A ∪ W ∧ E = insert A G ∧
      Tiles W G d u ∧ b = d+1 ∧ t = u+1 := by
  induction h with
  | nil => omega
  | block A hc hs h _ => exact ⟨A,_,_,_,_,hc,hs,rfl,rfl,h,rfl,rfl⟩
  | triangle c hs h ih =>
    obtain ⟨A,W,G,d,u,hc,ha,rfl,rfl,hh,rfl,rfl⟩ := ih hb
    obtain ⟨h₁,h₂⟩ := disjoint_union_right.mp hs
    refine ⟨A,_,_,_,_,hc,disjoint_union_right.mpr ⟨h₁.symm, ha⟩,?_,?_,
      Tiles.triangle c h₂ hh,rfl,?_⟩
    · ac_rfl
    · ext; simp
    · omega

theorem Tiles.triangle_out (h : Tiles V E 0 t) (hx : x ∈ V) :
    ∃ c : Tri, ∃ W G u, x ∈ c.base ∧ Disjoint c.base W ∧ V = c.base ∪ W ∧
      E = c.edges ∪ G ∧ Tiles W G 0 u ∧ t = u+2 := by
  generalize hd : 0 = d at h
  induction h with
  | nil => simp at hx
  | block => omega
  | @triangle V E b t c hs h ih =>
    subst b
    rcases mem_union.mp hx with hc|hx
    · exact ⟨c,V,E,t,hc,hs,rfl,rfl,h,rfl⟩
    obtain ⟨c',W,G,u,hx',ha,rfl,rfl,hh,rfl⟩ := ih hx rfl
    obtain ⟨h₁,h₂⟩ := disjoint_union_right.mp hs
    exact ⟨c',_,_,_,hx',disjoint_union_right.mpr ⟨h₁.symm, ha⟩,by ac_rfl,by ac_rfl,
      Tiles.triangle c h₂ hh,rfl⟩

def Pick (V : Pts) (E : Fam) (t : ℕ) (T : Pts) : Prop :=
  T ⊆ V ∧ Covers T E ∧ #T ≤ t

theorem Pick.join (h : Pick V E t T) (g : Pick W G k S) :
    Pick (V ∪ W) (E ∪ G) (t+k) (T ∪ S) :=
  ⟨union_subset_union h.1 g.1, h.2.1.union g.2.1,
    (card_union_le _ _).trans (Nat.add_le_add h.2.2 g.2.2)⟩

def Pairable (V : Pts) (E : Fam) (t : ℕ) (A B : Pts) : Prop :=
  ∃ T, Pick V E t T ∧ Meets T A ∧ Meets T B

/-- Each point lies in a group of size at most k. Representatives of
the group can be chosen together with any point outside it. -/
structure Options (V : Pts) (E : Fam) (t k : ℕ) : Prop where
  any : ∃ T, Pick V E t T
  group : ∀ x ∈ V, ∃ D : Pts, x ∈ D ∧ D ⊆ V ∧ #D ≤ k ∧
    ∀ y ∈ D, ∀ z ∈ V, y = z ∨ z ∉ D → ∃ T, Pick V E t T ∧ y ∈ T ∧ z ∈ T

theorem Options.atPoint (h : Options V E t k) (hx : x ∈ V) :
    ∃ T, Pick V E t T ∧ x ∈ T := by
  obtain ⟨D,hd,_,_,g⟩ := h.group x hx
  obtain ⟨T,hp,hm,_⟩ := g _ hd _ hx (Or.inl rfl)
  exact ⟨T,hp,hm⟩

theorem Options.meet (h : Options V E t k) (ha : A ⊆ V) (na : 0 < #A) :
    ∃ T, Pick V E t T ∧ Meets T A := by
  obtain ⟨x,hx⟩ := card_pos.mp na
  obtain ⟨T,hp,hm⟩ := h.atPoint (ha hx)
  exact ⟨T,hp,x,hm,hx⟩

theorem Options.join (h : Options V E t k) (g : Options W G m k) :
    Options (V ∪ W) (E ∪ G) (t+m) k := by
  obtain ⟨A,ha⟩ := h.any
  obtain ⟨B,hb⟩ := g.any
  refine ⟨⟨_,ha.join hb⟩, ?_⟩
  intro x hx
  rcases mem_union.mp hx with hx|hx
  · obtain ⟨D,hd,hs,hn,hp⟩ := h.group _ hx
    refine ⟨D,hd,hs.trans subset_union_left,hn,?_⟩
    intro y hy z hz he
    rcases mem_union.mp hz with hz|hz
    · obtain ⟨T,ht,hm,hm'⟩ := hp _ hy _ hz he
      exact ⟨_,ht.join hb,mem_union_left _ hm,mem_union_left _ hm'⟩
    · obtain ⟨T,ht,hm⟩ := h.atPoint (hs hy)
      obtain ⟨U,hu,hm'⟩ := g.atPoint hz
      exact ⟨_,ht.join hu,mem_union_left _ hm,mem_union_right _ hm'⟩
  · obtain ⟨D,hd,hs,hn,hp⟩ := g.group _ hx
    refine ⟨D,hd,hs.trans subset_union_right,hn,?_⟩
    intro y hy z hz he
    rcases mem_union.mp hz with hz|hz
    · obtain ⟨T,ht,hm⟩ := g.atPoint (hs hy)
      obtain ⟨U,hu,hm'⟩ := h.atPoint hz
      exact ⟨_,hu.join ht,mem_union_right _ hm,mem_union_left _ hm'⟩
    · obtain ⟨T,ht,hm,hm'⟩ := hp _ hy _ hz he
      exact ⟨_,ha.join ht,mem_union_right _ hm,mem_union_right _ hm'⟩

theorem Options.pair (h : Options V E t k) (ha : A ⊆ V) (hb : B ⊆ V)
    (na : 0 < #A) (nb : 0 < #B) (hs : k < #A + #B) : Pairable V E t A B := by
  obtain ⟨x,hx⟩ := card_pos.mp na
  obtain ⟨y,hy⟩ := card_pos.mp nb
  obtain ⟨D,hd,_,hn,hp⟩ := h.group _ (ha hx)
  by_contra hbad
  have hdB : B ⊆ D := by
    intro z hz
    by_contra hno
    obtain ⟨T,ht,hm,hm'⟩ := hp _ hd _ (hb hz) (Or.inr hno)
    exact hbad ⟨T,ht,⟨_,hm,hx⟩,⟨_,hm',hz⟩⟩
  have hdA : A ⊆ D := by
    intro z hz
    by_contra hno
    obtain ⟨T,ht,hm,hm'⟩ := hp _ (hdB hy) _ (ha hz) (Or.inr hno)
    exact hbad ⟨T,ht,⟨_,hm',hz⟩,⟨_,hm,hy⟩⟩
  have ds : Disjoint A B := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨T,ht,hm⟩ := h.atPoint (ha hz)
    exact hbad ⟨T,ht,⟨_,hm,hz⟩,⟨_,hm,hz'⟩⟩
  have hc := card_le_card (union_subset hdA hdB)
  rw [card_union_of_disjoint ds] at hc
  omega


private theorem tri_groups (c : Tri) (hx : x ∈ c.base) :
    ∃ D : Pts, x ∈ D ∧ D ⊆ c.base ∧ #D = 2 ∧
      ∀ y ∈ D, ∀ z ∈ c.base, z ∉ D → Pick c.base c.edges 2 {y,z} := by
  have aux : ∀ D : Pts, D = c.p ∨ D = c.q ∨ D = c.r →
      ∀ y ∈ D, ∀ z ∈ c.base, z ∉ D → Pick c.base c.edges 2 {y,z} := by
    intro D hd y hy z hz he
    have hsub : D ⊆ c.base := by unfold Tri.base; grind
    refine ⟨by intro w hw; simp only [mem_insert,mem_singleton] at hw; grind,?_,card_le_two⟩
    intro f hf
    have h : y ∈ f ∨ z ∈ f := by
      simp only [Tri.base,mem_union] at hz
      simp only [Tri.edges,mem_insert,mem_singleton] at hf
      grind
    rcases h with h|h
    · exact ⟨y,by simp,h⟩
    · exact ⟨z,by simp,h⟩
  simp only [Tri.base,mem_union] at hx
  rcases hx with (hp|hq)|hr
  · exact ⟨c.p,hp,by unfold Tri.base; grind,c.hp,aux _ (Or.inl rfl)⟩
  · exact ⟨c.q,hq,by unfold Tri.base; grind,c.hq,aux _ (Or.inr (Or.inl rfl))⟩
  · exact ⟨c.r,hr,subset_union_right,c.hr,aux _ (Or.inr (Or.inr rfl))⟩

theorem Tri.options (c : Tri) (hk : 2 ≤ k) : Options c.base c.edges 2 k := by
  have hc := c.size
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #c.base by omega)
  obtain ⟨D,hd,_,hn,hp⟩ := tri_groups c ha
  obtain ⟨b,hb,hb'⟩ := exists_mem_notMem_of_card_lt_card (show #D < #c.base by omega)
  refine ⟨⟨_,hp _ hd _ hb hb'⟩,?_⟩
  intro x hx
  obtain ⟨A,hx',hs,hn',hg⟩ := tri_groups c hx
  refine ⟨A,hx',hs,by omega,?_⟩
  intro y hy z hz he
  rcases he with rfl|he
  · obtain ⟨w,hw,hw'⟩ := exists_mem_notMem_of_card_lt_card (show #A < #c.base by omega)
    exact ⟨_,hg _ hy _ hw hw',by simp,by simp⟩
  · exact ⟨_,hg _ hy _ hz he,by simp,by simp⟩

theorem block_options (ha : #A = 4) (hk : 4 ≤ k) : Options A {A} 1 k := by
  have pick : ∀ x ∈ A, Pick A {A} 1 {x} := by
    intro x hx
    exact ⟨singleton_subset_iff.mpr hx,by simp [Covers,Meets,hx],by simp⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #A by omega)
  refine ⟨⟨_,pick _ hx⟩,?_⟩
  intro y hy
  refine ⟨A,hy,Subset.rfl,by omega,?_⟩
  intro z hz w hw he
  exact ⟨_,pick _ hz,by simp,by simp [(he.resolve_right (not_not.mpr hw))]⟩

theorem Tiles.options (h : Tiles V E b t) (hk : 2 ≤ k) (hb : 0 < b → 4 ≤ k) :
    Options V E t k := by
  induction h with
  | nil => exact ⟨⟨∅,by simp [Pick,Covers]⟩,by simp⟩
  | @block V E b t A hc _ _ ih =>
    have h₄ := hb (by omega)
    simpa [Nat.add_comm 1] using (block_options hc h₄).join (ih fun _ => h₄)
  | triangle c _ _ ih =>
    simpa [Nat.add_comm 2] using (c.options hk).join (ih hb)

end FourSets
