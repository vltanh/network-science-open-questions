module

public import FourSets.Subcubic

@[expose] public section

namespace FourSets

open Finset
variable {V W X T A B C D F S U : Pts} {E G H : Fam} {x y z t b m k : ℕ}

/-- Delete the selected points and their incident edges. -/
def core (E : Fam) (S : Pts) : Fam := E.filter (fun f => Disjoint f S)

@[simp] theorem mem_core : A ∈ core E S ↔ A ∈ E ∧ Disjoint A S := mem_filter

@[simp] theorem core_empty (E : Fam) : core E ∅ = E := by ext; simp

theorem core_sub : core E S ⊆ E := filter_subset _ _

theorem core_uniform (hu : Uniform V E) : Uniform (V \ S) (core E S) := by
  intro f hf
  obtain ⟨he,hd⟩ := mem_core.mp hf
  exact ⟨fun _ hx => mem_sdiff.mpr ⟨(hu _ he).1 hx,disjoint_left.mp hd hx⟩,
    (hu _ he).2⟩

theorem core_star (E : Fam) (S : Pts) (x : ℕ) :
    core E (insert x S) ∪ star (core E S) x = core E S := by
  ext f
  simp only [mem_union, mem_core, mem_star, disjoint_insert_right]
  tauto

theorem core_cost (E : Fam) (S : Pts) (x : ℕ) :
    #(core E (insert x S)) + #(star (core E S) x) = #(core E S) := by
  have hd : Disjoint (core E (insert x S)) (star (core E S) x) := by
    refine disjoint_left.mpr fun a ha hb => ?_
    exact (disjoint_insert_right.mp (mem_core.mp ha).2).1 (mem_star.mp hb).2
  rw [← card_union_of_disjoint hd, core_star]

theorem core_single (E : Fam) (x : ℕ) : #(core E {x}) + #(star E x) = #E := by
  simpa using core_cost E ∅ x

theorem covers_lift (h : Covers T (core E S)) : Covers (T ∪ S) E := by
  intro f hf
  by_cases hd : Disjoint f S
  · exact (h _ (mem_core.mpr ⟨hf,hd⟩)).left
  · exact (show Meets f S from not_disjoint_iff.mp hd).symm.right

theorem core_large (h : Large E t) : Large (core E S) (t - #S) := by
  intro T ht
  have := h _ (covers_lift ht)
  have := card_union_le T S
  omega

theorem star_le (h : G ⊆ E) : star G x ⊆ star E x :=
  filter_subset_filter _ h

theorem area_upper (hd : ∀ x ∈ V, #(star E x) ≤ 4) (hs : S ⊆ V) :
    #E ≤ #(core E S) + 4 * #S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have hs' := insert_subset_iff.mp hs
    have h₁ := ih hs'.2
    have h₂ := core_cost E S x
    have h₃ := (card_le_card (star_le (core_sub (E := E) (S := S)) (x := x))).trans
      (hd x hs'.1)
    rw [card_insert_of_notMem hx]
    omega

structure Selected (V : Pts) (E : Fam) (S : Pts) : Prop where
  sub : S ⊆ V
  cost : #(core E S) + 4 * #S ≤ #E

structure Terminal (V : Pts) (E : Fam) (S : Pts) : Prop extends Selected V E S where
  stop : Subcubic (V \ S) (core E S)

structure Obstruction (m : ℕ) (V : Pts) (E : Fam) : Prop where
  order : #V = 7*m+3
  unif : Uniform V E
  size : #E ≤ 7*m+2
  large : Large E (3*m+1)

theorem extend_select (hs : S ⊆ V) :
    ∃ T, S ⊆ T ∧ T ⊆ V ∧ #(core E T) + 4 * #T ≤ #(core E S) + 4 * #S ∧
      Subcubic (V \ T) (core E T) := by
  let P (A : Pts) := S ⊆ A ∧ #(core E A) + 4 * #A ≤ #(core E S) + 4 * #S
  let F := V.powerset.filter P
  have h : S ∈ F := mem_filter.mpr ⟨mem_powerset.mpr hs,Subset.rfl,le_rfl⟩
  obtain ⟨T,ht,hm⟩ := exists_max_image F card ⟨_,h⟩
  obtain ⟨hT,h₀,h₁⟩ := mem_filter.mp ht
  refine ⟨_,h₀,mem_powerset.mp hT,h₁,?_⟩
  intro x hx
  obtain ⟨hv,hn⟩ := mem_sdiff.mp hx
  by_contra! he
  have ha := core_cost E T x
  have hb := card_insert_of_notMem hn
  have hi : insert x T ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hv,mem_powerset.mp hT⟩),
      h₀.trans (subset_insert _ _),by omega⟩
  have := hm _ hi
  omega

theorem Terminal.numbers (cm : ChvatalMcDiarmid) (hy : HenningYeo)
    (h : Terminal V E S) (q : Obstruction m V E) :
    #E = 7*m+2 ∧ #(core E S) + 4 * #S = #E ∧ (#S = m ∨ #S + 1 = m) := by
  have hu := core_uniform (S := S) q.unif
  obtain ⟨T,ht,at₁⟩ := cm _ _ hu
  obtain ⟨U,hh,au⟩ := hy.uniform hu h.stop
  have h₁ := core_large q.large T ht
  have h₂ := core_large q.large U hh
  have ho := q.order
  have hs := q.size
  have hc := h.cost
  have := card_sdiff_add_card_eq_card h.sub
  omega

theorem Selected.finish (h : Selected V E S) :
    ∃ T, S ⊆ T ∧ Terminal V E T := by
  obtain ⟨T,hs,hv,hc,hd⟩ := extend_select (E := E) h.sub
  exact ⟨_,hs,⟨⟨hv,hc.trans h.cost⟩,hd⟩⟩

theorem Obstruction.structure_bounds (cm : ChvatalMcDiarmid) (hy : HenningYeo)
    (q : Obstruction m V E) :
    #E = 7*m+2 ∧ ∀ x ∈ V, #(star E x) ≤ 4 := by
  have h : Selected V E ∅ := ⟨empty_subset _,by simp⟩
  obtain ⟨S,_,hs⟩ := h.finish
  have he := (hs.numbers cm hy q).1
  refine ⟨he,?_⟩
  intro x hx
  have h₁ := core_single E x
  by_contra! hdeg
  have hh : Selected V E {x} := ⟨singleton_subset_iff.mpr hx,by rw [card_singleton]; omega⟩
  obtain ⟨T,_,hv,ht,hd⟩ := extend_select (E := E) hh.sub
  have hT : Terminal V E T := ⟨⟨hv,ht.trans hh.cost⟩,hd⟩
  have h₂ := (hT.numbers cm hy q).2.1
  rw [card_singleton] at ht
  omega


structure Tight (m : ℕ) (V : Pts) (E : Fam) : Prop extends Obstruction m V E where
  count : #E = 7*m+2
  deg : ∀ x ∈ V, #(star E x) ≤ 4

theorem Tight.deficit (q : Tight m V E) (ha : A ⊆ V)
    (hd : ∀ x ∈ A, #(star E x) ≤ k) : 4 * #A ≤ k * #A + 4 := by
  have h₁ := sum_le_sum hd
  have h₂ := sum_le_sum (s := V \ A) (fun x hx => q.deg x (mem_sdiff.mp hx).1)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at h₁ h₂
  have h₃ := sum_sdiff (f := fun x => #(star E x)) ha
  rw [degree_sum q.unif,q.count] at h₃
  have hv := card_sdiff_add_card_eq_card ha
  have := q.order
  rw [Nat.mul_comm k]
  omega

theorem Selected.star_eq (h : Selected V E S) (q : Tight m V E) (hx : x ∈ S) :
    star (core E (S.erase x)) x = star E x ∧ #(star E x) = 4 := by
  have h₁ := area_upper q.deg ((erase_subset x S).trans h.sub)
  have h₂ := core_cost E (S.erase x) x
  rw [insert_erase hx] at h₂
  have h₃ := h.cost
  have h₄ := card_erase_add_one hx
  have hs : star (core E (S.erase x)) x ⊆ star E x := star_le core_sub
  have := card_le_card hs
  have := q.deg x (h.sub hx)
  exact ⟨eq_of_subset_of_card_le hs (by omega),by omega⟩

theorem Selected.restore (h : Selected V E S) (q : Tight m V E) (hx : x ∈ S) :
    core E (S.erase x) = core E S ∪ star E x := by
  have := core_star E (S.erase x) x
  rwa [insert_erase hx,(h.star_eq q hx).1,eq_comm] at this

theorem Selected.outside (h : Selected V E S) (q : Tight m V E) (hx : x ∈ S)
    (ha : A ∈ star E x) : A.erase x ⊆ V \ S ∧ #(A.erase x) = 3 := by
  have h₁ := (q.unif _ (mem_star.mp ha).1)
  have h₂ := (mem_star.mp ha).2
  rw [← (h.star_eq q hx).1] at ha
  have hd := (mem_core.mp (mem_star.mp ha).1).2
  refine ⟨?_,by rw [card_erase_of_mem h₂,h₁.2]⟩
  intro y hy
  obtain ⟨hn,hm⟩ := mem_erase.mp hy
  exact mem_sdiff.mpr ⟨h₁.1 hm,fun hs => disjoint_left.mp hd hm (mem_erase.mpr ⟨hn,hs⟩)⟩

theorem Selected.locate (h : Selected V E S) (q : Tight m V E)
    (ha : A ∈ E) (hn : A ∉ core E S) :
    ∃ x ∈ S, A ∈ star E x ∧ ∀ y ∈ S, y ∈ A → y = x := by
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp
    (show ¬Disjoint A S from fun hd => hn (mem_core.mpr ⟨ha,hd⟩))
  have he : A ∈ star E x := mem_star.mpr ⟨ha,hx⟩
  refine ⟨_,hx',he,?_⟩
  intro y hy hm
  by_contra heq
  exact (mem_sdiff.mp ((h.outside q hx' he).1 (mem_erase.mpr ⟨heq,hm⟩))).2 hy

end FourSets
