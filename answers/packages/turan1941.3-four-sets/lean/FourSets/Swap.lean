module

public import FourSets.Full

@[expose] public section

namespace FourSets

open Finset
variable {V W X T A B C D F S U : Pts} {E G H : Fam} {x y z t b m k : ℕ}

structure Setting (m : ℕ) (V : Pts) (E : Fam) : Prop extends Tight m V E where
  cm : ChvatalMcDiarmid
  hl : HenningLowenstein
  hy : HenningYeo

theorem Terminal.short (s : Terminal V E S) (q : Setting m V E) : #S + 1 = m :=
  s.not_full q.cm q.hl q.hy q.toTight

theorem Terminal.eq_lower (s : Terminal V E S) (q : Setting m V E)
    (T : Pts) (ht : Covers T (core E S)) :
    3 * #(V \ S) + 2 * #(core E S) ≤ 12 * #T := by
  have hs := s.short q
  have hl := core_large q.large _ ht
  have hc := s.cost
  have hv := card_sdiff_add_card_eq_card s.sub
  have ho := q.order
  have he := q.count
  omega

theorem Terminal.kind (s : Terminal V E S) (q : Setting m V E) (hz : z ∈ V \ S) :
    #(star (core E S) z) = 3 ∨
      ∃ c : Tri, z ∈ c.base ∧ Piece (V \ S) (core E S) c.base c.edges := by
  by_cases hd : #(star (core E S) z) ≤ 2
  · exact .inr (equality_piece q.hy (core_uniform q.unif) s.stop (s.eq_lower q) hz hd)
  · have := s.stop _ hz
    exact .inl (by omega)

theorem Terminal.floor (s : Terminal V E S) (q : Setting m V E) (hz : z ∈ V \ S) :
    2 ≤ #(star (core E S) z) := by
  rcases s.kind q hz with h|⟨c,hz',hp⟩
  · omega
  · rw [hp.same hz',(c.neighborhood hz').1]

theorem Terminal.along (s : Terminal V E S) (q : Setting m V E)
    (ha : A ∈ core E S) (hz : z ∈ A) (hy : y ∈ A)
    (hd : #(star (core E S) z) = 3) : #(star (core E S) y) = 3 := by
  rcases s.kind q (((core_uniform q.unif) _ ha).1 hy) with h|⟨c,hy',hp⟩
  · exact h
  · have hc := (hp.2.2 _ ha).resolve_right (fun h => disjoint_left.mp h hy hy')
    have hz' := (c.uniform _ hc).1 hz
    rw [hp.same hz',(c.neighborhood hz').1] at hd
    contradiction

theorem Terminal.count_three (s : Terminal V E S) (q : Setting m V E) :
    #((V \ S).filter fun z => #(star (core E S) z) = 3) = 16 := by
  have h : ∑ z ∈ V \ S, #(star (core E S) z) =
      ∑ z ∈ V \ S, (2 + if #(star (core E S) z) = 3 then 1 else 0) := by
    apply sum_congr rfl
    intro z hz
    have := s.floor q hz
    have := s.stop _ hz
    split <;> omega
  rw [degree_sum (core_uniform q.unif),sum_add_distrib,sum_const,nsmul_eq_mul,
      Nat.cast_id, sum_boole, Nat.cast_id] at h
  have hs := s.short q
  have hc := (s.numbers q.cm q.hy q.toObstruction).2.1
  have hv := card_sdiff_add_card_eq_card s.sub
  have ho := q.order
  have he := q.count
  omega

/-- A point of core degree three incident to the star at x. -/
def Mark (E : Fam) (S : Pts) (x z : ℕ) : Prop :=
  x ∈ S ∧ #(star (core E S) z) = 3 ∧ ∃ A ∈ star E x, z ∈ A

theorem Mark.inside (h : Mark E S x z) (hu : Uniform V E) : z ∈ V \ S := by
  obtain ⟨A,ha⟩ := card_pos.mp (show 0 < #(star (core E S) z) by rw [h.2.1]; decide)
  exact (core_uniform hu _ (mem_star.mp ha).1).1 (mem_star.mp ha).2

theorem Terminal.some_mark (s : Terminal V E S) (q : Setting m V E)
    (hv : 4 < #W) (hd : ∀ z ∈ W, #(star (core E S) z) = 3) :
    ∃ z ∈ W, ∃ x, Mark E S x z := by
  have hs : W ⊆ V := by
    intro z hz
    obtain ⟨A,ha⟩ := card_pos.mp (show 0 < #(star (core E S) z) by rw [hd _ hz]; decide)
    exact (q.unif _ (core_sub (mem_star.mp ha).1)).1 (mem_star.mp ha).2
  have high : ∃ z ∈ W, 4 ≤ #(star E z) := by
    by_contra! hh
    have := q.toTight.deficit (k := 3) hs (fun z hz => by have := hh z hz; omega)
    omega
  obtain ⟨z,hz,hn⟩ := high
  obtain ⟨A,ha,hb⟩ := exists_mem_notMem_of_card_lt_card
    (show #(star (core E S) z) < #(star E z) by rw [hd z hz]; omega)
  obtain ⟨ha,hza⟩ := mem_star.mp ha
  obtain ⟨x,hx,hx',_⟩ := s.locate q.toTight ha (fun hc => hb (mem_star.mpr ⟨hc,hza⟩))
  exact ⟨z,hz,x,hx,hd _ hz,_,hx',hza⟩

def exch (S : Pts) (x z : ℕ) := insert z (S.erase x)

theorem Mark.replacement (s : Terminal V E S) (q : Setting m V E) (h : Mark E S x z) :
    Terminal V E (exch S x z) ∧ #(star (core E (exch S x z)) x) = 3 ∧
      ∀ f ∈ core E (exch S x z), f ∈ core E S ∨ x ∈ f := by
  have hx := h.1
  obtain ⟨hz,hz'⟩ := mem_sdiff.mp (h.inside q.unif)
  obtain ⟨A,ha,hza⟩ := h.2.2
  obtain ⟨he,h₄⟩ := s.star_eq q.toTight hx
  have ha' : A ∈ star (core E (S.erase x)) x := he.symm ▸ ha
  have hm : A ∉ core E S := fun hm =>
    disjoint_left.mp (mem_core.mp hm).2 (mem_star.mp ha).2 hx
  have hc : #(insert A (star (core E S) z)) = 4 := by
    rw [card_insert_of_notMem (by simp [hm]),h.2.1]
  have full : star E z = insert A (star (core E S) z) := by
    symm
    exact eq_of_subset_of_card_le (insert_subset_iff.mpr
      ⟨mem_star.mpr ⟨(mem_star.mp ha).1,hza⟩,star_le core_sub⟩) (by rw [hc]; exact q.deg _ hz)
  have hrest : star (core E (S.erase x)) z = star E z := by
    apply Subset.antisymm (star_le core_sub)
    rw [full]
    refine insert_subset_iff.mpr ⟨mem_star.mpr ⟨(mem_star.mp ha').1,hza⟩,star_le ?_⟩
    rw [s.restore q.toTight hx]
    exact subset_union_left
  have size : #(exch S x z) = #S := by
    rw [exch,card_insert_of_notMem (by simp [hz']),card_erase_add_one hx]
  have hs : Selected V E (exch S x z) := by
    refine ⟨insert_subset_iff.mpr ⟨hz,(erase_subset ..).trans s.sub⟩,?_⟩
    have c₁ := core_cost E (S.erase x) x
    rw [insert_erase hx,he,h₄] at c₁
    have c₂ := core_cost E (S.erase x) z
    rw [hrest,full,hc] at c₂
    have := s.cost
    rw [size,exch]
    omega
  obtain ⟨T,ht,term⟩ := hs.finish
  have teq := eq_of_subset_of_card_le ht (by have := s.short q; have := term.short q; omega)
  have newstar : star (core E (exch S x z)) x = (star E x).erase A := by
    ext f
    have he₁ : f ∈ core E (S.erase x) ∧ x ∈ f ↔ f ∈ star E x := by rw [← he,mem_star]
    have he₂ : f ∈ star E z ↔ f = A ∨ f ∈ star (core E S) z := by rw [full,mem_insert]
    simp only [mem_star,mem_core,exch,disjoint_insert_right,mem_erase] at he₁ he₂ ⊢
    have hsep : Disjoint f S → x ∉ f := fun h' => disjoint_right.mp h' hx
    grind
  refine ⟨teq.symm ▸ term, by rw [newstar,card_erase_of_mem ha,h₄], ?_⟩
  intro f hf
  have hf' : f ∈ core E (S.erase x) := by
    exact mem_core.mpr ⟨(mem_core.mp hf).1,(disjoint_insert_right.mp (mem_core.mp hf).2).2⟩
  rw [s.restore q.toTight hx] at hf'
  exact (mem_union.mp hf').imp_right fun h' => (mem_star.mp h').2

end FourSets
