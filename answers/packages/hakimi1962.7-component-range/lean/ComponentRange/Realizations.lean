module

public import ComponentRange.Connected

public section

namespace ComponentRange

open Finset
variable {V : Type*} [DecidableEq V] {d : V → ℕ} {S A B : Finset V}
  {E F : List (V × V)} {k : ℕ}

theorem Closed.meet (a : Closed E A) (b : Closed E B) : Closed E (A ∩ B) := by
  intro e he
  simp only [mem_inter,a e he,b e he]

theorem Closed.rest (a : Closed E A) (b : Closed E B) : Closed E (A \ B) := by
  intro e he
  simp only [mem_sdiff,a e he,b e he]

theorem Component.separate (a : Component E A) (b : Component E B) :
    A = B ∨ Disjoint A B := by
  by_cases ne : (A ∩ B).Nonempty
  · have h := a.2.1.meet b.2.1
    exact .inl ((a.2.2 _ inter_subset_left ne h).symm.trans (b.2.2 _ inter_subset_right ne h))
  exact .inr (disjoint_left.mpr fun _ ha hb ↦ ne ⟨_,mem_inter.mpr ⟨ha,hb⟩⟩)

omit [DecidableEq V] in
theorem member : A ∈ components E S ↔ A ⊆ S ∧ Component E A := by
  classical
  simp [components]

private theorem decompose (cl : Closed E S) : ∃ t, Packed (Component E) S t := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases eq_empty_or_nonempty S with rfl | ne
    · exact ⟨0,by rw [Packed]⟩
    let ok := S.powerset.filter fun A ↦ A.Nonempty ∧ Closed E A
    have mem : S ∈ ok := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ne,cl⟩
    obtain ⟨A,ha,minA⟩ := exists_min_image ok card ⟨_,mem⟩
    obtain ⟨sub,ae,ac⟩ := mem_filter.mp ha
    replace sub := mem_powerset.mp sub
    have c : Component E A := by
      refine ⟨ae,ac,?_⟩
      intro B bs be bc
      exact eq_of_subset_of_card_le bs
        (minA B (mem_filter.mpr ⟨mem_powerset.mpr (bs.trans sub),be,bc⟩))
    have smaller : S \ A ⊂ S := by
      obtain ⟨x,hx⟩ := ae
      exact ⟨sdiff_subset,fun h ↦ (mem_sdiff.mp (h (sub hx))).2 hx⟩
    obtain ⟨k,p⟩ := ih _ smaller (cl.rest ac)
    exact ⟨k+1,by rw [Packed]; exact ⟨_,_,(union_sdiff_of_subset sub).symm,disjoint_sdiff,c,p⟩⟩

theorem count (pack : Packed (Component E) S k) : (components E S).card = k := by
  classical
  induction k generalizing S with
  | zero =>
    rw [Packed] at pack
    subst S
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro A ha
    obtain ⟨sub,ne,_⟩ := member.mp ha
    exact ne.ne_empty (subset_empty.mp sub)
  | succ k ih =>
    rw [Packed] at pack
    obtain ⟨A,B,rfl,dis,c,p⟩ := pack
    have eq : components E (A ∪ B) = insert A (components E B) := by
      ext C
      simp only [mem_insert,member]
      constructor
      · rintro ⟨sub,u⟩
        rcases u.separate c with rfl | h
        · exact .inl rfl
        exact .inr ⟨fun x hx ↦ (mem_union.mp (sub hx)).resolve_left (disjoint_left.mp h hx),u⟩
      · rintro (rfl | ⟨s,v⟩)
        · exact ⟨subset_union_left,c⟩
        exact ⟨s.trans subset_union_right,v⟩
    have out : A ∉ components E B := by
      intro h
      obtain ⟨x,hx⟩ := c.1
      exact disjoint_left.mp dis hx ((member.mp h).1 hx)
    rw [eq,card_insert_of_notMem out,ih p]

private def piece (E : List (V × V)) (A : Finset V) :=
  E.filter fun e ↦ decide (e.1 ∈ A)

private theorem degree_piece {x : V} (cl : Closed E A) (hx : x ∈ A) :
    degree (piece E A) x = degree E x := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    obtain ⟨u,v⟩ := e
    have h : u ∈ A ↔ v ∈ A := cl (u,v) (by simp)
    have tail := ih (fun e he ↦ cl e (List.mem_cons_of_mem _ he))
    by_cases hu : u ∈ A
    · simp [piece,hu] at tail ⊢
      exact tail
    have ux : u ≠ x := fun eq ↦ hu (eq.symm ▸ hx)
    have vx : v ≠ x := fun eq ↦ hu (h.mpr (eq.symm ▸ hx))
    simp [piece,hu,ux,vx] at tail ⊢
    exact tail

private theorem realize_part (r : Realizes d S E) (c : Component E A) (sub : A ⊆ S) :
    Realizes d A (piece E A) ∧ Component (piece E A) A := by
  have w : Within (piece E A) A := by
    intro e he
    obtain ⟨i,j⟩ := List.mem_filter.mp he
    have a := of_decide_eq_true j
    exact ⟨a,(c.2.1 e i).mp a,(r.1 _ i).2.2⟩
  refine ⟨⟨w,fun x hx ↦ (degree_piece c.2.1 hx).trans (r.2 x (sub hx))⟩,c.1,w.closed,?_⟩
  intro B bs bn bc
  refine c.2.2 B bs bn ?_
  intro e he
  by_cases a : e.1 ∈ A
  · exact bc e (List.mem_filter.mpr ⟨he,decide_eq_true a⟩)
  exact iff_of_false (fun h ↦ a (bs h)) (fun h ↦ a ((c.2.1 e he).mpr (bs h)))

omit [DecidableEq V] in
private theorem enlarge (c : Component E A) (w : Within F B) (dis : Disjoint A B)
    {G : List (V × V)} (join : ∀ e, e ∈ G ↔ e ∈ E ∨ e ∈ F) : Component G A := by
  refine ⟨c.1,?_,?_⟩
  · intro e he
    rcases (join _).mp he with h | h
    · exact c.2.1 e h
    exact iff_of_false (disjoint_right.mp dis (w e h).1) (disjoint_right.mp dis (w e h).2.1)
  · intro C cs cn cc
    exact c.2.2 _ cs cn (fun e he ↦ cc e ((join _).mpr (.inl he)))

theorem realizes_iff (pos : ∀ x ∈ S, 0 < d x) :
    Attains d S k ↔ Packed (Full d) S k := by
  constructor
  · rintro ⟨E,r,cnt⟩
    obtain ⟨t,pack⟩ := decompose r.1.closed
    have := (count pack).symm.trans cnt
    subst t
    exact pack.change fun A sub c ↦ (connected_iff (d:=d) (S:=A)
      (fun x hx ↦ pos x (sub hx))).mp ⟨_,realize_part r c sub⟩
  · intro p
    suffices ∃ E, Realizes d S E ∧ Packed (Component E) S k by
      obtain ⟨E,r,t⟩ := this
      exact ⟨E,r,count t⟩
    clear pos
    induction k generalizing S with
    | zero =>
      rw [Packed] at p
      subst S
      exact ⟨[],⟨by simp [Within],by simp⟩,by rw [Packed]⟩
    | succ k ih =>
      rw [Packed] at p
      obtain ⟨A,B,rfl,dis,a,b⟩ := p
      obtain ⟨E,r,c⟩ := (connected_iff a.1.2.1).mpr a
      obtain ⟨F,s,q⟩ := ih b
      refine ⟨E ++ F,⟨?_,?_⟩,.add (enlarge c s.1 dis (fun _ ↦ List.mem_append)) dis ?_⟩
      · intro e he
        rcases List.mem_append.mp he with h | h
        · obtain ⟨u,v,ne⟩ := r.1 e h
          exact ⟨mem_union_left _ u,mem_union_left _ v,ne⟩
        obtain ⟨u,v,ne⟩ := s.1 e h
        exact ⟨mem_union_right _ u,mem_union_right _ v,ne⟩
      · intro x hx
        rw [degree_append]
        rcases mem_union.mp hx with h | h
        · rw [r.2 _ h,outside s.1 (disjoint_left.mp dis h),add_zero]
        rw [s.2 _ h,outside r.1 (disjoint_right.mp dis h),zero_add]
      · exact q.change fun C sub u ↦ enlarge u r.1 (dis.symm.mono_left sub)
          (fun _ ↦ List.mem_append.trans or_comm)

end ComponentRange
