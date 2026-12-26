module

public import ComponentRange.Graph

public section

namespace ComponentRange

open Finset
variable {V : Type*} [DecidableEq V] {d : V → ℕ} {S A : Finset V}
  {E : List (V × V)} {x y : V}

private def drop (d : V → ℕ) (x y z : V) :=
  d z - ((if x = z then 1 else 0) + (if y = z then 1 else 0))

private theorem reduced {z : V} (pos : ∀ z ∈ S, 0 < d z) (ne : x ≠ y) (hz : z ∈ S) :
    (if x = z then 1 else 0) + (if y = z then 1 else 0) + drop d x y z = d z := by
  have := pos z hz
  unfold drop
  split_ifs <;> first | omega | grind

private theorem restore (pos : ∀ z ∈ S, 0 < d z) (sx : S = insert x A)
    (hy : y ∈ A) (ne : x ≠ y) (out : ∀ z ∈ S, z ∉ A → drop d x y z = 0)
    (r : Realizes (drop d x y) A E) (c : Component E A) :
    Realizes d S ((x,y)::E) ∧ Component ((x,y)::E) S := by
  have sub : A ⊆ S := by rw [sx]; exact subset_insert ..
  have hx : x ∈ S := by rw [sx]; simp
  have w : Within ((x,y)::E) S := by
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact ⟨hx,sub hy,ne⟩
    obtain ⟨u,v,p⟩ := r.1 _ h
    exact ⟨sub u,sub v,p⟩
  refine ⟨⟨w,?_⟩,⟨x,hx⟩,w.closed,?_⟩
  · intro z hz
    have h : degree E z = drop d x y z := by
      by_cases a : z ∈ A
      · exact r.2 z a
      rw [outside r.1 a,out z hz a]
    rw [degree_cons,h,reduced pos ne hz]
  · intro B bs be bc
    have link : x ∈ B ↔ y ∈ B := bc (x,y) (by simp)
    have meet : (A ∩ B).Nonempty := by
      obtain ⟨z,hz⟩ := be
      have p := bs hz
      rw [sx,mem_insert] at p
      rcases p with rfl | h
      · exact ⟨y,mem_inter.mpr ⟨hy,link.mp hz⟩⟩
      exact ⟨z,mem_inter.mpr ⟨h,hz⟩⟩
    have cl : Closed E (A ∩ B) := by
      intro e he
      simp only [mem_inter,(r.1 _ he).1,(r.1 _ he).2.1,true_and]
      exact bc e (List.mem_cons_of_mem _ he)
    have ab : A ⊆ B := inter_eq_left.mp (c.2.2 _ inter_subset_left meet cl)
    exact Subset.antisymm bs (by rw [sx]; exact insert_subset (link.mpr (ab hy)) ab)

private theorem single_edge (bal : Balanced d S) (two : S.card = 2) (m : edges d S = 1) :
    ∃ E, Realizes d S E ∧ Component E S := by
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp two
  have w : Within [(x,y)] {x,y} := by
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by simp,by simp,ne⟩
  refine ⟨[(x,y)],⟨w,?_⟩,bal.1,w.closed,?_⟩
  · intro z hz
    have h := bal.2.1 z hz
    have u := bal.2.2.2 z hz
    have eq : d z = 1 := by omega
    rw [eq]
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [degree,ne,ne.symm]
  · intro B sub be bc
    have link : x ∈ B ↔ y ∈ B := bc (x,y) (by simp)
    obtain ⟨z,hz⟩ := be
    have p := sub hz
    simp only [mem_insert,mem_singleton] at p
    have a : x ∈ B := p.elim (fun e ↦ e ▸ hz) (fun e ↦ link.mpr (e ▸ hz))
    exact Subset.antisymm sub (insert_subset a (singleton_subset_iff.mpr (link.mp a)))

private theorem sufficient (h : Full d S) : ∃ E, Realizes d S E ∧ Component E S := by
  induction m : edges d S using Nat.strong_induction_on generalizing S d with
  | ind n ih =>
    obtain ⟨bal,sz⟩ := h
    obtain ⟨ne,pos,total,bound⟩ := bal
    have size := (show Balanced d S from ⟨ne,pos,total,bound⟩).size
    by_cases small : n ≤ 1
    · exact single_edge ⟨ne,pos,total,bound⟩ (by omega) (by omega)
    obtain ⟨x,hx,minx⟩ := exists_min_image S d ne
    have ex := card_erase_add_one hx
    obtain ⟨y,hy,maxy⟩ := exists_max_image (S.erase x) d (card_pos.mp (by omega))
    obtain ⟨yx,ys⟩ := mem_erase.mp hy
    have xy := yx.symm
    have px := pos x hx
    have py : 1 < d y := by
      by_contra lt
      have one : (∑ z ∈ S, d z) = S.card * 1 := by
        apply sum_const_nat
        intro z hz
        have := pos z hz
        by_cases eq : z = x
        · subst z; have := minx y ys; omega
        have := maxy z (mem_erase.mpr ⟨eq,hz⟩)
        omega
      omega
    have total' : (∑ z ∈ S, drop d x y z) = 2*(n-1) := by
      have eq := sum_congr (s₁ := S) rfl (fun _ hz ↦ reduced pos xy hz)
      simp [sum_add_distrib,hx,ys] at eq
      omega
    have bound' : ∀ z ∈ S, drop d x y z ≤ n-1 := by
      intro z hz
      have bd := bound z hz
      by_cases zx : z = x
      · subst z; simp [drop,yx]; omega
      by_cases zy : z = y
      · subst z; simp [drop,xy]; omega
      have mx := maxy z (mem_erase.mpr ⟨zx,hz⟩)
      have sub : ({x,y,z} : Finset V) ⊆ S :=
        insert_subset hx (insert_subset ys (singleton_subset_iff.mpr hz))
      have le := sum_le_sum_of_subset_of_nonneg (f:=d) sub (fun _ _ _ ↦ Nat.zero_le _)
      rw [sum_insert (by simp [xy,(Ne.symm zx)]),sum_pair (Ne.symm zy)] at le
      simp [drop,(Ne.symm zx),(Ne.symm zy)]
      omega
    have red : ∀ z ∈ S, z ≠ x → 0 < drop d x y z := by
      intro z hz zx
      by_cases zy : z = y
      · subst z; simp [drop,xy]; omega
      simp [drop,(Ne.symm zx),(Ne.symm zy),pos z hz]
    have step : ∃ A, S = insert x A ∧ y ∈ A ∧ (∀ z ∈ S, z ∉ A → drop d x y z = 0) ∧
        Full (drop d x y) A ∧ edges (drop d x y) A = n-1 := by
      by_cases leaf : d x = 1
      · have zero : drop d x y x = 0 := by simp [drop,leaf,yx]
        have sum := add_sum_erase S (drop d x y) hx
        rw [zero,zero_add,total'] at sum
        have e : edges (drop d x y) (S.erase x) = n-1 := by unfold edges; omega
        refine ⟨S.erase x,(insert_erase hx).symm,hy,?_,⟨make_balanced ⟨_,hy⟩ ?_ sum ?_,
          by omega⟩,e⟩
        · intro z hz out
          by_cases t : z = x
          · exact t.symm ▸ zero
          exact (out (mem_erase.mpr ⟨t,hz⟩)).elim
        · exact fun z hz ↦ red z (mem_erase.mp hz).2 (mem_erase.mp hz).1
        · exact fun z hz ↦ bound' z (mem_of_mem_erase hz)
      · have e : edges (drop d x y) S = n-1 := by unfold edges; omega
        have low : S.card * 2 ≤ ∑ z ∈ S, d z := by
          simpa using sum_le_sum (s := S) (f := fun _ ↦ 2) (g := d)
            (fun z hz ↦ by have := minx z hz; omega)
        refine ⟨S,(insert_eq_of_mem hx).symm,ys,fun _ a h ↦ (h a).elim,
          ⟨make_balanced ne ?_ total' bound',by omega⟩,e⟩
        intro z hz
        by_cases t : z = x
        · subst z; simp [drop,yx]; omega
        exact red z hz t
    obtain ⟨A,eq,ya,out,full,e⟩ := step
    obtain ⟨E,r,c⟩ := ih (n-1) (by omega) full e
    exact ⟨_,restore pos eq ya xy out r c⟩

theorem connected_iff (pos : ∀ x ∈ S, 0 < d x) :
    (∃ E, Realizes d S E ∧ Component E S) ↔ Full d S :=
  ⟨fun ⟨_,r,c⟩ ↦ necessary pos r c,sufficient⟩

end ComponentRange
