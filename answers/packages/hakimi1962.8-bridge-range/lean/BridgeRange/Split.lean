module

public import BridgeRange.Join

public section

namespace BridgeRange

open Finset
variable {V : Type*} [DecidableEq V] {d : V → ℕ} {S A B : Finset V}
  {E F : List (V × V)} {x y : V} {b p k : ℕ}

omit [DecidableEq V] in
private theorem separate (w : Within E S) (f : V → Bool) (c : cut E f ≤ 1)
    (a : ∀ x ∈ S, f x = true → x ∈ A) (b : ∀ x ∈ S, f x = false → x ∈ B) :
    ∃ H L R, E.Perm (H ++ L ++ R) ∧ Link H A B ∧ Within L A ∧ Within R B ∧
      H.length = cut E f := by
  induction E with
  | nil =>
    exact ⟨[],[],[],List.Perm.refl _,⟨by simp,by simp⟩,by simp [Within],by simp [Within],rfl⟩
  | cons e E ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨hx,hy,ne⟩ := w (x,y) (by simp)
    rw [cut_cons] at c
    obtain ⟨H,L,R,u,h,l,r,t⟩ := ih (fun e he ↦ w e (List.mem_cons_of_mem _ he)) (by omega)
    have add (out : (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)) (diff : f x ≠ f y) :
        ∃ H L R, ((x,y)::E).Perm (H ++ L ++ R) ∧ Link H A B ∧ Within L A ∧ Within R B ∧
          H.length = cut ((x,y)::E) f := by
      simp [cross,diff] at c
      refine ⟨(x,y)::H,L,R,u.cons _,⟨?_,?_⟩,l,r,?_⟩
      · simp [t,c]
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact out
        · exact h.2 e he
      · simp [cross,diff,t,add_comm]
    cases fx : f x <;> cases fy : f y
    · exact ⟨H,L,(x,y)::R,(u.cons _).trans List.perm_middle.symm,h,l,
        r.cons (b x hx fx) (b y hy fy) ne,by simp [cross,fx,fy,t]⟩
    · exact add (.inr ⟨b x hx fx,a y hy fy⟩) (by simp [fx,fy])
    · exact add (.inl ⟨a x hx fx,b y hy fy⟩) (by simp [fx,fy])
    · refine ⟨H,(x,y)::L,R,?_,h,l.cons (a x hx fx) (a y hy fy) ne,r,
        by simp [cross,fx,fy,t]⟩
      exact (u.cons _).trans (List.perm_middle.symm.append (List.Perm.refl R))

theorem split_cut (w : Within E S) (h : ¬Robust E S) :
    ∃ A B : Finset V, S = A ∪ B ∧ Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
      ∃ H L R, E.Perm (H ++ L ++ R) ∧ Link H A B ∧ Within L A ∧ Within R B := by
  unfold Robust at h
  push Not at h
  obtain ⟨f,x,hx,y,hy,diff,c⟩ := h
  let A := S.filter fun z ↦ f z = true
  let B := S.filter fun z ↦ f z = false
  obtain ⟨H,L,R,u,h,l,r,_⟩ := separate (A := A) (B := B) w f (by omega)
    (fun _ hz q ↦ mem_filter.mpr ⟨hz,q⟩) (fun _ hz q ↦ mem_filter.mpr ⟨hz,q⟩)
  refine ⟨A,B,?_,?_,?_,?_,H,L,R,u,h,l,r⟩
  · ext z
    cases hf : f z <;> simp [A,B,hf]
  · exact disjoint_left.mpr fun z hz ht ↦ by
      have s := (mem_filter.mp hz).2
      have t := (mem_filter.mp ht).2
      simp_all only [Bool.false_eq_true]
  · by_cases v : f x = true
    · exact ⟨x,by simp [A,hx,v]⟩
    · exact ⟨y,by simp [A,hy]; cases fx : f x <;> cases fy : f y <;> simp_all⟩
  · by_cases v : f x = false
    · exact ⟨x,by simp [B,hx,v]⟩
    · exact ⟨y,by simp [B,hy]; cases fx : f x <;> cases fy : f y <;> simp_all⟩

theorem Plan.append {P : Finset V → ℕ → Prop} {j q : ℕ} (l : Plan P A b p)
    (r : Plan P B j q) (h : Disjoint A B) : Plan P (A ∪ B) (b+j) (p+q) := by
  induction l with
  | nil => simpa
  | @cons X Y u v z dis m t ih =>
    obtain ⟨s,a⟩ := disjoint_union_left.mp h
    rw [union_assoc,add_assoc,add_assoc]
    exact .cons (disjoint_union_right.mpr ⟨dis,s⟩) m (ih a)

theorem Plan.one {P : Finset V → ℕ → Prop} (h : P A b) : Plan P A b (nz b) := by
  simpa using Plan.cons (B := ∅) (by simp) h .nil

theorem good_of_robust (w : Within E S) (r : Robust E S) (ne : S.Nonempty)
    (cap : ∀ x ∈ S, degree E x ≤ d x) (total : ∑ x ∈ S, d x = 2*E.length + b) :
    Good d S b := by
  by_cases h : S.card = 1
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h
    have z : E = [] := by
      cases E with
      | nil => rfl
      | cons e E =>
        obtain ⟨a,b,t⟩ := w e (by simp)
        exact False.elim (t ((mem_singleton.mp a).trans (mem_singleton.mp b).symm))
    exact .inl ⟨x,rfl,by simpa [z] using total⟩
  have size : 2 ≤ S.card := by have := card_pos.mpr ne; omega
  have lo := fun (x) (hx : x ∈ S) ↦ robust_lower w r size hx
  have sum := mass w
  refine .inr ⟨size,fun x hx ↦ (lo x hx).trans (cap x hx),E.length,total,?_,?_⟩
  · have u := sum_le_sum lo
    simp at u
    omega
  · intro x hx
    have u := sum_le_sum (s := S.erase x) (fun z hz ↦ cap z (mem_of_mem_erase hz))
    have v := sum_erase_add S (degree E) hx
    have t := sum_erase_add S d hx
    have a := upper (x := x) w
    omega


private theorem side_deficit {H L : List (V × V)} (h : Link H A B) (w : Within L A)
    (cap : ∀ x ∈ A, degree H x + degree L x ≤ d x) :
    ∃ u, (∑ x ∈ A, d x) = 2*L.length + u ∧ H.length ≤ u ∧ ∀ x ∈ A, degree L x ≤ d x := by
  have le (x) (hx : x ∈ A) : degree L x ≤ d x := by have := cap x hx; omega
  have lo := sum_le_sum le
  rw [mass w] at lo
  refine ⟨(∑ x ∈ A, d x) - 2*L.length,by omega,?_,le⟩
  by_cases n : H.length = 0
  · simp [n]
  obtain ⟨x,hx,p⟩ := h.members (by omega)
  have c := cap x hx
  have more := sum_lt_sum le ⟨x,hx,by omega⟩
  rw [mass w] at more
  have := h.1
  omega

private theorem decompose_aux (n : ℕ) (size : S.card ≤ n) (w : Within E S)
    (cap : ∀ x ∈ S, degree E x ≤ d x) (total : ∑ x ∈ S, d x = 2*E.length + b) :
    ∃ p, Plan (Good d) S (2*bridges E + b) p ∧
      bridges E + nz (2*bridges E+b) ≤ p := by
  induction n using Nat.strong_induction_on generalizing S E b with
  | ind n ih =>
    by_cases empty : S = ∅
    · subst S
      have nil : E = [] := by
        cases E with
        | nil => rfl
        | cons e E => exact False.elim ((notMem_empty e.1) (w e (by simp)).1)
      subst E
      simp only [sum_empty,List.length_nil,mul_zero,zero_add] at total
      subst b
      exact ⟨0,.nil,le_rfl⟩
    by_cases r : Robust E S
    · rw [r.noBridges w,mul_zero,zero_add,zero_add]
      exact ⟨_,Plan.one (good_of_robust w r (ne_empty_iff_nonempty.mp empty) cap total),le_rfl⟩
    obtain ⟨A,B,rfl,dis,na,nb,H,L,R,u,h,l,r⟩ := split_cut w r
    rw [card_union_of_disjoint dis] at size
    have ap := card_pos.mpr na
    have bp := card_pos.mpr nb
    have more (x) (hx : x ∈ A ∪ B) : degree H x + degree L x + degree R x ≤ d x := by
      have z := cap x hx
      rwa [degree_perm u,degree_append,degree_append] at z
    obtain ⟨a,sa,ma,la⟩ := side_deficit (d := d) h l (by
      intro x hx
      have := more x (mem_union_left _ hx)
      omega)
    obtain ⟨b',sb,mb,lb⟩ := side_deficit (d := d) h.symm r (by
      intro x hx
      have := more x (mem_union_right _ hx)
      omega)
    obtain ⟨p,lp,bp'⟩ := ih A.card (by omega) (S := A) le_rfl l la sa
    obtain ⟨q,rq,bq'⟩ := ih B.card (by omega) (S := B) le_rfl r lb sb
    rw [sum_union dis,sa,sb,u.length_eq,List.length_append,List.length_append] at total
    rw [bridges_perm u,bridges_join l r dis h]
    refine ⟨p+q,?_,?_⟩
    · convert lp.append rq dis using 1
      omega
    · have := h.1
      unfold nz at *
      split_ifs at * <;> omega


theorem decompose (a : Attains d S k) :
    ∃ p, Plan (Good d) S (2*k) p ∧ k + nz k ≤ p := by
  obtain ⟨E,⟨w,r⟩,rfl⟩ := a
  have eq : ∑ x ∈ S, d x = 2*E.length + 0 := by
    rw [add_zero,← mass w]
    exact sum_congr rfl fun x hx ↦ (r x hx).symm
  obtain ⟨p,h,z⟩ := decompose_aux S.card le_rfl w (fun x hx ↦ (r x hx).le) eq
  rw [add_zero] at h z
  refine ⟨p,h,?_⟩
  unfold nz at *
  split_ifs at * <;> omega

theorem Plan.extract (h : Plan (Good d) S b p) (hx : x ∈ S) :
    ∃ A B u v q, S = A ∪ B ∧ Disjoint A B ∧ x ∈ A ∧ Good d A u ∧
      Plan (Good d) B v q ∧ b = u+v ∧ p = nz u+q := by
  induction h with
  | nil => simp at hx
  | @cons A B u v q dis g t ih =>
    rcases mem_union.mp hx with h | h
    · exact ⟨A,B,u,v,q,rfl,dis,h,g,t,rfl,rfl⟩
    obtain ⟨C,D,s,m,z,rfl,cd,member,f,N,rfl,rfl⟩ := ih h
    obtain ⟨ac,ad⟩ := disjoint_union_right.mp dis
    exact ⟨C,A ∪ D,s,u+m,nz u+z,union_left_comm _ _ _,
      disjoint_union_right.mpr ⟨ac.symm,cd⟩,member,f,.cons ad g N,add_left_comm _ _ _,
      add_left_comm _ _ _⟩

end BridgeRange
