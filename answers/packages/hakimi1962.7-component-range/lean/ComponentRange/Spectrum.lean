module

public import ComponentRange.Realizations

public section

namespace ComponentRange

open Finset
variable {V : Type*} [DecidableEq V] {d : V → ℕ} {S A B : Finset V}
  {k l j : ℕ}

omit [DecidableEq V] in
private theorem low (pos : ∀ x ∈ S, 0 < d x) : S.card ≤ ∑ x ∈ S, d x := by
  simpa using sum_le_sum (s := S) (f := fun _ ↦ 1) (g := d) pos

omit [DecidableEq V] in
private theorem leaf (pos : ∀ x ∈ S, 0 < d x) (lt : (∑ x ∈ S, d x) < 2*S.card) :
    ∃ x ∈ S, d x = 1 := by
  by_contra h
  have two : ∀ x ∈ S, 2 ≤ d x := by
    intro x hx
    have := pos x hx
    have : d x ≠ 1 := fun eq ↦ h ⟨_,hx,eq⟩
    omega
  have lower : S.card * 2 ≤ ∑ x ∈ S, d x := by
    simpa using sum_le_sum (s := S) (f := fun _ ↦ 2) (g := d) two
  omega

private theorem refine_block (bal : Balanced d S) :
    ∃ t, 0 < t ∧ Packed (Full d) S t := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ok : S.card ≤ edges d S + 1
    · exact ⟨1,by omega,.one ⟨bal,ok⟩⟩
    obtain ⟨_,pos,eq,_⟩ := bal
    have le := low pos
    obtain ⟨x,hx,one⟩ := leaf pos (by omega)
    have ps : ∀ z ∈ S.erase x, 0 < d z := fun z hz ↦ pos z (mem_of_mem_erase hz)
    have ex := card_erase_add_one hx
    have sx := add_sum_erase S d hx
    obtain ⟨y,hy,two⟩ := leaf ps (by omega)
    have ey := card_erase_add_one hy
    have sy := add_sum_erase (S.erase x) d hy
    have yx := (mem_erase.mp hy).1
    have sub := (erase_subset y (S.erase x)).trans (erase_subset x S)
    have small : (S.erase x).erase y ⊂ S := ⟨sub,fun h ↦
      (mem_erase.mp (h (mem_of_mem_erase hy))).1 rfl⟩
    have rest : Balanced d ((S.erase x).erase y) := by
      refine make_balanced (m:=edges d S - 1) (card_pos.mp (by omega))
        (fun z hz ↦ pos z (sub hz)) (by omega) ?_
      intro z hz
      have a := card_erase_add_one (sub hz)
      have b := add_sum_erase S d (sub hz)
      have c := low (S:=S.erase z) (d:=d) (fun t ht ↦ pos t (mem_of_mem_erase ht))
      omega
    obtain ⟨t,_,p⟩ := ih _ small rest
    have dis : Disjoint ({x,y} : Finset V) ((S.erase x).erase y) := by simp
    have un : {x,y} ∪ (S.erase x).erase y = S := by
      rw [insert_union,singleton_union,insert_erase hy,insert_erase hx]
    have pair := equal_pair yx.symm (pos x hx) (one.trans two.symm)
    exact ⟨t+1,by omega,by rw [←un]; exact .add pair dis p⟩

private theorem refine_packing (p : Packed (Balanced d) S k) :
    ∃ t, k ≤ t ∧ Packed (Full d) S t := by
  induction k generalizing S with
  | zero =>
    rw [Packed] at p
    exact ⟨0,le_rfl,by rw [Packed]; exact p⟩
  | succ k ih =>
    rw [Packed] at p
    obtain ⟨A,B,rfl,dis,a,b⟩ := p
    obtain ⟨u,hu,pa⟩ := refine_block a
    obtain ⟨v,hv,pb⟩ := ih b
    exact ⟨u+v,by omega,pa.both pb dis⟩

private theorem erase_bound (p : Packed (Full d) S k) : Packed (Balanced d) S k :=
  p.change fun _ _ a ↦ a.1

private theorem collapse (p : Packed (Balanced d) S k) (h : 0 < k) : Balanced d S := by
  induction k generalizing S with
  | zero => omega
  | succ k ih =>
    rw [Packed] at p
    obtain ⟨A,B,rfl,dis,a,b⟩ := p
    by_cases z : k = 0
    · subst k
      rw [Packed] at b
      simpa [b] using a
    exact (combine a (ih b (by omega)) dis).1

private theorem coarsen (p : Packed (Balanced d) S k) (h : 0 < j) (le : j ≤ k) :
    Packed (Balanced d) S j := by
  induction j generalizing S k with
  | zero => omega
  | succ j ih =>
    by_cases z : j = 0
    · subst j
      exact .one (collapse p le)
    cases k with
    | zero => omega
    | succ k =>
      rw [Packed] at p
      obtain ⟨A,B,rfl,dis,a,b⟩ := p
      exact .add a dis (ih b (by omega) (by omega))

private theorem add_edges (a : Balanced d A) (p : Packed (Full d) B k) (dis : Disjoint A B) :
    edges d (A ∪ B) = edges d A + edges d B := by
  by_cases z : k = 0
  · subst k
    rw [Packed] at p
    simp [p,edges]
  exact (combine a (collapse (erase_bound p) (by omega)) dis).2

private theorem lower (p : Packed (Full d) S k) : S.card ≤ edges d S + k := by
  induction k generalizing S with
  | zero =>
    rw [Packed] at p
    simp [p]
  | succ k ih =>
    rw [Packed] at p
    obtain ⟨A,B,rfl,dis,a,b⟩ := p
    rw [card_union_of_disjoint dis,add_edges a.1 b dis]
    have := a.2
    have := ih b
    omega

/-- If there is an edge to spare above the forest bound, a block can be merged. -/
private theorem merge (p : Packed (Full d) S (k+2))
    (le : S.card ≤ edges d S + (k+1)) : Packed (Full d) S (k+1) := by
  induction k generalizing S with
  | zero =>
    have b := collapse (erase_bound p) (by omega)
    exact .one ⟨b,le⟩
  | succ k ih =>
    rw [Packed] at p
    obtain ⟨A,B,rfl,dis,a,b⟩ := p
    rw [card_union_of_disjoint dis, add_edges a.1 b dis] at le
    by_cases tree : edges d A < A.card
    · exact .add a dis (ih b (by omega))
    rw [Packed] at b
    obtain ⟨U,T,rfl,ut,u,t⟩ := b
    obtain ⟨au,at'⟩ := disjoint_union_right.mp dis
    obtain ⟨h,e⟩ := combine a.1 u.1 au
    rw [←union_assoc]
    refine .add ⟨h,?_⟩ (disjoint_union_left.mpr ⟨at',ut⟩) t
    rw [card_union_of_disjoint au,e]
    have := u.2
    omega

private theorem trim (p : Packed (Full d) S k) (pos : 0 < j) (le : j ≤ k)
    (low : S.card ≤ edges d S + j) : Packed (Full d) S j := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases top : j = k + 1
    · rwa [top]
    apply ih _ (by omega)
    cases k with
    | zero => omega
    | succ k => exact merge p (by omega)

theorem spectrum (pos : ∀ x ∈ S, 0 < d x) :
    Attains d S k ↔ Packed (Balanced d) S k ∧ S.card ≤ edges d S + k := by
  rw [realizes_iff pos]
  constructor
  · exact fun p ↦ ⟨erase_bound p,lower p⟩
  · rintro ⟨p,h⟩
    by_cases z : k = 0
    · subst k
      rw [Packed] at p ⊢
      exact p
    obtain ⟨t,le,q⟩ := refine_packing p
    exact trim q (by omega) le h

theorem interval (bal : Balanced d S) (hi : Attains d S k) (j : ℕ) :
    max 1 (S.card - edges d S) ≤ j → j ≤ k → Attains d S j := by
  intro low le
  exact (realizes_iff bal.2.1).mpr (trim ((realizes_iff bal.2.1).mp hi) (by omega) le (by omega))

theorem at_least (pos : ∀ x ∈ S, 0 < d x) (hk : 0 < k) :
    (∃ t, k ≤ t ∧ Attains d S t) ↔ Packed (Balanced d) S k := by
  constructor
  · rintro ⟨t,le,att⟩
    exact coarsen ((spectrum pos).mp att).1 hk le
  · intro p
    obtain ⟨t,le,q⟩ := refine_packing p
    exact ⟨t,le,(realizes_iff pos).mpr q⟩

theorem extrema (bal : Balanced d S) :
    ∃ M, Packed (Balanced d) S M ∧ (∀ t, Packed (Balanced d) S t → t ≤ M) ∧
      ∀ j, Attains d S j ↔ max 1 (S.card - edges d S) ≤ j ∧ j ≤ M := by
  classical
  let ok := (range (S.card + 1)).filter fun t ↦ Packed (Balanced d) S t
  have mem : ∀ t, Packed (Balanced d) S t → t ∈ ok :=
    fun t p ↦ mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (p.bound fun _ a ↦ a.1)),p⟩
  obtain ⟨M,hm,best⟩ := exists_max_image ok id ⟨_,mem 1 (.one bal)⟩
  have top : ∀ t, Packed (Balanced d) S t → t ≤ M := fun t p ↦ best t (mem t p)
  have pm : Packed (Balanced d) S M := (mem_filter.mp hm).2
  obtain ⟨t,le,q⟩ := refine_packing pm
  have eq := le_antisymm (top t (erase_bound q)) le
  subst t
  refine ⟨M,pm,top,fun j ↦ ⟨?_,fun ⟨lo,hi⟩ ↦
    interval bal ((realizes_iff bal.2.1).mpr q) j lo hi⟩⟩
  intro att
  obtain ⟨p,h⟩ := (spectrum bal.2.1).mp att
  have jp : j ≠ 0 := by
    rintro rfl
    rw [Packed] at p
    exact bal.1.ne_empty p
  exact ⟨by omega,top _ p⟩

end ComponentRange
