module

public import ComponentRange.Matching

public section

namespace ComponentRange

open Finset
variable {V : Type*} [DecidableEq V] {d : V → ℕ} {S A B : Finset V}
  {k v : ℕ} {x y : V}

private def odds (d : V → ℕ) (S : Finset V) := S.filter fun x ↦ d x % 2 = 1

omit [DecidableEq V] in
private theorem mod_sum (d : V → ℕ) (S : Finset V) :
    (∑ x ∈ S, d x) % 2 = (odds d S).card % 2 := by
  rw [sum_nat_mod,odds,card_filter]
  congr 1
  exact sum_congr rfl fun i _ ↦ by split <;> omega

omit [DecidableEq V] in
private theorem mem_res : v ∈ residual d S ↔ (S.filter fun x ↦ d x = v).card % 2 = 1 := by
  constructor
  · exact fun h ↦ (mem_filter.mp h).2
  · intro h
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (S.filter fun x ↦ d x = v).card by omega)
    exact mem_filter.mpr ⟨mem_image.mpr ⟨x,mem_filter.mp hx⟩,h⟩

private theorem res_union (dis : Disjoint A B) :
    v ∈ residual d (A ∪ B) ↔ (v ∈ residual d A ↔ v ∉ residual d B) := by
  simp only [mem_res,filter_union,card_union_of_disjoint
    (dis.mono (filter_subset _ A) (filter_subset _ B))]
  omega

private theorem res_pair (ne : x ≠ y) (eq : d x = d y) :
    residual d {x,y} = ∅ := by
  apply eq_empty_of_forall_notMem
  intro v h
  rw [mem_res,card_filter,sum_pair ne,eq] at h
  split at h <;> omega

omit [DecidableEq V] in
private theorem weak : (residual d S).card ≤ S.card ∧
    (residualOdd d S).card ≤ (odds d S).card := by
  have sub : residual d S ⊆ S.image d := filter_subset ..
  refine ⟨(card_le_card sub).trans card_image_le,?_⟩
  have inj : residualOdd d S ⊆ (odds d S).image d := by
    unfold odds
    rw [←filter_image (p:= fun x : ℕ ↦ x % 2 = 1)]
    exact fun i hi ↦ mem_filter.mpr ⟨sub (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  exact (card_le_card inj).trans card_image_le

omit [DecidableEq V] in
private theorem strict (inj : Set.InjOn d S) : (residual d S).card = S.card ∧
    (residualOdd d S).card = (odds d S).card := by
  have eq : residual d S = S.image d := by
    apply Subset.antisymm (filter_subset ..)
    intro v h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have one : (S.filter fun y ↦ d y = d x) = {x} := by
      ext z
      simp only [mem_filter,mem_singleton]
      exact ⟨fun ⟨hz,e⟩ ↦ inj hz hx e,by rintro rfl; exact ⟨hx,rfl⟩⟩
    exact mem_filter.mpr ⟨h,by rw [one,card_singleton]⟩
  rw [residualOdd,eq,filter_image,card_image_of_injOn inj]
  exact ⟨rfl,card_image_of_injOn (fun _ ha _ hb ↦ inj (mem_filter.mp ha).1 (mem_filter.mp hb).1)⟩

private theorem block_bound (a : Balanced d S) :
    6 + (residual d S).card ≤ 3*S.card ∧
    4 + (residualOdd d S).card ≤ 2*S.card := by
  by_cases two : S.card = 2
  · obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp two
    have s := a.2.2.1
    rw [sum_pair ne] at s
    have := a.2.2.2 x (by simp)
    have := a.2.2.2 y (by simp)
    have e : d x = d y := by omega
    simp [residualOdd,res_pair ne e,two]
  have even := mod_sum d S
  rw [a.2.2.1] at even
  have le : (odds d S).card ≤ S.card := card_filter_le ..
  have := a.size
  have := weak (S:=S) (d:=d)
  omega

private theorem packed_bound (p : Packed (Balanced d) S k) :
    6*k + (residual d S).card ≤ 3*S.card ∧
    4*k + (residualOdd d S).card ≤ 2*S.card := by
  induction k generalizing S with
  | zero =>
    rw [Packed] at p
    simp [p,residualOdd,residual]
  | succ k ih =>
    rw [Packed] at p
    obtain ⟨A,B,rfl,dis,a,b⟩ := p
    have sub : residual d (A ∪ B) ⊆ residual d A ∪ residual d B := by
      intro v hv
      rw [res_union dis] at hv
      rw [mem_union]
      tauto
    have od : residualOdd d (A ∪ B) ⊆ residualOdd d A ∪ residualOdd d B := by
      unfold residualOdd
      rw [←filter_union]
      exact fun v h ↦ mem_filter.mpr ⟨sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    have := (card_le_card sub).trans (card_union_le _ _)
    have := (card_le_card od).trans (card_union_le _ _)
    have := block_bound a
    have := ih b
    rw [card_union_of_disjoint dis]
    omega

theorem parity_bound (pos : ∀ x ∈ S, 0 < d x) (a : Attains d S k) :
    6*k + (residual d S).card ≤ 3*S.card ∧
    4*k + (residualOdd d S).card ≤ 2*S.card :=
  packed_bound ((spectrum pos).mp a).1

private theorem pick (o e : ℕ) (lo : o ≤ (odds d S).card)
    (le : e + (odds d S).card ≤ S.card) :
    ∃ A ⊆ S, A.card = o+e ∧ (odds d A).card = o := by
  let even := S.filter fun z ↦ ¬d z % 2 = 1
  have total : (odds d S).card + even.card = S.card :=
    card_filter_add_card_filter_not _
  obtain ⟨O,so,co⟩ := exists_subset_card_eq lo
  obtain ⟨E,se,ce⟩ := exists_subset_card_eq (show e ≤ even.card by omega)
  have dis : Disjoint O E := disjoint_left.mpr fun _ ho he ↦
    (mem_filter.mp (se he)).2 (mem_filter.mp (so ho)).2
  have eq : odds d (O ∪ E) = O := by
    ext z
    rw [odds,mem_filter,mem_union]
    constructor
    · rintro ⟨h,p⟩
      exact h.resolve_right (fun hz ↦ (mem_filter.mp (se hz)).2 p)
    exact fun h ↦ ⟨.inl h,(mem_filter.mp (so h)).2⟩
  exact ⟨O ∪ E,union_subset (so.trans (filter_subset ..)) (se.trans (filter_subset ..)),
    by rw [card_union_of_disjoint dis,co,ce],by rw [eq,co]⟩

private theorem choice (even : (odds d S).card % 2 = 0)
    (size : 3*(k+2) ≤ S.card) (w : 4*(k+2) + (odds d S).card ≤ 2*S.card) :
    ∃ A ⊆ S, 3 ≤ A.card ∧ (odds d A).card % 2 = 0 ∧
      3*(k+1) + A.card ≤ S.card ∧
      4*(k+1) + (odds d S).card + 2*A.card ≤ 2*S.card + (odds d A).card := by
  by_cases zero : (odds d S).card = 0
  · obtain ⟨A,sub,c,h⟩ := pick 0 3 (d:=d) (S:=S) (by omega) (by omega)
    exact ⟨A,sub,by omega,by omega,by omega,by omega⟩
  by_cases all : (odds d S).card = S.card
  · obtain ⟨A,sub,c,h⟩ := pick 4 0 (d:=d) (S:=S) (by omega) (by omega)
    exact ⟨A,sub,by omega,by omega,by omega,by omega⟩
  have le : (odds d S).card ≤ S.card := card_filter_le ..
  obtain ⟨A,sub,c,h⟩ := pick 2 1 (d:=d) (S:=S) (by omega) (by omega)
  exact ⟨A,sub,by omega,by omega,by omega,by omega⟩

private theorem eligible (pos : ∀ x ∈ S, 0 < d x)
    (range : ∀ x ∈ S, ∀ y ∈ S, d x ≤ 2*d y + 1) (big : 3 ≤ S.card)
    (even : (∑ x ∈ S, d x) % 2 = 0) : Balanced d S := by
  have nz := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨y,hy,miny⟩ := exists_min_image S d nz
  refine ⟨nz,pos,by unfold edges; omega,?_⟩
  intro x hx
  have ex := card_erase_add_one hx
  have le := sum_le_sum (s:=S.erase x) (f:=fun _ ↦ d y) (g:=d)
    (fun z hz ↦ miny z (mem_of_mem_erase hz))
  rw [sum_const_nat (m:=d y) (fun _ _ ↦ rfl)] at le
  have h := (Nat.mul_le_mul_right (d y) (show 2 ≤ (S.erase x).card by omega)).trans le
  have := add_sum_erase S d hx
  have := range x hx y hy
  unfold edges
  omega

private theorem exact_packing (pos : ∀ x ∈ S, 0 < d x)
    (range : ∀ x ∈ S, ∀ y ∈ S, d x ≤ 2*d y + 1)
    (even : (∑ x ∈ S, d x) % 2 = 0)
    (first : 6*(k+1) + (residual d S).card ≤ 3*S.card)
    (second : 4*(k+1) + (residualOdd d S).card ≤ 2*S.card) :
    Packed (Balanced d) S (k+1) := by
  induction k generalizing S with
  | zero =>
    apply Packed.one
    by_cases big : 3 ≤ S.card
    · exact eligible pos range big even
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (show S.card = 2 by omega)
    have eq : d x = d y := by
      by_contra h
      have inj : Set.InjOn d (↑({x,y} : Finset V)) := by
        intro a ha b hb e
        simp only [mem_coe,mem_insert,mem_singleton] at ha hb
        grind
      rw [(strict inj).1] at first
      omega
    exact (equal_pair ne (pos x (by simp)) eq).1
  | succ k ih =>
    have step : ∃ A ⊆ S, Balanced d A ∧
        6*(k+1) + (residual d (S \ A)).card ≤ 3*(S \ A).card ∧
        4*(k+1) + (residualOdd d (S \ A)).card ≤ 2*(S \ A).card := by
      by_cases dup : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ d x = d y
      · obtain ⟨x,hx,y,hy,ne,eq⟩ := dup
        have sub : ({x,y} : Finset V) ⊆ S := insert_subset hx (singleton_subset_iff.mpr hy)
        have same : residual d S = residual d (S \ {x,y}) := by
          have dis : Disjoint ({x,y} : Finset V) (S \ {x,y}) := disjoint_sdiff
          ext v
          have h := res_union (d:=d) (v:=v) dis
          rw [union_sdiff_of_subset sub,res_pair ne eq] at h
          simpa using h
        have same' : residualOdd d S = residualOdd d (S \ {x,y}) := by
          rw [residualOdd,residualOdd,same]
        have card := card_sdiff_of_subset sub
        rw [show ({x,y} : Finset V).card = 2 by simp [ne]] at card
        rw [same] at first
        rw [same'] at second
        exact ⟨_,sub,(equal_pair ne (pos x hx) eq).1,by omega,by omega⟩
      have inj : Set.InjOn d S := by
        intro x hx y hy eq
        by_contra ne
        exact dup ⟨_,hx,_,hy,ne,eq⟩
      obtain ⟨r,o⟩ := strict inj
      rw [mod_sum] at even
      obtain ⟨A,sub,big,par,h,g⟩ := choice (d:=d) (S:=S) (k:=k) even (by omega) (by omega)
      have b := eligible (fun x hx ↦ pos x (sub hx))
        (fun x hx y hy ↦ range x (sub hx) y (sub hy)) big ((mod_sum d A).trans par)
      obtain ⟨m,u⟩ := weak (S:=S \ A) (d:=d)
      have ca := card_sdiff_of_subset sub
      have co : (odds d A).card + (odds d (S \ A)).card = (odds d S).card := by
        have dis : Disjoint A (S \ A) := disjoint_sdiff
        unfold odds
        rw [←card_union_of_disjoint (dis.mono (filter_subset ..) (filter_subset ..)),
          ←filter_union,union_sdiff_of_subset sub]
      exact ⟨A,sub,b,by omega,by omega⟩
    obtain ⟨A,sub,a,b,c⟩ := step
    have dis : Disjoint A (S \ A) := disjoint_sdiff
    have eq := sum_union (f:=d) dis
    rw [union_sdiff_of_subset sub,a.2.2.1] at eq
    have rest : (∑ x ∈ S \ A, d x) % 2 = 0 := by omega
    have t := ih (fun x hx ↦ pos x (sdiff_subset hx))
      (fun x hx y hy ↦ range x (sdiff_subset hx) y (sdiff_subset hy)) rest b c
    rw [←union_sdiff_of_subset sub]
    exact .add a dis t

theorem narrow (bal : Balanced d S) (range : ∀ x ∈ S, ∀ y ∈ S, d x ≤ 2*d y + 1) :
    Attains d S k ↔ max 1 (S.card - edges d S) ≤ k ∧
      6*k + (residual d S).card ≤ 3*S.card ∧
      4*k + (residualOdd d S).card ≤ 2*S.card := by
  constructor
  · intro att
    obtain ⟨_,_,_,spec⟩ := extrema bal
    exact ⟨((spec k).mp att).1,parity_bound bal.2.1 att⟩
  · rintro ⟨low,first,second⟩
    cases k with
    | zero => omega
    | succ k =>
      have even : (∑ x ∈ S, d x) % 2 = 0 := by rw [bal.2.2.1]; omega
      exact (spectrum bal.2.1).mpr ⟨exact_packing bal.2.1 range even first second,by omega⟩

end ComponentRange
