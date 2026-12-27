module

public import SeparableParts.Network

@[expose] public section

open Finset
open scoped Classical

namespace SeparableParts.Graph


def plus (A B : Adj) : Adj := fun x y => A x y + B x y

def edge (x y : ℕ) : Adj := fun u v =>
  if (u=x ∧ v=y) ∨ (u=y ∧ v=x) then 1 else 0

def restrict (A : Adj) (U : Finset ℕ) : Adj := fun x y =>
  if x ∈ U ∧ y ∈ U then A x y else 0

def pin (x y z : ℕ) : ℕ := if z=x ∨ z=y then 1 else 0

variable {A B : Adj} {U V W : Finset ℕ} {d f : ℕ → ℕ} {x y m : ℕ}

theorem row_plus : row (plus A B) V x = row A V x + row B V x := by
  simp [row,plus,sum_add_distrib]

theorem Undirected.plus (h : Undirected A) (h' : Undirected B) :
    Undirected (Graph.plus A B) := by
  constructor
  · intro x y
    rw [Graph.plus,h.symm x,h'.symm x]
    rfl
  intro x
  simp [Graph.plus,h.diag,h'.diag]

theorem Undirected.restrict (h : Undirected A) (U : Finset ℕ) :
    Undirected (Graph.restrict A U) := by
  constructor
  · intro x y
    simp only [Graph.restrict,h.symm x y,and_comm]
  intro x
  simp [Graph.restrict,h.diag]

theorem edge_ok (h : x ≠ y) : Undirected (edge x y) := by
  constructor
  · intro i j
    unfold edge
    split_ifs <;> tauto
  intro i
  simp only [edge]
  split_ifs <;> grind

theorem edge_row (hx : x ∈ V) (hy : y ∈ V) (z : ℕ) :
    row (edge x y) V z = pin x y z := by
  unfold row
  by_cases h : z=x
  · subst z
    rw [sum_eq_single_of_mem y hy]
    · simp [edge,pin]
    intro b _ hb
    unfold edge
    split_ifs <;> grind
  by_cases h' : z=y
  · subst z
    rw [sum_eq_single_of_mem x hx]
    · simp [edge,pin]
    intro b _ hb
    unfold edge
    split_ifs <;> grind
  rw [sum_eq_zero (fun i _ => by simp [edge,h,h'])]
  simp [pin,h,h']

theorem row_restrict (hu : U ⊆ V) (z : ℕ) :
    row (restrict A U) V z = if z ∈ U then row A U z else 0 := by
  by_cases hz : z ∈ U
  · rw [ite_eq_left hz]
    unfold row
    have he : ∑ i ∈ U, restrict A U z i = ∑ i ∈ V, restrict A U z i :=
      sum_subset hu (fun i _ hi => by simp [restrict,hi])
    rw [← he]
    exact sum_congr rfl (fun i hi => by simp [restrict,hz,hi])
  simp [row,restrict,hz]

theorem Connected.grow (h : Connected A U) (ha : Undirected A)
    (hx : x ∈ U) (hy : 0 < A x y) : Connected A (insert y U) := by
  intro W hw hn hc
  have hn' : (W ∩ U).Nonempty := by
    obtain ⟨z,hz⟩ := hn
    rcases mem_insert.mp (hw hz) with rfl | hm
    · have hyx := hc z hz x (mem_insert_of_mem hx) (by rwa [ha.symm])
      exact ⟨x,mem_inter.mpr ⟨hyx,hx⟩⟩
    exact ⟨z,mem_inter.mpr ⟨hz,hm⟩⟩
  have he := h (W ∩ U) inter_subset_right hn' (fun z hz t ht hz' =>
    mem_inter.mpr ⟨hc z (mem_inter.mp hz).1 t (mem_insert_of_mem ht) hz',ht⟩)
  have hu : U ⊆ W := by rw [← he];exact inter_subset_left
  exact Subset.antisymm hw (insert_subset (hc x (hu hx) y (mem_insert_self ..) hy) hu)

theorem connected_singleton (A : Adj) (x : ℕ) : Connected A {x} := by
  intro U hu hn _
  obtain ⟨y,hy⟩ := hn
  obtain rfl := mem_singleton.mp (hu hy)
  exact Subset.antisymm hu (singleton_subset_iff.mpr hy)

theorem path {V : Finset ℕ} (hn : 2 ≤ V.card) :
    ∃ (A : Adj) (x y : ℕ), x ∈ V ∧ y ∈ V ∧ x ≠ y ∧ Undirected A ∧ Connected A V ∧
        ∀ z ∈ V, row A V z + pin x y z = 2 := by
  by_cases h : V.card=2
  · obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp h
    refine ⟨edge x y,x,y,by simp,by simp,hxy,edge_ok hxy,?_,?_⟩
    · exact (connected_singleton _ y).grow (edge_ok hxy) (mem_singleton_self _) (by simp [edge])
    intro z hz
    rw [edge_row (by simp) (by simp)]
    simp at hz
    simp [pin,hz]
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < V.card by omega)
  obtain ⟨A,x,y,hx,hy,hxy,hu,hc,he⟩ := path (V:=V.erase a)
    (by rw [card_erase_of_mem ha];omega)
  have hxa := (mem_erase.mp hx).1
  have hya := (mem_erase.mp hy).1
  let B := plus (restrict A (V.erase a)) (edge x a)
  have hb : Undirected B := (hu.restrict _).plus (edge_ok hxa)
  refine ⟨B,a,y,ha,mem_of_mem_erase hy,hya.symm,hb,?_,?_⟩
  · have hc' : Connected B (V.erase a) := by
      apply hc.mono
      intro u hu v hv hp
      simp [B,plus,restrict,hu,hv]
      omega
    have ht := hc'.grow hb hx (y:=a) (by simp [B,plus,edge])
    rwa [insert_erase ha] at ht
  intro z hz
  rw [show B = _ from rfl,row_plus,row_restrict (erase_subset _ _),
    edge_row (mem_of_mem_erase hx) ha]
  by_cases hza : z=a
  · subst z
    simp [pin]
  have hm := mem_erase.mpr ⟨hza,hz⟩
  specialize he z hm
  rw [ite_eq_left hm]
  simp [pin,hza] at he ⊢
  split_ifs at he ⊢ <;> grind
termination_by V.card
decreasing_by rw [card_erase_of_mem ha]; omega

theorem cycle_connected (hn : 2 ≤ V.card) :
    ∃ A, Undirected A ∧ Connected A V ∧ ∀ z ∈ V, row A V z = 2 := by
  obtain ⟨A,x,y,hx,hy,hxy,hu,hc,he⟩ := path hn
  refine ⟨plus A (edge x y),hu.plus (edge_ok hxy),?_,?_⟩
  · exact hc.mono (fun i _ j _ ht => ht.trans_le (Nat.le_add_right _ _))
  intro z hz
  rw [row_plus,edge_row hx hy]
  exact he z hz

theorem Closed.rows (h : Closed A V U) (hu : U ⊆ V) (hx : x ∈ U) :
    row A U x = row A V x := by
  apply sum_subset hu
  intro y hy hn
  exact Nat.eq_zero_of_not_pos (fun hxy => hn (h x hx y hy hxy))

theorem cycle_nondegenerate (hn : 2 ≤ V.card) (ha : Undirected A)
    (hc : Connected A V) (he : ∀ z ∈ V, row A V z = 2) : Nonseparable A V := by
  refine ⟨hn,hc,?_⟩
  intro x hx U hu hne hh
  have hv := hu.trans (erase_subset x V)
  have hx' : x ∉ U := fun hx => notMem_erase x V (hu hx)
  have hsum : total A U + row A U x = U.card*2 := by
    unfold total
    rw [row,← sum_add_distrib]
    calc
      _ = ∑ _ ∈ U, (2:ℕ) := sum_congr rfl (fun z hz => by
        rw [hh.rows hu hz,ha.symm x,row_erase hx,he z (hv hz)])
      _ = _ := by simp
  have he' : U ≠ V := by intro hu';exact hx' (hu'.symm ▸ hx)
  obtain ⟨u,hu',v,hv',hvn,hpos⟩ := hc.cross hv hne he'
  have heq : v = x := by
    by_contra h
    exact hvn (hh u hu' v (mem_erase.mpr ⟨h,hv'⟩) hpos)
  subst v
  have hmin := (row_upper (A:=A) (x:=x) hu')
  rw [ha.symm u] at hpos
  have hl : 2 ≤ row A U x := by have := ha.even U;omega
  have ht : Closed A V (insert x U) := by
    intro i hi j hj hw
    rcases mem_insert.mp hi with hxi | hi
    · subst i
      by_contra hf
      have hm : insert j U ⊆ V := insert_subset hj hv
      have hk := sum_le_sum_of_subset (f:=A x) hm
      rw [sum_insert (by simp at hf;exact hf.2)] at hk
      have hr := he x hx
      unfold row at hr hl
      omega
    by_cases h : j=x
    · exact mem_insert.mpr (.inl h)
    exact mem_insert_of_mem (hh i hi j (mem_erase.mpr ⟨h,hj⟩) hw)
  have hfull := hc _ (insert_subset hx hv) (insert_nonempty ..) ht
  rw [← hfull, erase_insert hx']

theorem cycle_exists (hn : 2 ≤ V.card) :
    ∃ A, Undirected A ∧ Nonseparable A V ∧ ∀ z ∈ V, row A V z = 2 := by
  obtain ⟨A,hu,hc,he⟩ := cycle_connected hn
  exact ⟨A,hu,cycle_nondegenerate hn hu hc he,he⟩

end SeparableParts.Graph
