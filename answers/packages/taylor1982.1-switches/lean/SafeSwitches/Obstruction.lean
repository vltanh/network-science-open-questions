module

public import SafeSwitches.Capacity

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SafeSwitches

variable {V : Type} [DecidableEq V]

variable {W A B D F P J : Finset V} {G H L : Graph V} {u v x y z : V} {k q : ℕ}
variable {R Y Z : Finset V} {K : V → Finset V}

def picks (W F : Finset V) (H : Graph V) (x v : V) : Finset V :=
  (F ∩ nbr W H v).erase x

namespace Split

variable (s : Split W q H x u v A F P J)
include s

theorem pik : y ∈ picks W F H x v ↔ y ∈ F ∧ y ≠ x ∧ H v y := by
  simp only [picks, mem_erase, mem_inter, mem_nbr]
  exact ⟨fun a => ⟨a.2.1,a.1,a.2.2.2⟩, fun a =>
    ⟨a.2.1,a.1,mem_of_mem_erase (s.isF a.1),a.2.2⟩⟩

theorem supply :
    (P \ nbr W H v).card + q + 1 ≤
      (picks W F H x v).card + (J ∩ nbr W H v).card + P.card := by
  have decomp : nbr W H v ⊆
      (F ∩ nbr W H v) ∪ (P ∩ nbr W H v) ∪ (J ∩ nbr W H v) := by
    intro a ha
    have nw : a ∈ W.erase v := mem_erase.mpr
      ⟨fun eq => s.simple.2 v (eq ▸ (mem_nbr.mp ha).2),(mem_nbr.mp ha).1⟩
    rcases s.partition nw with f | p | j
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨f,ha⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨p,ha⟩))
    exact mem_union_right _ (mem_inter.mpr ⟨j,ha⟩)
  have le := le_trans (card_le_card decomp) (card_union_le _ _)
  have le' := card_union_le (F ∩ nbr W H v) (P ∩ nbr W H v)
  have count := card_sdiff_add_card_inter P (nbr W H v)
  have c := card_erase_add_one (mem_inter.mpr ⟨s.xf,mem_nbr.mpr ⟨s.xW,s.vx⟩⟩)
  have := s.toFrame.many
  unfold picks
  omega

theorem reserved (yf : Y ⊆ F) (all : ∀ a ∈ Y, Block W q H x u v a (K a))
    (hy : y ∈ Y)
    (act : ∀ z ∈ Y \ Z, 0 < (P ∩ K z).card) :
    Y.card + (P ∩ K y).card ≤ (P \ nbr W H v).card + Z.card + 1 := by
  let M := (Y \ Z).erase y
  let O := P \ nbr W H v
  let E := P ∩ K y
  have cap (a : V) (ha : a ∈ Y) : P ∩ K a ⊆ O := by
    intro i hi
    obtain ⟨ip,ki⟩ := mem_inter.mp hi
    refine mem_sdiff.mpr ⟨ip, fun m => ?_⟩
    have eq := (all a ha).unique _ ki (mem_nbr.mp m).2
    have : a ∈ F := yf ha
    exact s.fp this (eq ▸ ip)
  have sep (a b i : V) (ha : a ∈ Y) (hb : b ∈ Y)
      (ia : i ∈ P ∩ K a) (ib : i ∈ P ∩ K b) : a = b := by
    by_contra ne
    have ij := s.toFrame.disjoint s.small (all a ha) (all b hb) ne
      (mem_inter.mpr ⟨(mem_inter.mp ia).2,(mem_inter.mp ib).2⟩)
    exact s.notP (s.j.symm ▸ ij) (mem_inter.mp ia).1
  have nonempty (a : V) (ha : a ∈ M) := card_pos.mp (act a (mem_of_mem_erase ha))
  let g (a : V) := if h : a ∈ M then (nonempty a h).choose else x
  have mem (a) (ha : a ∈ M) : g a ∈ P ∩ K a := by
    simp only [g,dite_eq_left ha]
    exact (nonempty a ha).choose_spec
  have inc : M ⊆ Y := (erase_subset _ _).trans sdiff_subset
  have count : M.card ≤ (O \ E).card := by
    apply card_le_card_of_injOn g
    · intro a ha
      exact mem_sdiff.mpr ⟨cap _ (inc ha) (mem a ha),fun m =>
        (mem_erase.mp ha).1 (sep _ _ _ (inc ha) hy (mem a ha) m)⟩
    · intro a ha b hb e
      exact sep _ _ _ (inc ha) (inc hb) (mem a ha) (e.symm ▸ mem b hb)
  have netCount := card_sdiff_add_card_eq_card (cap y hy)
  have c : Y ⊆ M ∪ insert y Z := by
    intro z hz
    simp only [M,mem_union,mem_insert,mem_erase,mem_sdiff]
    tauto
  have cnt := le_trans (card_le_card c) (card_union_le _ _)
  have := card_insert_le y Z
  unfold O E at *
  omega

theorem fail (bad : Fails W q H x u v)
    (g0 : Strong W (q+1) (minus (plus H x u) v x)) : False := by
  obtain ⟨R,r⟩ := piece_exists s.xf H
  obtain ⟨y,yr,yx,vy⟩ := s.find r g0
  let Y := picks W F H x v
  have hy : y ∈ Y := s.pik.mpr ⟨r.sub yr,yx,vy⟩
  have yf : Y ⊆ F := fun _ a => (s.pik.mp a).1
  have existsBlock (a : V) (ha : a ∈ Y) : ∃ B, Block W q H x u v a B := by
    obtain ⟨af,ax,va⟩ := s.pik.mp ha
    have au : a ≠ u := fun e => s.notF s.uj (e ▸ af)
    have opt := (mem_options (W := W) (H := H) (x := x) (u := u) (v := v)).mpr
      ⟨ax,mem_of_mem_erase (s.isF af),au,va,s.noU af⟩
    exact s.toFrame.block opt (s.small.restore s.toSupport (s.memF.mp af).2) (bad _ opt)
  let K a := if h : a ∈ Y then (existsBlock _ h).choose else ∅
  have all (a : V) (ha : a ∈ Y) : Block W q H x u v a (K a) := by
    simp only [K,dite_eq_left ha]
    exact (existsBlock _ ha).choose_spec
  have sup := s.supply
  change (P \ nbr W H v).card + q + 1 ≤ Y.card + (J ∩ nbr W H v).card + P.card at sup
  rcases s.bound.eq_or_lt with eq | lt
  · let Z := Y.filter fun a => (P ∩ K a).card = 0
    have pos (a) (ha : a ∈ Y \ Z) : 0 < (P ∩ K a).card :=
      Nat.pos_of_ne_zero fun e => (mem_sdiff.mp ha).2
        (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,e⟩)
    have yn : y ∉ Z := by
      intro m
      have zero := (mem_filter.mp m).2
      have := s.spare eq r yr (all y hy)
      omega
    have ext := s.exceptional (K := K) eq r yr (all y hy) yn (by
      intro a ha
      obtain ⟨ay,zero⟩ := mem_filter.mp ha
      exact ⟨yf ay,all _ ay,zero⟩)
    have low := s.reserved yf all hy pos
    have empty : J ∩ nbr W H v = ∅ := eq_empty_of_forall_notMem fun a ha =>
      s.cap eq (mem_inter.mp ha).1 (mem_nbr.mp (mem_inter.mp ha).2).2
    rw [empty,card_empty] at sup
    omega
  · have j := card_pos.mpr (s.hits lt)
    have pos (a) (ha : a ∈ Y \ ∅) : 0 < (P ∩ K a).card :=
      lt_of_lt_of_le j (s.countJ (yf (mem_sdiff.mp ha).1) (all a (mem_sdiff.mp ha).1))
    have low := s.reserved yf all hy pos
    rw [card_empty] at low
    have := s.countJ (yf hy) (all y hy)
    omega

end Split

end SafeSwitches
