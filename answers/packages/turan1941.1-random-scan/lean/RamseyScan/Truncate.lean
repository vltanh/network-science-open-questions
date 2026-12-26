module

public import RamseyScan.Defs
public import Mathlib.Data.Finset.Max

public section

namespace RamseyScan

open Finset Relation

variable {β : Type}

/-- Retain the full reachable graph, or cut at the root of a union
of entire child closures. -/
structure Cut (R : β → β → Prop) (start : β) (h : ℕ) where
  root : β
  full : Bool
  kept : Finset β
  inSet : root ∈ kept
  fromStart : ∀ v ∈ kept, ReflTransGen R start v
  fromRoot : ∀ v ∈ kept, ReflTransGen R root v
  shape : if full then root = start ∧ #kept < h else h ≤ #kept ∧ #kept < 2*h
  parent : ∀ v ∈ kept, v ≠ root → ∃ p ∈ kept, R p v
  closed : ∀ u ∈ kept, u ≠ root ∨ full = true → ∀ v, R u v → v ∈ kept

theorem truncate [Fintype β] (R : β → β → Prop) (start : β) (h : ℕ) (hh : 2 ≤ h)
    (clock : β → ℕ) (earlier : ∀ u v, R u v → clock v < clock u) :
    Nonempty (Cut R start h) := by
  classical
  let desc (u : β) := univ.filter (ReflTransGen R u)
  have mem {u v : β} : v ∈ desc u ↔ ReflTransGen R u v := by simp [desc]
  have self (u : β) : u ∈ desc u := mem.mpr .refl
  by_cases hsmall : #(desc start) < h
  · refine ⟨⟨start, true, desc start, self _, fun _ hv => mem.mp hv,
      fun _ hv => mem.mp hv, ?_, ?_, ?_⟩⟩
    · exact ⟨rfl,hsmall⟩
    · intro v hv hne
      obtain ⟨p,hp,hpv⟩ := (mem.mp hv).cases_tail.resolve_left hne
      exact ⟨p,mem.mpr hp,hpv⟩
    · exact fun u hu _ v huv => mem.mpr ((mem.mp hu).tail huv)
  let big := (desc start).filter fun v => h ≤ #(desc v)
  obtain ⟨r,hr,hmin⟩ := exists_min_image big clock
    ⟨start,mem_filter.mpr ⟨self _,Nat.le_of_not_lt hsmall⟩⟩
  obtain ⟨hrs,hrb⟩ := mem_filter.mp hr
  let children := univ.filter (R r)
  have child {v : β} : v ∈ children ↔ R r v := by simp [children]
  have short : ∀ v ∈ children, #(desc v) < h := by
    intro v hv
    by_contra! hvb
    have hv' := child.mp hv
    exact (earlier _ _ hv').not_ge (hmin v (mem_filter.mpr
      ⟨mem.mpr ((mem.mp hrs).tail hv'),hvb⟩))
  let cover (S : Finset β) := insert r (S.biUnion desc)
  have union {v : β} {S : Finset β} :
      v ∈ cover S ↔ v = r ∨ ∃ p ∈ S, ReflTransGen R p v := by
    simp only [cover,mem_insert,mem_biUnion,mem]
  have all : desc r ⊆ cover children := by
    intro v hv
    apply union.mpr
    rcases (mem.mp hv).cases_head with he|⟨p,hp,hv⟩
    · exact .inl he.symm
    · exact .inr ⟨p,child.mpr hp,hv⟩
  let candidates := children.powerset.filter fun S => h ≤ #(cover S)
  obtain ⟨S,hS,hleast⟩ := exists_min_image candidates Finset.card
    ⟨children,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,
      hrb.trans (card_le_card all)⟩⟩
  obtain ⟨hsub,hbig⟩ := mem_filter.mp hS
  have sub := mem_powerset.mp hsub
  have ne : S.Nonempty := by
    by_contra hs
    rw [not_nonempty_iff_eq_empty.mp hs] at hbig
    simp [cover] at hbig
    omega
  obtain ⟨w,hw⟩ := ne
  have hlt : #(cover (S.erase w)) < h := by
    by_contra! hge
    have le := hleast _ (mem_filter.mpr ⟨mem_powerset.mpr
      ((erase_subset w S).trans sub),hge⟩)
    exact (card_lt_card (erase_ssubset hw)).not_ge le
  have sm : #(cover S) < 2*h := by
    have he : cover S = cover (S.erase w) ∪ desc w := by
      ext x
      simp only [union,mem_union,mem,mem_erase]
      constructor
      · rintro (hx|⟨p,hp,hpx⟩)
        · exact .inl (.inl hx)
        by_cases he : p = w
        · subst p; exact .inr hpx
        · exact .inl (.inr ⟨p,⟨he,hp⟩,hpx⟩)
      · rintro ((hx|⟨p,hp,hpx⟩)|hwx)
        · exact .inl hx
        · exact .inr ⟨p,hp.2,hpx⟩
        · exact .inr ⟨w,hw,hwx⟩
    rw [he]
    have hw' := short _ (sub hw)
    have hu := card_union_le (cover (S.erase w)) (desc w)
    omega
  have reaches : ∀ v ∈ cover S, ReflTransGen R r v := by
    intro v hv
    rcases union.mp hv with rfl|⟨p,hp,hv⟩
    · exact .refl
    · exact .head (child.mp (sub hp)) hv
  refine ⟨⟨r,false,cover S,union.mpr (.inl rfl),
    fun v hv => (mem.mp hrs).trans (reaches v hv),reaches,?_,?_,?_⟩⟩
  · exact ⟨hbig,sm⟩
  · intro v hv hne
    obtain ⟨p,hp,hv⟩ := (union.mp hv).resolve_left hne
    rcases hv.cases_tail with rfl|⟨x,hx,hxv⟩
    · exact ⟨r,union.mpr (.inl rfl),child.mp (sub hp)⟩
    · exact ⟨x,union.mpr (.inr ⟨p,hp,hx⟩),hxv⟩
  · intro u hu hu' v huv
    obtain ⟨p,hp,hu⟩ := (union.mp hu).resolve_left (hu'.resolve_right (by decide))
    exact union.mpr (.inr ⟨p,hp,hu.tail huv⟩)

end RamseyScan
