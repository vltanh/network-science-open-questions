module

public import SeparableParts.High
public import SeparableParts.Even

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


/-- The equal-sum partition test at the rank bound. -/
def AtRank (s : Multiset ℕ) : Prop := Balanced s ∧ 2*s.card-2 ≤ s.sum/s.gcd

noncomputable def mostCount (s : Multiset ℕ) (m : ℕ) : ℕ :=
  if m+1 < s.card then m else
  if AtRank s then s.card-1 else
  if 2*s.card ≤ s.sum/s.gcd+4 then s.card-2 else
  if s.gcd = 2 then m/2 else s.card-3

noncomputable def mostConnected (s : Multiset ℕ) (m : ℕ) : ℕ :=
  if AtRank s then s.card-1 else
  if 2*s.card ≤ s.sum/s.gcd+3 then s.card-2 else
  if s.gcd = 2 then m+1-s.card else s.card-3

variable {s : Multiset ℕ} {b c m D : ℕ}

theorem Degrees.at_rank (d : Degrees s m D) : AtRank s ↔ Tree s := by
  rw [tree_iff]
  exact ⟨fun h => ⟨d.order,d.positive,h⟩,fun h => h.2.2⟩

theorem Degrees.small_scale_gcd (d : Degrees s m D)
    (hm : s.card ≤ m+1) (hs : s.sum/s.gcd+3 < 2*s.card) :
    2 ≤ s.gcd := by
  have := d.gcd_pos
  by_contra! h
  rw [show s.gcd=1 by omega,Nat.div_one,d.total] at hs
  omega

theorem Degrees.even_max (d : Degrees s m D)
    (hs : s.sum/s.gcd+3 < 2*s.card) (hg : s.gcd = 2) :
    IsGreatest {b | Attains s b} (m/2) ∧
    IsGreatest {b | Parts b 1 s} (m+1-s.card) := by
  have hd : Divides 2 s := fun _ hz => hg ▸ Multiset.gcd_dvd hz
  rw [hg,d.total] at hs
  obtain ⟨hu,hc⟩ := even_counts d.order d.positive hd d.total
    (fun z hz => (d.dominates z hz).trans d.bound) (by omega)
  refine ⟨⟨hu,?_⟩,⟨hc,?_⟩⟩
  · rintro b ⟨c,h⟩
    have := (h.parity hd).1
    have := d.total
    omega
  intro b h
  change Parts b 1 s at h
  have := (h.parity hd).2
  have := d.total
  omega

theorem Degrees.small_witness (d : Degrees s m D) (hm : s.card ≤ m+1)
    (hs : s.sum/s.gcd+3 < 2*s.card) (hg : s.gcd ≠ 2) :
    Parts (s.card-3) 1 s := by
  have := d.small_scale_gcd hm hs
  obtain ⟨b,hb,h⟩ := large_scale d (g:=s.gcd) (by omega) (fun _ hz => Multiset.gcd_dvd hz)
  have hh := h.small_scale d.order hs (.inl rfl)
  rwa [show s.card-3 = b by omega]

theorem most_connected (d : Degrees s m D) (hm : s.card ≤ m+1) :
    IsGreatest {b | Parts b 1 s} (mostConnected s m) := by
  unfold mostConnected
  split
  next h =>
    refine ⟨(d.at_rank.mp h).parts,?_⟩
    intro b hb
    change Parts b 1 s at hb
    have := hb.rank
    omega
  next h =>
    have ht : ¬Tree s := fun ht => h (d.at_rank.mpr ht)
    split
    next hs => exact ⟨(high_triangle d hs ht).parts,fun b hb => Parts.no_tree hb d.order ht⟩
    next hs =>
      have h' := lt_of_not_ge hs
      split
      next hg => exact (d.even_max h' hg).2
      next hg =>
        exact ⟨d.small_witness hm h' hg,
          fun b hb => Parts.small_scale hb d.order h' (.inl rfl)⟩

theorem most_count (d : Degrees s m D) :
    IsGreatest {b | Attains s b} (mostCount s m) := by
  unfold mostCount
  split
  next h =>
    refine ⟨⟨_,sparse d h.le⟩,?_⟩
    rintro b ⟨c,hb⟩
    have := hb.size.1
    have := d.total
    omega
  next h =>
    have hm := le_of_not_gt h
    split
    next ht =>
      refine ⟨⟨_,(d.at_rank.mp ht).parts⟩,?_⟩
      rintro b ⟨c,hb⟩
      obtain ⟨x,t,rfl⟩ := exists_head (s:=s) (by have := d.order;omega)
      have := hb.nonempty
      have := hb.rank
      omega
    next ht =>
      have nt : ¬Tree s := fun hw => ht (d.at_rank.mpr hw)
      split
      next hs =>
        refine ⟨?_,by rintro b ⟨c,hb⟩; exact hb.no_tree d.order nt⟩
        by_cases hh : 2*s.card ≤ s.sum/s.gcd+3
        · exact ⟨_,(high_triangle d hh nt).parts⟩
        have := d.order
        exact ⟨_,scaled d (by omega) (by omega)⟩
      next hs =>
        have h' : s.sum/s.gcd+3 < 2*s.card := by omega
        split
        next hg => exact (d.even_max h' hg).1
        next hg =>
          refine ⟨⟨_,d.small_witness hm h' hg⟩,?_⟩
          rintro b ⟨c,hb⟩
          exact hb.small_scale d.order h' (.inr (lt_of_not_ge hs))

end SeparableParts
