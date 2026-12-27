module

public import SafeSwitches.Free

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SafeSwitches

variable {V : Type} [DecidableEq V]

variable {W A B D F P J : Finset V} {G H L : Graph V} {u v x y z : V} {k q : ℕ}
variable {R B' : Finset V}

structure Piece (F : Finset V) (H : Graph V) (x : V) (R : Finset V) : Prop where
  start : x ∈ R
  sub : R ⊆ F
  closed : ∀ a ∈ R, ∀ b ∈ F, H a b → b ∈ R
  least : ∀ C ⊆ R, x ∈ C → (∀ a ∈ C, ∀ b ∈ F, H a b → b ∈ C) → R ⊆ C

theorem piece_exists (hx : x ∈ F) (H : Graph V) : ∃ R, Piece F H x R := by
  let S := F.powerset.filter fun C => x ∈ C ∧ ∀ a ∈ C, ∀ b ∈ F, H a b → b ∈ C
  have hf : F ∈ S :=
    mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl F),hx,fun _ _ _ hb _ => hb⟩
  obtain ⟨R, hr, m⟩ := S.exists_min_image card ⟨_,hf⟩
  obtain ⟨rf, xr, c⟩ := mem_filter.mp hr
  have s := mem_powerset.mp rf
  refine ⟨R, xr, s, c, fun C cr xc cl => ?_⟩
  have hc : C ∈ S := mem_filter.mpr ⟨mem_powerset.mpr (cr.trans s),xc,cl⟩
  exact (eq_of_subset_of_card_le cr (m _ hc)).symm.subset

theorem Piece.touches (r : Piece F H x R) (hs : Simple H) (hy : y ∈ R)
    (hx : x ∉ B) (h : y ∈ B) :
    ∃ a ∈ R, ∃ b ∈ R, a ∈ B ∧ b ∉ B ∧ H a b := by
  by_contra no
  have sub : R ⊆ R \ B := by
    apply r.least _ sdiff_subset (mem_sdiff.mpr ⟨r.start,hx⟩)
    intro a ha b hb g
    obtain ⟨ar,an⟩ := mem_sdiff.mp ha
    have br := r.closed _ ar _ hb g
    exact mem_sdiff.mpr ⟨br,fun hm => no ⟨b,br,a,ar,hm,an,hs.1 _ _ g⟩⟩
  exact (mem_sdiff.mp (sub hy)).2 h

/-- The smallest x-shore with v removed, its boundary with v removed,
    and the opposite shore. -/
structure Split (W : Finset V) (q : ℕ) (H : Graph V) (x u v : V)
    (A F P J : Finset V) : Prop extends Frame W q H x u v where
  small : Small W q H x u A
  f : F = A.erase v
  p : P = (bd W H A).erase v
  j : J = far W H A

namespace Split

variable (s : Split W q H x u v A F P J)
include s

theorem memF : y ∈ F ↔ y ≠ v ∧ y ∈ A := s.f ▸ mem_erase
theorem memP : y ∈ P ↔ y ≠ v ∧ y ∈ bd W H A := s.p ▸ mem_erase
theorem memJ : y ∈ J ↔ y ∈ W ∧ y ∉ A ∧ y ∉ bd W H A := by rw [s.j,mem_far]

theorem xf : x ∈ F := s.memF.mpr ⟨s.toFrame.xv,s.small.start⟩
theorem uj : u ∈ J := s.j.symm ▸ s.small.stop

theorem isF (e : y ∈ F) : y ∈ W.erase v :=
  mem_erase.mpr ⟨(s.memF.mp e).1,s.small.sub (s.memF.mp e).2⟩

theorem isP (e : y ∈ P) : y ∈ W.erase v :=
  mem_erase.mpr ⟨(s.memP.mp e).1,bd_sub (s.memP.mp e).2⟩

theorem sep (a : y ∈ F) (b : z ∈ J) : ¬H y z :=
  far_anti (s.memF.mp a).2 (s.j ▸ b)

theorem isJ (e : y ∈ J) : y ∈ W.erase v :=
  mem_erase.mpr ⟨fun m => s.sep s.xf e (m.symm ▸ s.simple.1 _ _ s.vx), (s.memJ.mp e).1⟩

theorem notF (e : y ∈ J) : y ∉ F :=
  fun h => (s.memJ.mp e).2.1 (s.memF.mp h).2

theorem notP (e : y ∈ J) : y ∉ P :=
  fun h => (s.memJ.mp e).2.2 (s.memP.mp h).2

theorem fp (e : y ∈ F) : y ∉ P :=
  fun h => (mem_bd.mp (s.memP.mp h).2).2.1 (s.memF.mp e).2

theorem partition (e : y ∈ W.erase v) : y ∈ F ∨ y ∈ P ∨ y ∈ J := by
  rw [s.memF, s.memP, s.memJ]
  rw [mem_erase] at e
  tauto

theorem bound : P.card ≤ q := by
  rw [s.p]
  exact le_trans card_erase_le s.small.bound

theorem vA (eq : P.card = q) : v ∈ A := by
  by_contra n
  have m := bd_intro s.vw n s.small.start (s.simple.1 _ _ s.vx)
  have c := card_erase_add_one m
  rw [s.p] at eq
  have := s.small.bound
  omega

theorem cap (eq : P.card = q) (e : y ∈ J) : ¬H v y :=
  far_anti (s.vA eq) (s.j ▸ e)

theorem hits (lt : P.card < q) : (J ∩ nbr W H v).Nonempty := by
  by_contra no
  have sub : bd W H J ⊆ P := by
    intro w hw
    have n : w ≠ v := by
      intro m
      obtain ⟨_,_,a,ha,g⟩ := mem_bd.mp hw
      exact no ⟨a,mem_inter.mpr ⟨ha, mem_nbr.mpr
        ⟨(s.memJ.mp ha).1,s.simple.1 _ _ (m ▸ g)⟩⟩⟩
    exact s.memP.mpr ⟨n,bd_far s.simple (s.j ▸ hw)⟩
  rw [s.j] at sub
  have sh := s.small.toShore.reverse s.simple
  exact Nat.not_le_of_lt lt <| le_trans
    (s.toSupport.weak.2 _ sh.sub ⟨_, sh.start⟩ ⟨_,sh.stop⟩) (card_le_card sub)

theorem noU (e : y ∈ F) : ¬H u y := fun g => s.sep e s.uj (s.simple.1 _ _ g)

theorem find (r : Piece F H x R) (g0 : Strong W (q+1) (minus (plus H x u) v x)) :
    ∃ y ∈ R, y ≠ x ∧ H v y := by
  by_contra none
  by_cases va : v ∈ A
  · let S := A \ R
    have vs : v ∈ S := mem_sdiff.mpr ⟨va,fun g => (s.memF.mp (r.sub g)).1 rfl⟩
    have sx : x ∉ S := fun h => (mem_sdiff.mp h).2 r.start
    have su : u ∉ S := fun h => (s.memJ.mp s.uj).2.1 (mem_sdiff.mp h).1
    have sub : bd W (minus (plus H x u) v x) S ⊆ bd W H A := by
      intro w hw
      obtain ⟨ww, wn, a, ha, e, en⟩ := mem_bd.mp hw
      have g : H a w := by
        unfold plus ends at e
        grind
      obtain ⟨aa, an⟩ := mem_sdiff.mp ha
      by_cases wa : w ∈ A
      · have wr : w ∈ R := Classical.byContradiction fun m => wn (mem_sdiff.mpr ⟨wa,m⟩)
        by_cases av : a = v
        · by_cases wx : w = x
          · exact (en (Or.inl ⟨av,wx⟩)).elim
          exact False.elim (none ⟨w,wr,wx,av ▸ g⟩)
        exact (an (r.closed _ wr _ (s.memF.mpr ⟨av,aa⟩) (s.simple.1 _ _ g))).elim
      exact bd_intro ww wa aa g
    have strong := g0.2 S (sdiff_subset.trans s.small.sub) ⟨_,vs⟩
      ⟨u, mem_far.mpr ⟨s.uW,su,fun e => (s.memJ.mp s.uj).2.2 (sub e)⟩⟩
    exact Nat.not_le_of_lt (Nat.lt_succ_self q) (le_trans strong
      (le_trans (card_le_card sub) s.small.bound))
  · have lim : P.card < q := by
      have b := s.bound
      exact lt_of_le_of_ne b (fun e => va (s.vA e))
    have fx : (bd W (minus (plus H x u) v x) R).card ≤ P.card + 1 := by
      apply le_remove_one (x := u)
      intro w hw
      obtain ⟨ww, wn, a, ha, g, en⟩ := mem_bd.mp hw
      rcases g with g | ⟨_,we⟩ | ⟨e,_⟩
      · by_cases wv : w = v
        · exact False.elim (none ⟨a,ha,fun e => en (.inr ⟨e,wv⟩),s.simple.1 _ _ (wv ▸ g)⟩)
        have wa : w ∉ A := fun z => wn (r.closed _ ha _ (s.memF.mpr ⟨wv,z⟩) g)
        exact mem_insert.mpr (.inr (s.memP.mpr ⟨wv,bd_intro ww wa (s.memF.mp (r.sub ha)).2 g⟩))
      · exact mem_insert.mpr (.inl we)
      · exact (s.notF s.uj (e ▸ r.sub ha)).elim
    have rr : R ⊆ W := r.sub.trans (fun _ ha => s.small.sub (s.memF.mp ha).2)
    have fe : u ∈ far W H R := mem_far'.mpr
      ⟨s.uW, fun m => s.notF s.uj (r.sub m), fun _ m => s.sep (r.sub m) s.uj⟩
    have := g0.bound rr ⟨_,r.start⟩ (s.toSupport.room ⟨_,fe⟩)
    omega

end Split

end SafeSwitches
