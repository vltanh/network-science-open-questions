module

public import SafeSwitches.Shores

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SafeSwitches

variable {V : Type} [DecidableEq V]

variable {W A B D F P J : Finset V} {G H L : Graph V} {u v x y z : V} {k q : ℕ}

/-- H is the graph after ux has moved to vx. -/
structure Frame (W : Finset V) (q : ℕ) (H : Graph V) (x u v : V) : Prop
    extends Support W q H x u where
  vw : v ∈ W
  vx : H v x
  no : ¬H u x
  gap : degree W H u + 2 ≤ degree W H v

def options (W : Finset V) (H : Graph V) (x u v : V) : Finset V :=
  (only W H v u).erase x

theorem mem_options : y ∈ options W H x u v ↔
    y ≠ x ∧ y ∈ W ∧ y ≠ u ∧ H v y ∧ ¬H u y := by
  simp only [options, mem_erase, mem_only]

theorem Frame.vu (h : Frame W q H x u v) : v ≠ u := by
  intro e
  exact h.no (e ▸ h.vx)

theorem Frame.xv (h : Frame W q H x u v) : x ≠ v :=
  fun e => h.simple.2 v (e ▸ h.vx)

theorem Frame.many (h : Frame W q H x u v) :
    q + 2 ≤ (nbr W H v).card := le_trans
  (Nat.add_le_add_right (h.toSupport.weak.deg h.simple h.uW) _) h.gap

theorem bd_erase_sub (A W : Finset V) (H : Graph V) (v : V) :
    bd (W.erase v) H A ⊆ bd W H A := by
  intro b hb
  obtain ⟨bw, bn, a, ha, g⟩ := mem_bd.mp hb
  exact bd_intro (mem_of_mem_erase bw) bn ha g

theorem bd_restore_sub (nx : x ∉ A) (nu : u ∉ A) :
    bd W (plus H x u) A ⊆ bd W H A := by
  intro b hb
  simp only [mem_bd, plus, ends] at *
  grind

theorem Frame.avoid (h : Frame W q H x u v) (ha : A ⊆ W)
    (hn : A.Nonempty) (nx : x ∉ A) (nu : u ∉ A)
    (hc : q+1 ≤ (W \ A).card) : q+1 ≤ (bd W H A).card :=
  le_trans (h.full.bound ha hn hc) (card_le_card (bd_restore_sub nx nu))

theorem Frame.away (h : Frame W q H x u v) (ha : A ⊆ W)
    (hn : A.Nonempty) (nx : x ∉ A) (nu : u ∉ A)
    (hf : (far W H A).Nonempty) : q+1 ≤ (bd W H A).card :=
  h.avoid ha hn nx nu (h.toSupport.room hf)

theorem bd_restrict (e : ∀ a ∈ A, ¬H v a) (hs : Simple H) :
    bd W H A ⊆ bd (W.erase v) H A := by
  intro b hb
  obtain ⟨hw, hn, a, ha', g⟩ := mem_bd.mp hb
  have nv : b ≠ v := fun m => e a ha' (hs.1 _ _ (m ▸ g))
  exact bd_intro (mem_erase.mpr ⟨nv, hw⟩) hn ha' g

/-- A failed return transfer at y has a shore K meeting the neighbours
    of v just in y. Its boundary omits v in the induced graph. -/
structure Block (W : Finset V) (q : ℕ) (H : Graph V) (x u v y : V)
    (K : Finset V) : Prop where
  option : y ∈ options W H x u v
  sub : K ⊆ W.erase v
  start : y ∈ K
  unique : ∀ a ∈ K, H v a → a = y
  touch : u ∈ K ∨ u ∈ bd (W.erase v) H K
  size : (bd (W.erase v) H K).card = q
  connected : Strong (W.erase v) q (plus H u y)

theorem le_remove_one (h : A ⊆ insert x B) : A.card ≤ B.card + 1 :=
  le_trans (card_le_card h) (card_insert_le _ _)

theorem le_remove_two (h : A ⊆ insert x (insert y B)) : A.card ≤ B.card + 2 :=
  le_trans (le_remove_one h) (Nat.add_le_add_right (card_insert_le _ _) 1)

theorem Frame.block (h : Frame W q H x u v) (hy : y ∈ options W H x u v)
    (hg : Strong W (q+1) (plus H u y))
    (bad : ¬Strong W (q+1) (minus (plus H u y) v y)) :
    ∃ K, Block W q H x u v y K := by
  obtain ⟨yx, yw, yu, vy, uy⟩ := mem_options.mp hy
  have yv : y ≠ v := fun e => h.simple.2 v (e ▸ vy)
  have hs : Support W q (minus (plus H u y) v y) y v := by
    refine ⟨(h.simple.plusEdge yu.symm).minusEdge _ _, yw, h.vw, yv, hg.mono ?_⟩
    intro a b ab
    simp only [minus, plus, ends] at *
    grind
  obtain ⟨K, sh⟩ := hs.witness bad
  obtain ⟨_, nv, sep⟩ := mem_far'.mp sh.stop
  have kw : K ⊆ W.erase v := by
    intro a ha
    exact mem_erase.mpr ⟨fun e => nv (e ▸ ha), sh.sub ha⟩
  have unique (a) (ha : a ∈ K) (g : H v a) : a = y := by
    by_contra ne
    exact sep a ha ⟨Or.inl (h.simple.1 _ _ g), by unfold ends; grind⟩
  have kx : x ∉ K := fun e => yx (unique x e h.vx).symm
  have sub : bd (W.erase v) (plus H u y) K ⊆ bd W (minus (plus H u y) v y) K := by
    intro b hb
    obtain ⟨hw, hn, a, ha, g⟩ := mem_bd.mp hb
    have hv := (mem_erase.mp hw).1
    have hav := (mem_erase.mp (kw ha)).1
    exact bd_intro (mem_of_mem_erase hw) hn ha ⟨g, by unfold ends; grind⟩
  have low : q ≤ (bd (W.erase v) H K).card := by
    by_cases ku : u ∈ K
    · have small : bd (W.erase v) (plus H u y) K ⊆ bd (W.erase v) H K := by
        intro b hb
        have sy := sh.start
        simp only [mem_bd, plus, ends] at *
        grind
      have room : q ≤ ((W.erase v) \ K).card := by
        have d := hs.room ⟨_, sh.stop⟩
        have e : W \ K ⊆ insert v ((W.erase v) \ K) := by
          intro a ha
          simp only [mem_sdiff, mem_insert, mem_erase] at *
          grind
        have := le_remove_one e
        omega
      exact le_trans ((hg.delete h.vw).bound kw ⟨_, sh.start⟩ room) (card_le_card small)
    · have room := hs.room ⟨_, sh.stop⟩
      have d := h.avoid sh.sub ⟨_, sh.start⟩ kx ku room
      have c := le_remove_one (bd_delete W K H v)
      omega
  have up := le_trans (card_le_card sub) sh.bound
  have m : bd (W.erase v) H K ⊆ bd (W.erase v) (plus H u y) K := by
    intro a ha
    obtain ⟨hw, hn, w, hw', g⟩ := mem_bd.mp ha
    exact bd_intro hw hn hw' (.inl g)
  have eq := eq_of_subset_of_card_le m (le_trans up low)
  refine ⟨K, hy, kw, sh.start, unique, ?_, by rw [eq] at low ⊢; omega, hg.delete h.vw⟩
  by_cases ku : u ∈ K
  · exact .inl ku
  · right
    rw [eq]
    exact bd_intro (mem_erase.mpr ⟨h.vu.symm, h.uW⟩) ku sh.start (.inr (.inr ⟨rfl,rfl⟩))


theorem Frame.meeting (h : Frame W q H x u v)
    {B D : Finset V} (b : Block W q H x u v y B)
    (d : Block W q H x u v z D) (ne : y ≠ z) (m : (B ∩ D).Nonempty) :
    Shore W q H u x (B ∩ D) := by
  have bw := b.sub.trans (erase_subset _ _)
  have dw := d.sub.trans (erase_subset _ _)
  have closed : ∀ a ∈ B ∩ D, ¬H v a := by
    intro a ha g
    obtain ⟨hb, hd⟩ := mem_inter.mp ha
    exact ne ((b.unique a hb g).symm.trans (d.unique a hd g))
  have up : q ≤ (bd (W.erase v) H (B ∪ D)).card := by
    have room : q ≤ ((W.erase v) \ (B ∪ D)).card := by
      have left : nbr W H v ⊆ insert y (insert z ((W.erase v) \ (B ∪ D))) := by
        intro a ha
        obtain ⟨hw, e⟩ := mem_nbr.mp ha
        by_cases ab : a ∈ B
        · exact mem_insert.mpr (.inl (b.unique a ab e))
        by_cases ad : a ∈ D
        · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl (d.unique a ad e))))
        have av : a ≠ v := fun j => h.simple.2 v (j ▸ e)
        simp [hw, av, ab, ad]
      have l := le_remove_two left
      have := h.many
      omega
    have sub : bd (W.erase v) (plus H u y) (B ∪ D) ⊆ bd (W.erase v) H (B ∪ D) := by
      intro a ha
      have sy := b.start
      have su := b.touch
      simp only [mem_union, mem_bd, plus, ends] at ha su ⊢
      grind
    exact le_trans (b.connected.bound (union_subset b.sub d.sub)
      ⟨y,mem_union_left _ b.start⟩ room) (card_le_card sub)
  have bound : (bd W H (B ∩ D)).card ≤ q := by
    have a := bd_submod (W.erase v) H B D
    have c := card_le_card (bd_restrict (W := W) closed h.simple)
    rw [b.size, d.size] at a
    omega
  have sub : B ∩ D ⊆ W := inter_subset_left.trans bw
  have hf : (far W H (B ∩ D)).Nonempty := by
    have sub' : nbr W H v ⊆ W \ (B ∩ D) := by
      intro a ha
      exact mem_sdiff.mpr ⟨(mem_nbr.mp ha).1, fun e => closed a e (mem_nbr.mp ha).2⟩
    have r := card_le_card sub'
    have t := h.many
    have r' := card_sdiff_add_card_eq_card sub
    have := bd_partition sub H
    exact card_pos.mp (by omega)
  rcases h.toSupport.sides sub m hf bound with bad | good
  · exact (closed x bad.start h.vx).elim
  · exact good

theorem Frame.disjoint (h : Frame W q H x u v) (a : Small W q H x u A)
    {B D : Finset V} (b : Block W q H x u v y B)
    (d : Block W q H x u v z D) (ne : y ≠ z) :
    B ∩ D ⊆ far W H A := by
  intro w hw
  have sh := h.meeting b d ne ⟨w, hw⟩
  have sub := a.least _ (sh.reverse h.simple)
  exact (far_far h.simple sh.sub |>.trans (by
    intro t ht
    obtain ⟨tw, tn, te⟩ := mem_far'.mp ht
    exact mem_far'.mpr ⟨tw, fun hm => tn (sub hm), fun j hj => te j (sub hj)⟩)) hw

theorem Frame.separate (h : Frame W q H x u v) (g : Strong W (q+1) H)
    {B D : Finset V} (b : Block W q H x u v y B)
    (d : Block W q H x u v z D) (ne : y ≠ z) :
    Disjoint B D := by
  apply disjoint_left.mpr
  intro w hw hw'
  have sh := h.meeting b d ne ⟨w, mem_inter.mpr ⟨hw,hw'⟩⟩
  have lo := g.2 _ sh.sub ⟨_,sh.start⟩ ⟨_,sh.stop⟩
  have := sh.bound
  omega

end SafeSwitches
