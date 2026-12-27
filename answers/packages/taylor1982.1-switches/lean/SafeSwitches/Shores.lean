module

public import SafeSwitches.Boundary

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SafeSwitches

variable {V : Type} [DecidableEq V]

variable {W A B D F P J : Finset V} {G H L : Graph V} {u v x y z : V} {k q : ℕ}

omit [DecidableEq V] in
theorem Simple.plusEdge (h : Simple G) (e : x ≠ u) : Simple (plus G x u) := by
  unfold Simple plus ends at *
  grind

omit [DecidableEq V] in
theorem Simple.minusEdge (h : Simple G) (x u : V) : Simple (minus G x u) := by
  unfold Simple minus ends at *
  grind

omit [DecidableEq V] in
theorem Simple.shiftEdge (h : Simple G) (e : v ≠ x) :
    Simple (shift G u v x) := (h.minusEdge _ _).plusEdge e

theorem clash (h : Simple G) (a : x ∈ only W G u v) :
    x ≠ u ∧ x ≠ v ∧ u ≠ v := by
  rw [mem_only] at a
  unfold Simple at h
  grind

theorem Legal.simple (h : Legal W G u v x y) (hs : Simple G) :
    Simple (swapEdges G u v x y) :=
  ((hs.shiftEdge (clash hs h.2.2.2.1).2.1.symm).plusEdge
    (clash hs h.2.2.2.2).2.1.symm).minusEdge _ _

theorem bd_plus_sub (W A : Finset V) (G : Graph V) (x u : V) :
    (bd W (plus G x u) A).card ≤ (bd W G A).card + 1 := by
  by_cases hx : x ∈ A
  · apply le_trans _ (card_insert_le u _)
    apply card_le_card
    intro a ha
    simp only [mem_bd, plus, ends, mem_insert] at *
    grind
  · apply le_trans _ (card_insert_le x _)
    apply card_le_card
    intro a ha
    simp only [mem_bd, plus, ends, mem_insert] at *
    grind

/-- An edge whose addition guarantees the required connectivity. -/
structure Support (W : Finset V) (q : ℕ) (G : Graph V) (x u : V) : Prop where
  simple : Simple G
  xW : x ∈ W
  uW : u ∈ W
  ne : x ≠ u
  full : Strong W (q+1) (plus G x u)

structure Shore (W : Finset V) (q : ℕ) (G : Graph V) (x u : V) (A : Finset V) : Prop where
  sub : A ⊆ W
  start : x ∈ A
  stop : u ∈ far W G A
  bound : (bd W G A).card ≤ q

theorem Support.room (h : Support W q G x u)
    (hf : (far W G A).Nonempty) : q+1 ≤ (W \ A).card := by
  obtain ⟨a, ha⟩ := hf
  have d := h.full.deg (h.simple.plusEdge h.ne) (mem_far.mp ha).1
  unfold degree at d
  apply le_trans d
  by_cases e : ∃ z ∈ A, plus G x u a z
  · obtain ⟨z, hz, g⟩ := e
    have haW := (mem_far.mp ha).1
    have han := (mem_far.mp ha).2.1
    have nz : z ∈ nbr W (plus G x u) a ∨ z ∉ W := by
      simp only [mem_nbr]
      grind
    have erased : (nbr W (plus G x u) a).erase z ⊆ (W \ A).erase a := by
      intro b hb
      obtain ⟨hbz, hb⟩ := mem_erase.mp hb
      obtain ⟨hw, hb⟩ := mem_nbr.mp hb
      apply mem_erase.mpr
      refine ⟨fun hba => (h.simple.plusEdge h.ne).2 a (hba ▸ hb), mem_sdiff.mpr ⟨hw, ?_⟩⟩
      intro ba
      have gn : ¬G a z := fun f => far_anti hz ha (h.simple.1 _ _ f)
      have bn : ¬G a b := fun f => far_anti ba ha (h.simple.1 _ _ f)
      unfold plus ends at g hb
      grind
    have ca := card_erase_add_one (mem_sdiff.mpr ⟨haW, han⟩)
    have cz := card_le_card erased
    rcases nz with nz | nz
    · have := card_erase_add_one nz
      omega
    · have hzn : z ∉ nbr W (plus G x u) a := fun d => nz (mem_nbr.mp d).1
      rw [erase_eq_of_notMem hzn] at cz
      omega
  · apply card_le_card
    intro b hb
    obtain ⟨hw, hb⟩ := mem_nbr.mp hb
    exact mem_sdiff.mpr ⟨hw, fun hm => e ⟨b, hm, hb⟩⟩

theorem Support.weak (h : Support W q G x u) : Strong W q G := by
  refine ⟨Nat.lt_trans (Nat.lt_succ_self _) h.full.1, fun A ha hn hf => ?_⟩
  have e := h.full.bound ha hn (h.room hf)
  have b := bd_plus_sub W A G x u
  omega

theorem Support.sides (h : Support W q G x u) (ha : A ⊆ W)
    (hn : A.Nonempty) (hf : (far W G A).Nonempty) (hb : (bd W G A).card ≤ q) :
    Shore W q G x u A ∨ Shore W q G u x A := by
  by_contra he
  have sub : bd W (plus G x u) A ⊆ bd W G A := by
    intro a hh
    by_contra bad
    obtain ⟨hw, no, b, ha', g | g⟩ := mem_bd.mp hh
    · exact bad (bd_intro hw no ha' g)
    · have farA := mem_far.mpr ⟨hw, no, bad⟩
      rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact he (.inl ⟨ha, ha', farA, hb⟩)
      · exact he (.inr ⟨ha, ha', farA, hb⟩)
  have low := h.full.bound ha hn (h.room hf)
  have up := card_le_card sub
  omega

theorem Shore.reverse (h : Shore W q G x u A) (hs : Simple G) :
    Shore W q G u x (far W G A) :=
  ⟨far_sub, h.stop, far_far hs h.sub h.start, le_trans (card_le_card (bd_far hs)) h.bound⟩

theorem Support.witness (h : Support W q G x u) (he : ¬Strong W (q+1) G) :
    ∃ A, Shore W q G x u A := by
  by_contra no
  apply he
  refine ⟨h.full.1, fun A ha hn hf => ?_⟩
  by_contra bad
  rcases h.sides ha hn hf (by omega) with w | w
  · exact no ⟨A, w⟩
  · exact no ⟨_, w.reverse h.simple⟩

theorem Support.meet (h : Support W q G x u) (a : Shore W q G x u A)
    (b : Shore W q G x u B) : Shore W q G x u (A ∩ B) := by
  refine ⟨(inter_subset_left.trans a.sub), mem_inter.mpr ⟨a.start, b.start⟩,
    mem_far'.mpr ⟨h.uW, fun z => (mem_far.mp a.stop).2.1 (mem_inter.mp z).1,
      fun _ z => far_anti (mem_inter.mp z).1 a.stop⟩, ?_⟩
  have f : u ∈ far W G (A ∪ B) := by
    refine mem_far'.mpr ⟨h.uW, ?_, ?_⟩
    · exact fun p => (mem_union.mp p).elim (mem_far.mp a.stop).2.1 (mem_far.mp b.stop).2.1
    intro z hz
    exact (mem_union.mp hz).elim (fun g => far_anti g a.stop) (fun g => far_anti g b.stop)
  have low := h.weak.2 _ (union_subset a.sub b.sub)
    ⟨x, mem_union_left B a.start⟩ ⟨_, f⟩
  have ba := a.bound
  have bb := b.bound
  have := bd_submod W G A B
  omega

structure Small (W : Finset V) (q : ℕ) (G : Graph V) (x u : V) (A : Finset V)
    : Prop extends Shore W q G x u A where
  least : ∀ B, Shore W q G x u B → A ⊆ B

theorem Support.least (h : Support W q G x u) (he : ¬Strong W (q+1) G) :
    ∃ A, Small W q G x u A := by
  let R := W.powerset.filter (Shore W q G x u)
  have mem (B : Finset V) : B ∈ R ↔ Shore W q G x u B := by
    simp only [R, mem_filter, mem_powerset]
    exact ⟨And.right, fun w => ⟨w.sub, w⟩⟩
  obtain ⟨B, hb⟩ := h.witness he
  obtain ⟨A, ha', hmin⟩ := R.exists_min_image card ⟨B, (mem B).mpr hb⟩
  have ha := (mem A).mp ha'
  refine ⟨A, ha, fun C hc => ?_⟩
  have hm := hmin _ ((mem _).mpr (h.meet ha hc))
  have e : A ∩ C = A := eq_of_subset_of_card_le inter_subset_left hm
  exact fun x hx => (mem_inter.mp (e.symm ▸ hx : x ∈ A ∩ C)).2

theorem Small.restore (ha : Small W q G x u A) (h : Support W q G x u)
    (hy : y ∈ A) : Strong W (q+1) (plus G u y) := by
  refine ⟨h.full.1, fun B hb hn hf => ?_⟩
  by_contra bad
  obtain ⟨z,hz⟩ := hf
  have f : z ∈ far W G B := by
    obtain ⟨zw, nb, ne⟩ := mem_far'.mp hz
    exact mem_far'.mpr ⟨zw, nb, fun _ hh g => ne _ hh (.inl g)⟩
  have sub : bd W G B ⊆ bd W (plus G u y) B := by
    intro z j
    obtain ⟨zw, nb, w, hw, g⟩ := mem_bd.mp j
    exact bd_intro zw nb hw (.inl g)
  have le := card_le_card sub
  have lo := h.weak.2 _ hb hn ⟨_,f⟩
  have eq := eq_of_subset_of_card_le sub (by omega)
  rcases h.sides hb hn ⟨_, f⟩ (by omega) with sh | sh
  · have j : u ∈ bd W (plus G u y) B :=
      bd_intro h.uW (mem_far.mp sh.stop).2.1 (ha.least _ sh hy) (.inr (.inr ⟨rfl,rfl⟩))
    exact (mem_far.mp sh.stop).2.2 (eq.symm ▸ j)
  · have g := ha.least _ (sh.reverse h.simple) hy
    have j : y ∈ bd W (plus G u y) B :=
      bd_intro (ha.sub hy) (mem_far.mp g).2.1 sh.start (.inr (.inl ⟨rfl,rfl⟩))
    exact (mem_far.mp g).2.2 (eq.symm ▸ j)

end SafeSwitches
