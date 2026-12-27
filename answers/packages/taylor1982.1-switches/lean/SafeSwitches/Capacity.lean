module

public import SafeSwitches.Corners

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SafeSwitches

variable {V : Type} [DecidableEq V]

variable {W A B D F P J : Finset V} {G H L : Graph V} {u v x y z : V} {k q : ℕ}
variable {R B' : Finset V}
variable {Z : Finset V} {K : V → Finset V}

namespace Split

variable (s : Split W q H x u v A F P J)
include s

theorem disjF {y₁ : V} (b : Block W q H x u v y B) (d : Block W q H x u v z D)
    (ne : y ≠ z) (e : y₁ ∈ F) (f : y₁ ∈ B) : y₁ ∉ D :=
  fun g => s.notF (s.j.symm ▸ s.toFrame.disjoint s.small b d ne (mem_inter.mpr ⟨f,g⟩)) e

theorem spread (eq : P.card = q) (hy : y ∈ F) (b : Block W q H x u v y B)
    (zero : (P ∩ B).card = 0) :
    bd (W.erase v) H (F ∩ B) = P := by
  have ub : u ∈ B := by
    rcases b.touch with h | h
    · exact h
    have m := s.chargeJ hy b (singleton_subset_iff.mpr s.uj) (singleton_subset_iff.mpr h)
    rw [card_singleton] at m
    omega
  have sub : bd (W.erase v) H (F ∩ B) ⊆ P := by
    intro a ha
    obtain ⟨hw,hn,c,hc,g⟩ := mem_bd.mp ha
    obtain ⟨cf,cb⟩ := mem_inter.mp hc
    rcases s.partition hw with af | ap | aj
    · have no : a ∉ B := fun e => hn (mem_inter.mpr ⟨af,e⟩)
      have m := s.right eq b ub (singleton_subset_iff.mpr (bd_intro hw no cb g))
        (singleton_subset_iff.mpr af)
      rw [card_singleton] at m
      omega
    · exact ap
    exact (s.sep cf aj g).elim
  exact eq_of_subset_of_card_le sub (eq.symm ▸ s.floorLeft hy b)

theorem spare (eq : P.card = q) (r : Piece F H x R) (hy : y ∈ R)
    (b : Block W q H x u v y B) :
    (((bd (W.erase v) H B ∩ F) \ bd (W.erase v) H (F ∩ B))).card + 1 ≤
      (P ∩ B).card := by
  let E := (bd (W.erase v) H B ∩ F) \ bd (W.erase v) H (F ∩ B)
  have d : E ⊆ bd (W.erase v) H B := sdiff_subset.trans inter_subset_left
  have f : E ⊆ F := sdiff_subset.trans inter_subset_right
  have miss (a) (ha : a ∈ E) : a ∉ bd (W.erase v) H (F ∩ B) := (mem_sdiff.mp ha).2
  rcases b.touch with ub | ub
  · have nx : x ∉ B := fun m => (mem_options.mp b.option).1 (b.unique x m s.vx).symm
    obtain ⟨a, ar, t, tr, ab, tb, g⟩ := r.touches s.simple hy nx b.start
    have no : t ∉ E := fun m => miss _ m (bd_intro (s.isF (r.sub tr))
      (fun j => tb (mem_inter.mp j).2) (mem_inter.mpr ⟨r.sub ar,ab⟩) g)
    have et : insert t E ⊆ bd (W.erase v) H B :=
      insert_subset (bd_intro (s.isF (r.sub tr)) tb ab g) d
    have m := s.right eq b ub et (insert_subset (r.sub tr) f)
    rw [card_insert_of_notMem no] at m
    exact m
  · have no : u ∉ E := fun m => s.notF s.uj (f m)
    have m := s.left (r.sub hy) b (insert_subset ub d) (by
      refine disjoint_insert_left.mpr ⟨?_,disjoint_left.mpr fun a ha => miss _ ha⟩
      intro e
      obtain ⟨_,_,a,ha,g⟩ := mem_bd.mp e
      exact s.sep (mem_inter.mp ha).1 s.uj g)
    rw [card_insert_of_notMem no] at m
    exact m

theorem exceptional (eq : P.card = q) (r : Piece F H x R) (hy : y ∈ R)
    (b : Block W q H x u v y B)
    (yn : y ∉ Z) (w : ∀ z ∈ Z, z ∈ F ∧ Block W q H x u v z (K z) ∧ (P ∩ K z).card = 0) :
    Z.card + 1 ≤ (P ∩ B).card := by
  let E := (bd (W.erase v) H B ∩ F) \ bd (W.erase v) H (F ∩ B)
  have m := s.spare eq r hy b
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (P ∩ B).card from by omega)
  obtain ⟨pp,pb⟩ := mem_inter.mp hp
  have hit (z : V) (hz : z ∈ Z) : ∃ a ∈ E, a ∈ K z := by
    obtain ⟨zf,d,zero⟩ := w z hz
    have ne : y ≠ z := fun j => yn (j.symm ▸ hz)
    have sp := s.spread eq zf d zero
    have pm : p ∈ bd (W.erase v) H (F ∩ K z) := sp.symm ▸ pp
    obtain ⟨_,_,a,ha,g⟩ := mem_bd.mp pm
    obtain ⟨af,ak⟩ := mem_inter.mp ha
    have ab : a ∉ B := s.disjF d b ne.symm af ak
    refine ⟨a,mem_sdiff.mpr ⟨mem_inter.mpr
      ⟨bd_intro (s.isF af) ab pb (s.simple.1 _ _ g),af⟩,?_⟩,ak⟩
    intro e
    obtain ⟨_,_,c,hc,ca⟩ := mem_bd.mp e
    obtain ⟨cf,cb⟩ := mem_inter.mp hc
    have ck := s.disjF b d ne cf cb
    have cp : c ∈ P := sp ▸ bd_intro (s.isF cf)
      (fun j => ck (mem_inter.mp j).2) (mem_inter.mpr ⟨af,ak⟩) (s.simple.1 _ _ ca)
    exact s.fp cf cp
  let f (z : V) := if h : z ∈ Z then (hit z h).choose else x
  have spec (z : V) (hz : z ∈ Z) : f z ∈ E ∧ f z ∈ K z := by
    simp only [f,dite_eq_left hz]
    exact (hit z hz).choose_spec
  have le : Z.card ≤ E.card := by
    apply card_le_card_of_injOn f
    · exact fun z hz => (spec z hz).1
    · intro a ha c hc e
      by_contra ne
      have fm := (mem_inter.mp (mem_sdiff.mp (spec _ ha).1).1).2
      exact s.disjF (w _ ha).2.1 (w _ hc).2.1 ne fm (spec _ ha).2 (e.symm ▸ (spec _ hc).2)
  exact le_trans (Nat.add_le_add_right le 1) m

end Split

end SafeSwitches
