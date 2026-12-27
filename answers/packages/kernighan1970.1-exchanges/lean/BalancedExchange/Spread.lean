module

public import BalancedExchange.RowMoves

@[expose] public section
open Finset
namespace BalancedExchange

open Sum
variable {q m n h p t : ℕ} {hm : 0 < m} {x : Layout q m n}

theorem layer_edits (loads : ExactLoads x hm p h) (height : h < n) (cap : 2*p ≤ m) :
    h*p ≤ edits (separate q m n) x := by
  classical
  have out (a : Fin h × Fin p) :
      ∃ v ∈ bandLayer q n hm p a.1.val,
        separate q m n (inl v) = inr (bandIndex hm a.1.val a.2) ∧
        separate q m n (inl v) ≠ x (inl v) :=
    row_exit loads height cap a.1.isLt (mem_image_of_mem _ (mem_univ _))
  choose v mem row diff using out
  let f (a : Fin h × Fin p) := (inl (v a) : Workers q m n ⊕ Couple q)
  have inj : Function.Injective f := by
    rintro ⟨t,i⟩ ⟨u,j⟩ eq
    have same := inl.inj eq
    rcases lt_trichotomy t.val u.val with l | e | g
    · exact (disjoint_left.mp (layer_exclusion l) (mem (t,i)) (same.symm ▸ mem (u,j))).elim
    · have val := (row (t,i)).symm.trans ((congrArg (fun z => separate q m n (inl z)) same).trans
        (row (u,j)))
      obtain rfl : t = u := Fin.ext e
      have := band_inj (hm := hm) cap t.val (show bandIndex hm t.val i = bandIndex hm t.val j from
        inr.inj val)
      rw [this]
    · exact (disjoint_left.mp (layer_exclusion g) (mem (u,j)) (same ▸ mem (t,i))).elim
  have sub : univ.image f ⊆ univ.filter (fun v => separate q m n v ≠ x v) := by
    intro y hy
    obtain ⟨a, _, rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_univ _, diff a⟩
  have le := card_le_card sub
  rw [card_image_of_injective _ inj, card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at le
  exact le

def oldDepartures (x : Layout q m n) :=
  (univ.filter fun v => separate q m n v ≠ x v).image (separate q m n)

theorem first_departure (hn : 2 ≤ n) (ok : obeys x) (all : ∀ i, merged x i) (i : Fin q) :
    inl (first i) ∈ oldDepartures x := by
  by_cases eq : x (inr (first i)) = inl (first i)
  · let v : Workers q m n := inl (inl (i, ⟨0, by omega⟩))
    refine mem_image.mpr ⟨inl v, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    intro same
    exact ok.2.2.1 i v ((all i).symm.trans (eq.trans same))
      (mem_image.mpr ⟨_, mem_univ _, rfl⟩)
  exact mem_image.mpr ⟨inr (first i), mem_filter.mpr ⟨mem_univ _, Ne.symm eq⟩, rfl⟩

theorem second_departure (ok : obeys x) (all : ∀ i, merged x i) (i : Fin q) :
    inl (second i) ∈ oldDepartures x := by
  by_cases eq : x (inr (second i)) = inl (second i)
  · let v : Workers q m n := inl (inr i)
    refine mem_image.mpr ⟨inl v, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    intro same
    have := ok.2.1 i v ((all i).trans (eq.trans same))
    simp [v, private_set, in_tokens] at this
  exact mem_image.mpr ⟨inr (second i), mem_filter.mpr ⟨mem_univ _, Ne.symm eq⟩, rfl⟩

end BalancedExchange
