module

public import SafeSwitches.Blocks

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SafeSwitches

variable {V : Type} [DecidableEq V]

variable {W A B D F P J : Finset V} {G H L : Graph V} {u v x y z : V} {k q : ℕ}

theorem Frame.count (h : Frame W q H x u v) :
    (only W H u v).card < (options W H x u v).card := by
  have ex : x ∈ only W H v u :=
    mem_only.mpr ⟨h.xW,h.ne,h.vx,h.no⟩
  have z := card_erase_add_one ex
  have r := card_sdiff_add_card_inter ((nbr W H u).erase v) (nbr W H v)
  have s := card_sdiff_add_card_inter ((nbr W H v).erase u) (nbr W H u)
  have equal : ((nbr W H u).erase v) ∩ nbr W H v =
      ((nbr W H v).erase u) ∩ nbr W H u := by
    ext a
    have nu := h.simple.2 u
    have nv := h.simple.2 v
    simp only [mem_inter, mem_erase, mem_nbr]
    grind
  rw [equal] at r
  have d := h.gap
  unfold degree at d
  unfold options only
  unfold only at z
  by_cases hu : H u v
  · have m := card_erase_add_one ((mem_nbr (W := W)).mpr ⟨h.vw,hu⟩)
    have n := card_erase_add_one ((mem_nbr (W := W)).mpr ⟨h.uW,h.simple.1 u v hu⟩)
    omega
  · have no : v ∉ nbr W H u := fun g => hu (mem_nbr.mp g).2
    have no' : u ∉ nbr W H v := fun g => hu (h.simple.1 _ _ (mem_nbr.mp g).2)
    rw [erase_eq_of_notMem no, erase_eq_of_notMem no'] at r
    rw [erase_eq_of_notMem no'] at s z
    rw [erase_eq_of_notMem no, erase_eq_of_notMem no']
    omega

theorem Frame.charge (h : Frame W q H x u v) (g : Strong W (q+1) H)
    (b : Block W q H x u v y B) : ∃ a ∈ B, a ∈ only W H u v := by
  have hits : ∃ a ∈ B, H u a := by
    rcases b.touch with e | e
    · by_contra no
      have nu : ¬H u v := fun f => (mem_options.mp b.option).2.2.1
        (b.unique u e (h.simple.1 u v f)).symm
      have sub : nbr W H u ⊆ bd (W.erase v) H B := by
        intro a ha
        obtain ⟨aw, f⟩ := mem_nbr.mp ha
        have av : a ≠ v := fun eq => nu (eq ▸ f)
        exact bd_intro (mem_erase.mpr ⟨av,aw⟩) (fun j => no ⟨a,j,f⟩) e f
      have lo := g.deg h.simple h.uW
      unfold degree at lo
      have up := card_le_card sub
      rw [b.size] at up
      omega
    · obtain ⟨_,_,a,ha,e⟩ := mem_bd.mp e
      exact ⟨a,ha,h.simple.1 _ _ e⟩
  obtain ⟨a, ha, e⟩ := hits
  obtain ⟨av, aw⟩ := mem_erase.mp (b.sub ha)
  refine ⟨a,ha,mem_only.mpr ⟨aw,av,e,fun f => ?_⟩⟩
  exact (mem_options.mp b.option).2.2.2.2 ((b.unique a ha f) ▸ e)

def Fails (W : Finset V) (q : ℕ) (H : Graph V) (x u v : V) : Prop :=
  ∀ y ∈ options W H x u v, ¬Strong W (q+1) (minus (plus H u y) v y)

theorem Frame.free (h : Frame W q H x u v) (g : Strong W (q+1) H)
    (bad : Fails W q H x u v) : False := by
  have all (y : V) (hy : y ∈ options W H x u v) :=
    h.block hy (g.mono fun _ _ e => Or.inl e) (bad _ hy)
  let f (y : V) := if hy : y ∈ options W H x u v then
      (h.charge g (all y hy).choose_spec).choose else u
  have spec (y) (hy : y ∈ options W H x u v) :
      f y ∈ (all y hy).choose ∧ f y ∈ only W H u v := by
    simp only [f, dite_eq_left hy]
    exact (h.charge g (all y hy).choose_spec).choose_spec
  apply Nat.not_le_of_lt h.count
  apply card_le_card_of_injOn f
  · exact fun y hy => (spec y hy).2
  · intro y hy z hz eq
    by_contra ne
    have d := h.separate g (all _ hy).choose_spec (all _ hz).choose_spec ne
    exact disjoint_left.mp d (spec _ hy).1 (eq.symm ▸ (spec _ hz).1)

end SafeSwitches
