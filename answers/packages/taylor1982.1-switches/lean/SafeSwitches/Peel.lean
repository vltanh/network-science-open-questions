module

public import SafeSwitches.Walk

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SafeSwitches

variable {V : Type} [DecidableEq V]

variable {W A B D F P J : Finset V} {G H L : Graph V} {u v x y z : V} {k q : ℕ}
variable {s : ℕ}

omit [DecidableEq V] in
theorem nbr_sub : nbr W G x ⊆ W := fun _ h => (mem_nbr.mp h).1

theorem off_bound (hs : Simple G) (hx : x ∈ A) :
    degree W G x + 1 ≤ A.card + (bd W G A).card := by
  have sub : nbr W G x ⊆ A.erase x ∪ bd W G A := by
    intro b hb
    obtain ⟨bw, g⟩ := mem_nbr.mp hb
    by_cases m : b ∈ A
    · exact mem_union.mpr (.inl (mem_erase.mpr ⟨fun e => hs.2 x (e ▸ g),m⟩))
    exact mem_union.mpr (.inr (bd_intro bw m hx g))
  have := le_trans (card_le_card sub) (card_union_le _ _)
  have := card_erase_add_one hx
  unfold degree
  omega

theorem no_small_side (hs : Simple G) (hv : v ∈ Hubs W s (degree W G))
    (hp : Profile W k s (degree W G))
    (ha : A ⊆ W) (hn : A.Nonempty) (hf : v ∈ far W G A) :
    k ≤ (bd W G A).card := by
  obtain ⟨vw,cap⟩ := mem_filter.mp hv
  have sub : insert v A ⊆ W \ nbr W G v := by
    intro a hm
    rcases mem_insert.mp hm with e | e
    · subst a
      exact mem_sdiff.mpr ⟨vw,fun m => hs.2 _ (mem_nbr.mp m).2⟩
    exact mem_sdiff.mpr ⟨ha e, fun m => far_anti e hf (hs.1 _ _ (mem_nbr.mp m).2)⟩
  have size := card_le_card sub
  rw [card_insert_of_notMem (mem_far.mp hf).2.1] at size
  have room := card_sdiff_add_card_eq_card (nbr_sub (W := W) (G := G) (x := v))
  unfold degree at cap
  obtain ⟨a,aa,m⟩ := hp _ ha hn (by omega)
  have := off_bound (W := W) hs aa
  omega

/-- A high degree and the low-degree inequalities turn deletion into an equivalence. See `thm:peel`. -/
theorem peel (W : Finset V) (q s : ℕ) (G : Graph V) (v : V)
    (hs : Simple G) (hv : v ∈ Hubs W s (degree W G))
    (hp : Profile W (q+1) s (degree W G)) :
    Strong W (q+1) G ↔ Strong (W.erase v) q G := by
  have vw : v ∈ W := (mem_filter.mp hv).1
  refine ⟨fun h => h.delete vw, fun h => ?_⟩
  constructor
  · have := card_erase_add_one vw
    have := h.1
    omega
  intro A ha hn hf
  by_cases vc : v ∈ bd W G A
  · have sub : A ⊆ W.erase v := by
      intro a h
      exact mem_erase.mpr ⟨fun e => (mem_bd.mp vc).2.1 (e ▸ h), ha h⟩
    obtain ⟨z,hz⟩ := hf
    have far' : z ∈ far (W.erase v) G A := by
      obtain ⟨zw,zn,zh⟩ := mem_far.mp hz
      exact mem_far.mpr ⟨mem_erase.mpr ⟨fun e => zh (e.symm ▸ vc),zw⟩,
        zn,fun m => zh (bd_erase_sub _ _ _ _ m)⟩
    have d := h.2 _ sub hn ⟨_,far'⟩
    have m : bd (W.erase v) G A ⊆ (bd W G A).erase v := by
      intro w hw
      exact mem_erase.mpr ⟨(mem_erase.mp (bd_sub hw)).1, bd_erase_sub _ _ _ _ hw⟩
    have := card_le_card m
    have := card_erase_add_one vc
    omega
  by_cases va : v ∈ A
  · exact le_trans (no_small_side hs hv hp far_sub hf (far_far hs ha va))
      (card_le_card (bd_far hs))
  exact no_small_side hs hv hp ha hn (mem_far.mpr ⟨vw,va,vc⟩)

theorem degree_delete (hv : v ∈ W) (G : Graph V) (x : V) :
    degree (W.erase v) G x + (if G x v then 1 else 0) = degree W G x := by
  have eq : nbr (W.erase v) G x = (nbr W G x).erase v := by
    ext a
    simp only [mem_nbr,mem_erase,and_assoc]
  unfold degree
  rw [eq]
  by_cases e : G x v
  · simp only [ite_eq_left e]
    exact card_erase_add_one (mem_nbr.mpr ⟨hv,e⟩)
  · rw [ite_eq_right e,erase_eq_of_notMem (fun h => e (mem_nbr.mp h).2),Nat.add_zero]

theorem keep_profile (hv : v ∈ W) (hp : Profile W (q+1) s (degree W G)) :
    Profile (W.erase v) q s (degree (W.erase v) G) := by
  intro A ha hn hs
  obtain ⟨a,am,d⟩ := hp _ (ha.trans (erase_subset _ _)) hn hs
  refine ⟨a,am,?_⟩
  have := degree_delete hv G a
  split at this <;> omega

theorem keep_hubs (hv : v ∈ W) :
    (Hubs W s (degree W G)).erase v ⊆ Hubs (W.erase v) s (degree (W.erase v) G) := by
  intro a ha
  obtain ⟨ne,hm⟩ := mem_erase.mp ha
  obtain ⟨aw,d⟩ := mem_filter.mp hm
  refine mem_filter.mpr ⟨mem_erase.mpr ⟨ne,aw⟩,?_⟩
  have sz := card_erase_add_one hv
  have := degree_delete hv G a
  split at this <;> omega

theorem Same.trim (he : Same W G H) (gs : Simple G) (hs : Simple H)
    (hv : v ∈ W) (hn : nbr W G v = nbr W H v) : Same (W.erase v) G H := by
  have outside (a : V) : G v a ↔ H v a := by
    by_cases aw : a ∈ W
    · have e : a ∈ nbr W G v ↔ a ∈ nbr W H v := hn ▸ Iff.rfl
      simpa only [mem_nbr,aw,true_and] using e
    · exact ⟨fun e => hs.1 _ _ ((he.2 a aw _).mp (gs.1 _ _ e)),
        fun e => gs.1 _ _ ((he.2 a aw _).mpr (hs.1 _ _ e))⟩
  constructor
  · intro a ha
    have d := he.1 a (mem_of_mem_erase ha)
    have e : G a v ↔ H a v :=
      ⟨fun m => hs.1 _ _ ((outside _).mp (gs.1 _ _ m)),
        fun m => gs.1 _ _ ((outside _).mpr (hs.1 _ _ m))⟩
    have l := degree_delete hv G a
    have r := degree_delete hv H a
    rw [e] at l
    omega
  · intro a ha
    by_cases av : a = v
    · exact av.symm ▸ outside
    exact he.2 _ (fun m => ha (mem_erase.mpr ⟨av,m⟩))

theorem Same.grow (he : Same (W.erase v) G H) (gs : Simple G) (hs : Simple H)
    (hv : v ∈ W) : Same W G H := by
  have eq := he.2 v (notMem_erase _ _)
  constructor
  · intro a ha
    by_cases av : a = v
    · subst a
      unfold degree
      congr 1
      ext b
      simp only [mem_nbr,eq]
    have e : G a v ↔ H a v :=
      ⟨fun m => hs.1 _ _ ((eq _).mp (gs.1 _ _ m)),
        fun m => gs.1 _ _ ((eq _).mpr (hs.1 _ _ m))⟩
    rw [← degree_delete hv G,← degree_delete hv H,e,he.1 _ (mem_erase.mpr ⟨av,ha⟩)]
  · intro a ha
    exact he.2 _ (fun m => ha (mem_of_mem_erase m))

end SafeSwitches
