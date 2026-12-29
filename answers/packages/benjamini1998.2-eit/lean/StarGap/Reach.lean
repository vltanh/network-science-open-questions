module

public import StarGap.Atom

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarGap

open Function

variable {V B : Type} {X Y : B → Finset V} {A Z : V → Prop} {v : V}

theorem reach_base (h : A v) : reach A X v := fun _ _ hA => hA _ h

theorem reach_closed (X : B → Finset V) (A : V → Prop) : saturated X (reach A X) := by
  intro x u hu v hv hr W hW hA
  exact hW x u hu v hv (hr W hW hA)

theorem reach_mono (h : ∀ x, X x ⊆ Y x) (hr : reach A X v) : reach A Y v := by
  intro W hW hA
  exact hr W (fun x u hu v hv => hW x u (h x hu) v (h x hv)) hA

theorem crosses_mono (h : ∀ x, X x ⊆ Y x) (hc : crosses A Z X) : crosses A Z Y := by
  intro W hW hA
  exact hc W (fun x u hu v hv => hW x u (h x hu) v (h x hv)) hA

theorem closed_complement (h : saturated X A) : saturated X (fun v => ¬ A v) :=
  fun x u hu v hv hnu hv' => hnu (h x v hv u hu hv')

theorem meet_cross (ha : reach A X v) (hz : reach Z X v) : crosses A Z X := by
  intro W hW hA
  by_contra he
  exact hz _ (closed_complement hW)
    (fun u hu hw => he ⟨u, hu, hw⟩) (ha _ hW hA)

theorem crosses_iff (A Z : V → Prop) (X : B → Finset V) :
    crosses A Z X ↔ ∃ v, Z v ∧ reach A X v :=
  ⟨fun h => h _ (reach_closed X A) (fun _ => reach_base),
    fun ⟨_, hv, hr⟩ => meet_cross hr (reach_base hv)⟩

theorem crosses_comm {A Z : V → Prop} {X : B → Finset V} :
    crosses A Z X ↔ crosses Z A X := by
  have h {P Q : V → Prop} (hc : crosses P Q X) : crosses Q P X := by
    obtain ⟨v, hv, hr⟩ := (crosses_iff P Q X).mp hc
    exact meet_cross (reach_base hv) hr
  exact ⟨h, h⟩

theorem enlarge (X : B → Finset V) (x : B) {S : Finset V}
    (h : X x ⊆ S) : ∀ y, X y ⊆ update X x S y := by
  intro y
  by_cases hy : y = x
  · subst y
    simpa using h
  · rw [update_of_ne hy]

theorem avoid_update {x : B} {S : Finset V} (hn : ¬ crosses A Z X)
    (ha : ∀ u ∈ S, ¬ reach A X u) : ¬ crosses A Z (update X x S) := by
  intro hc
  have hW : saturated (update X x S) (reach A X) := by
    intro y u hu v hv hr
    by_cases hy : y = x
    · subst y
      exact (ha u (by simpa using hu) hr).elim
    · rw [update_of_ne hy] at hu hv
      exact reach_closed X A y u hu v hv hr
  exact hn ((crosses_iff _ _ _).mpr (hc _ hW (fun _ => reach_base)))

/-- After deleting x the red and blue sets are independent of the open subset at x. -/
def anchored (A Z : V → Prop) (X : B → Finset V) (x : B) (w z : V) : Prop :=
  ¬ crosses A Z (update X x ∅) ∧ reach A (update X x ∅) w ∧ reach Z (update X x ∅) z

def reconnect (A Z : V → Prop) (X : B → Finset V) (x : B) (S : Finset V) : Prop :=
  crosses A Z (update X x S)

def active (U : B → Finset V) (A Z : V → Prop) (x : B) (X : B → Finset V) : Prop :=
  ¬ reconnect A Z X x ∅ ∧ reconnect A Z X x (U x)

def rich (U : B → Finset V) (A Z : V → Prop) (x : B) (X : B → Finset V) : Prop :=
  ¬ reconnect A Z X x ∅ ∧
    ∃ F ∈ (U x).powersetCard 3, 2 ≤ multiplicity (U x) (reconnect A Z X x) F

theorem reconnect_inc (A Z : V → Prop) (X : B → Finset V) (x : B) :
    increasing (reconnect A Z X x) := by
  intro e F he hc
  unfold reconnect at *
  apply crosses_mono _ hc
  intro u
  by_cases hu : u = x
  · subst u; simpa using he
  · rw [update_of_ne hu, update_of_ne hu]

theorem anchored_ne {x : B} {w z : V} (h : anchored A Z X x w z) : w ≠ z := by
  rintro rfl
  exact h.1 (meet_cross h.2.1 h.2.2)

theorem anchored_cross {x : B} {w z : V} (h : anchored A Z X x w z)
    {S : Finset V} (hw : w ∈ S) (hz : z ∈ S) : reconnect A Z X x S := by
  have he := enlarge (update X x ∅) x (S := S) (by simp)
  rw [update_idem] at he
  have hr := reach_mono he h.2.1
  have hb := reach_mono he h.2.2
  exact meet_cross (reach_closed _ _ x w (by simpa using hw) z (by simpa using hz) hr) hb

theorem anchors {x : B} {S : Finset V} (hn : ¬ reconnect A Z X x ∅)
    (hc : reconnect A Z X x S) : ∃ w ∈ S, ∃ z ∈ S, anchored A Z X x w z := by
  unfold reconnect at *
  have hc' : crosses A Z (update (update X x ∅) x S) := by simpa using hc
  have red : ∃ w ∈ S, reach A (update X x ∅) w := by
    by_contra he
    exact avoid_update hn (fun w hw hw' => he ⟨w, hw, hw'⟩) hc'
  have blue : ∃ z ∈ S, reach Z (update X x ∅) z := by
    by_contra he
    exact avoid_update (mt crosses_comm.mpr hn)
      (fun z hz hz' => he ⟨z, hz, hz'⟩) (crosses_comm.mp hc')
  obtain ⟨w, hw, hr⟩ := red
  obtain ⟨z, hz, hb⟩ := blue
  exact ⟨w, hw, z, hz, hn, hr, hb⟩

theorem anchored_pair {x : B} {w z : V} {U F : Finset V}
    (h : anchored A Z X x w z) (hF : F ⊆ U) (hw : w ∈ F) (hz : z ∈ F) :
    ({w,z} : Finset V) ∈ (goodPairs U (reconnect A Z X x)).filter (· ⊆ F) := by
  have hp := insert_subset hw (singleton_subset_iff.mpr hz)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨hp.trans hF, card_pair (anchored_ne h)⟩,
    anchored_cross h (by simp) (by simp)⟩, hp⟩

theorem positive_multiplicity {x : B} {U F : Finset V} (hF : F ⊆ U)
    (hn : ¬ reconnect A Z X x ∅) (hc : reconnect A Z X x F) :
    1 ≤ multiplicity U (reconnect A Z X x) F := by
  obtain ⟨w, hw, z, hz, h⟩ := anchors hn hc
  exact card_pos.mpr ⟨_, anchored_pair h hF hw hz⟩

theorem rich_active {x : B} {U : B → Finset V} (h : rich U A Z x X) :
    active U A Z x X := by
  obtain ⟨hn, F, _, hm⟩ := h
  obtain ⟨e, he⟩ := card_pos.mp (show 0 < #((goodPairs (U x) (reconnect A Z X x)).filter
    (· ⊆ F)) from lt_of_lt_of_le (by decide : 0 < 2) hm)
  obtain ⟨he', hp⟩ := mem_filter.mp (mem_filter.mp he).1
  exact ⟨hn, reconnect_inc A Z X x (mem_powersetCard.mp he').1 hp⟩

theorem color_multiple {x : B} {w z y : V} {U : B → Finset V}
    (hw : w ∈ U x) (hz : z ∈ U x) (hy : y ∈ U x) (hyw : y ≠ w) (hyz : y ≠ z)
    (h : anchored A Z X x w z)
    (hc : reach A (update X x ∅) y ∨ reach Z (update X x ∅) y) :
    2 ≤ multiplicity (U x) (reconnect A Z X x) {y,w,z} := by
  let F : Finset V := {y,w,z}
  have hF : F ⊆ U x := insert_subset hy (insert_subset hw (singleton_subset_iff.mpr hz))
  apply one_lt_card.mpr
  refine ⟨{w,z}, anchored_pair h hF (by simp) (by simp), ?_⟩
  rcases hc with hr|hb
  · refine ⟨{y,z}, anchored_pair ⟨h.1, hr, h.2.2⟩ hF (by simp) (by simp), ?_⟩
    intro he
    have : y ∈ ({w,z} : Finset V) := by rw [he]; simp
    simp [hyw, hyz] at this
  · refine ⟨{w,y}, anchored_pair ⟨h.1, h.2.1, hb⟩ hF (by simp) (by simp), ?_⟩
    intro he
    have : y ∈ ({w,z} : Finset V) := by rw [he]; simp
    simp [hyw, hyz] at this

theorem color_rich {x : B} {w z y : V} {U : B → Finset V}
    (hw : w ∈ U x) (hz : z ∈ U x) (hy : y ∈ U x) (hyw : y ≠ w) (hyz : y ≠ z)
    (h : anchored A Z X x w z)
    (hc : reach A (update X x ∅) y ∨ reach Z (update X x ∅) y) :
    rich U A Z x X := by
  let F : Finset V := {y,w,z}
  have hF : F ⊆ U x := insert_subset hy (insert_subset hw (singleton_subset_iff.mpr hz))
  have h3 : #F = 3 := by
    rw [show F = insert y {w,z} from rfl, card_insert_of_notMem (by simp [hyw, hyz]),
      card_pair (anchored_ne h)]
  exact ⟨h.1, F, mem_powersetCard.mpr ⟨hF,h3⟩, color_multiple hw hz hy hyw hyz h hc⟩

theorem rich_triple {x : B} {U : B → Finset V} (h : rich U A Z x X) :
    ∃ F ∈ ((U x).powersetCard 3).filter (reconnect A Z X x),
      2 ≤ multiplicity (U x) (reconnect A Z X x) F := by
  obtain ⟨_, F, hF, hm⟩ := h
  obtain ⟨e, he⟩ := card_pos.mp (show 0 < #((goodPairs (U x) (reconnect A Z X x)).filter
    (· ⊆ F)) from lt_of_lt_of_le (by decide : 0 < 2) hm)
  exact ⟨F, mem_filter.mpr ⟨hF, reconnect_inc _ _ _ _
    (mem_filter.mp he).2 (mem_filter.mp (mem_filter.mp he).1).2⟩, hm⟩

/-- The square repair preserves a specified pair and adds at most the given ports. -/
theorem paint_anchored {x u : B} {w z y : V} {U : B → Finset V}
    (hu : u ≠ x) (huw : w ∈ U u) (huy : y ∈ U u)
    (hX : X u ⊆ U u) (h : anchored A Z X x w z) :
    ∃ S ∈ (U u).powerset, anchored A Z (update X u S) x w z ∧
      (reach A (update (update X u S) x ∅) y ∨ reach Z (update (update X u S) x ∅) y) ∧
      X u ⊆ S ∧ S ⊆ X u ∪ {w,y} := by
  by_cases hc : reach A (update X x ∅) y ∨ reach Z (update X x ∅) y
  · exact ⟨X u, mem_powerset.mpr hX, by
      rw [update_eq_self]
      exact ⟨h,hc,Subset.rfl,subset_union_left⟩⟩
  let L := update X x ∅
  have hlu : L u = X u := update_of_ne hu _ _
  have hn : ¬ crosses A Z L := h.1
  have lift (S : Finset V) (he : L u ⊆ S) (hS : S ⊆ U u)
      (hpart : S ⊆ L u ∪ {w,y}) (hd : ¬ crosses A Z (update L u S))
      (hy' : reach A (update L u S) y ∨ reach Z (update L u S) y) :
      ∃ S ∈ (U u).powerset, anchored A Z (update X u S) x w z ∧
      (reach A (update (update X u S) x ∅) y ∨ reach Z (update (update X u S) x ∅) y) ∧
      X u ⊆ S ∧ S ⊆ X u ∪ {w,y} := by
    refine ⟨S, mem_powerset.mpr hS, ?_, ?_, hlu ▸ he, hlu ▸ hpart⟩
    · unfold anchored
      rw [update_comm hu]
      exact ⟨hd, reach_mono (enlarge L u he) h.2.1, reach_mono (enlarge L u he) h.2.2⟩
    · rw [update_comm hu]
      exact hy'
  by_cases hb : ∃ v ∈ L u, reach Z L v
  · obtain ⟨v, hv, hvb⟩ := hb
    refine lift (insert y (L u)) (subset_insert _ _)
      (insert_subset huy (hlu.symm ▸ hX)) (insert_subset (by simp) subset_union_left)
      (avoid_update hn ?_) (Or.inr ?_)
    · intro w' hw' hr
      rcases mem_insert.mp hw' with he|hmem
      · subst w'; exact hc (Or.inl hr)
      · exact hn (meet_cross hr (reach_closed L Z u v hv w' hmem hvb))
    · exact reach_closed _ Z u v (by simp [hv]) y (by simp)
        (reach_mono (enlarge L u (subset_insert _ _)) hvb)
  · refine lift (insert y (insert w (L u)))
      ((subset_insert _ _).trans (subset_insert _ _))
      (insert_subset huy (insert_subset huw (hlu.symm ▸ hX)))
      (insert_subset (by simp) (insert_subset (by simp) subset_union_left)) ?_ (Or.inl ?_)
    · apply mt crosses_comm.mp
      refine avoid_update (mt crosses_comm.mpr hn) ?_
      intro v hv hvb
      rcases mem_insert.mp hv with rfl | hv
      · exact hc (Or.inr hvb)
      rcases mem_insert.mp hv with rfl | hv
      · exact hn (meet_cross h.2.1 hvb)
      exact hb ⟨v, hv, hvb⟩
    · exact reach_closed _ A u w (by simp) y (by simp)
        (reach_mono (enlarge L u ((subset_insert _ _).trans (subset_insert _ _))) h.2.1)

/-- One exterior star suffices to supply a third colored port along a square. -/
theorem paint_square {x u : B} {w z y : V} {U : B → Finset V}
    (hw : w ∈ U x) (hz : z ∈ U x) (hy : y ∈ U x) (hyw : y ≠ w) (hyz : y ≠ z)
    (hu : u ≠ x) (huw : w ∈ U u) (huy : y ∈ U u)
    (hX : X u ⊆ U u) (h : anchored A Z X x w z) :
    ∃ S ∈ (U u).powerset, rich U A Z x (update X u S) := by
  obtain ⟨S,hS,ha,hc,_⟩ := paint_anchored hu huw huy hX h
  exact ⟨S,hS,color_rich hw hz hy hyw hyz ha hc⟩

end StarGap
