module

public import CriticalExit.Space

@[expose] public section

open Finset
open scoped Classical
namespace CriticalExit

variable {I V : Type*} {s a b : Finset I} {g : I → Bond V}
    {x y u v : V} {U C S : Finset V} {i : I}

lemma take_old (ha : a ⊆ s) (hb : b ⊆ s) (he : (g i).allows u v) (hu : u ∈ C) :
    i ∈ splice (touches g s C) a b ↔ i ∈ a := by
  have test (hi : i ∈ s) : i ∈ touches g s C := by
    apply mem_filter.mpr
    refine ⟨hi,?_⟩
    exact he.elim (fun h => .inl (h.1.symm ▸ hu)) (fun h => .inr (h.2.2.symm ▸ hu))
  exact ⟨fun hi => (splice_first (test (splice_sub ha hb hi))).mp hi,
    fun hi => (splice_first (test (ha hi))).mpr hi⟩

lemma take_new (he : (g i).allows u v) (hu : u ∉ C) (hv : v ∉ C) :
    i ∈ splice (touches g s C) a b ↔ i ∈ b := by
  apply splice_second
  intro hi
  have h := (mem_filter.mp hi).2
  rcases he with e|e
  · exact (h.elim (fun h => hu (e.1 ▸ h)) (fun h => hv (e.2 ▸ h)))
  · exact (h.elim (fun h => hv (e.2.1 ▸ h)) (fun h => hu (e.2.2 ▸ h)))

lemma splice_wet (g : I → Bond V) (ha : a ⊆ s) (hb : b ⊆ s) (U : Finset V) (x y : V) :
    Wet g (splice (touches g s (core g a U x)) a b) U x y ↔ Wet g a U x y := by
  constructor
  · intro h
    induction h with
    | start => exact .start
    | step _ hu hi he ih =>
      exact .step ih hu ((take_old ha hb he (mem_filter.mpr ⟨hu,ih⟩)).mp hi) he
  · intro h
    induction h with
    | start => exact .start
    | step w hu hi he ih =>
      exact .step ih hu ((take_old ha hb he (mem_filter.mpr ⟨hu,w⟩)).mpr hi) he

theorem stable_core (g : I → Bond V) (ha : a ⊆ s) (hb : b ⊆ s) (U : Finset V) (x : V) :
    core g (splice (touches g s (core g a U x)) a b) U x = core g a U x := by
  ext y
  exact ⟨fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,
    (splice_wet g ha hb U x y).mp (mem_filter.mp h).2⟩, fun h => mem_filter.mpr
    ⟨(mem_filter.mp h).1,(splice_wet g ha hb U x y).mpr (mem_filter.mp h).2⟩⟩

namespace Medium
variable (G : Medium V I)

theorem last_visit (ha : a ⊆ s) (hb : b ⊆ s) (x : V) (U : Finset V) (n : ℕ) (S : Finset V) :
    let C := G.swept n U x a
    let Y := G.fresh n U x a
    let o := splice (touches G.edge s C) a b
    reach G.edge o U S ⊆ C ∪ reach G.edge b (U \ C) ((S \ C) ∪ Y) := by
  intro C Y o z hz
  obtain ⟨hzu,y,hy,w⟩ := mem_filter.mp hz
  clear hz
  have walk : z ∈ C ∨ ∃ t ∈ (S \ C) ∪ Y, Wet G.edge b (U \ C) t z := by
    induction w with
    | start =>
      by_cases h : y ∈ C
      · exact .inl h
      · exact .inr ⟨y,mem_union_left _ (mem_sdiff.mpr ⟨hy,h⟩),.start⟩
    | @step u v i _ hu hi he ih =>
      by_cases h : v ∈ C
      · exact .inl h
      right
      by_cases hc : u ∈ C
      · obtain ⟨ub,uw⟩ := mem_filter.mp hc
        have hw := Wet.step uw ub ((take_old ha hb he hc).mp hi) he
        have nv : v ∉ G.ball x n := fun hv =>
          h (mem_filter.mpr ⟨mem_inter.mpr ⟨hv,hzu⟩,hw⟩)
        have hy' : v ∈ G.layer x n := mem_sdiff.mpr ⟨G.one_more (mem_inter.mp ub).1 he,nv⟩
        exact ⟨v,mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hy',hzu⟩,hw⟩),.start⟩
      · obtain ⟨t,ht,w⟩ := (ih hu).resolve_left hc
        exact ⟨t,ht,.step w (mem_sdiff.mpr ⟨hu,hc⟩) ((take_new he hc h).mp hi) he⟩
  by_cases h : z ∈ C
  · exact mem_union_left _ h
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzu,h⟩,walk.resolve_left h⟩)

lemma pending (a : Finset I) (n : ℕ) (U S : Finset V) (x : V) (hs : S ⊆ U) :
    (S \ G.swept n U x a) ∪ G.fresh n U x a ⊆ U \ G.swept n U x a := by
  intro y hy
  rcases mem_union.mp hy with h|h
  · exact mem_sdiff.mpr ⟨hs (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  · obtain ⟨yl,yu⟩ := mem_inter.mp (mem_filter.mp h).1
    exact mem_sdiff.mpr ⟨yu,fun c =>
      disjoint_left.mp (G.layer_sep x n) (mem_inter.mp (mem_filter.mp c).1).1 yl⟩

lemma count_bound (a : Finset I) (n : ℕ) (U : Finset V) (x : V) :
    #(G.fresh n U x a) ≤ G.count n x a := by
  apply card_le_card
  intro y hy
  obtain ⟨hy,hw⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨(mem_inter.mp hy).1, hw.mono (Subset.refl _) inter_subset_left⟩

end Medium
end CriticalExit
