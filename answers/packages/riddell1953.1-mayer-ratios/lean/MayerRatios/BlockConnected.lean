module

public import MayerRatios.BlockLabels

@[expose] public section

namespace MayerRatios.Test.Block

open Finset SimpleGraph Graft
open scoped Classical
noncomputable section

private lemma along {V : Type} {J : SimpleGraph V} {a b : V}
    (h : J.Reachable a b) (P : V → Prop) (ha : P a)
    (step : ∀ u v, J.Reachable a u → J.Adj u v → P u → P v) : P b := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ha
  | tail h e ih => exact step _ _ ((reachable_iff_reflTransGen _ _).mpr h) e ih

private lemma reach_map {V W : Type} {J : SimpleGraph W} {a b : V} (f : V → W)
    (h : (J.comap f).Reachable a b) : J.Reachable (f a) (f b) :=
  h.map (show J.comap f →g J from ⟨f,fun h => h⟩)

private lemma component_connected {V W : Type} (J : SimpleGraph W) (f : V ↪ W) (a : V)
    (h : ∀ w, J.Reachable (f a) w ↔ ∃ i, f i = w) : (J.comap f).Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨a,fun b => ?_⟩
  have hb := (h _).mpr ⟨b,rfl⟩
  have he := along hb (fun w => ∃ u, f u = w ∧ (J.comap f).Reachable a u)
    ⟨a,rfl,.rfl⟩ (by
      rintro u v hr hu ⟨b',rfl,hb'⟩
      obtain ⟨c,rfl⟩ := (h v).mp (hr.trans hu.reachable)
      exact ⟨c,rfl,hb'.trans (comap_adj.mpr hu).reachable⟩)
  obtain ⟨c,hc,hr⟩ := he
  exact (f.injective hc) ▸ hr

variable {ι : Type} {s : Finset ι} {G : SimpleGraph (Full ι)}

def removeRoot (G : SimpleGraph (Full ι)) := G.comap some

/-- A separated cut permits movement from the marked side to the other side
only through the test particle. -/
lemma Separated.rest_connected (hs : Separated s G) (hc : G.Connected) :
    (remainder s G).Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨none,fun b => ?_⟩
  have hh := along (hc none (right s b))
    (fun w => ∀ j, right s j = w → (remainder s G).Reachable none j)
    (fun j e => (right_eq_root s j).mp e ▸ Reachable.rfl) (by
      rintro u v _ e hu j rfl
      rcases sides s u with ⟨a,rfl⟩|⟨k,rfl⟩
      · rw [hs a j e]
      · have ha : (remainder s G).Adj k j := e
        exact (hu k rfl).trans ha.reachable)
  exact hh b rfl

lemma Separated.contacts_nonempty (hs : Separated s G) (hc : G.Connected) :
    (contacts s G).Nonempty := by
  by_contra hn
  have hh := along (hc none (left s none)) (fun w => ∃ b, right s b = w) ⟨none,rfl⟩ (by
    rintro u v _ e ⟨b,rfl⟩
    rcases sides s v with ⟨a,rfl⟩|h
    · have hb := hs a b e.symm
      subst b
      exact (hn ⟨a,contact_iff.mpr e.symm⟩).elim
    · exact h)
  obtain ⟨b,hb⟩ := hh
  exact right_ne_left s b none hb

lemma Suitable.connected (hs : Suitable s G) : G.Connected := by
  obtain ⟨h₁,h₂,⟨a,ha⟩,_⟩ := hs
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨none,fun v => ?_⟩
  rcases sides s v with ⟨i,rfl⟩|⟨j,rfl⟩
  · exact (contact_iff.mp ha).symm.reachable.trans (reach_map (left s) (h₁ a i))
  · exact reach_map (J := G) (right s) (h₂ none j)

variable [Fintype ι]

/-- Labels in the connected component of the marked vertex after deleting the root. -/
def piece (G : SimpleGraph (Full ι)) : Finset ι :=
  univ.filter fun i => (removeRoot G).Reachable none (some i)

lemma piece_mem {i : ι} : i ∈ piece G ↔ (removeRoot G).Reachable none (some i) := by
  simp [piece]

lemma piece_range (G : SimpleGraph (Full ι)) (v : Option ι) :
    (removeRoot G).Reachable none v ↔ ∃ a, inner (piece G) a = v := by
  cases v with
  | none => exact iff_of_true .rfl ⟨none,rfl⟩
  | some i => rw [mem_side,piece_mem]

lemma piece_separated (G : SimpleGraph (Full ι)) : Separated (piece G) G := by
  intro a b e
  cases b with
  | none => rfl
  | some j =>
    have h := (piece_range G _).mpr ⟨a,rfl⟩
    have h' : (removeRoot G).Adj (inner (piece G) a) (some j.val) := e
    exact (j.property (piece_mem.mpr (h.trans h'.reachable))).elim

lemma piece_suitable (hc : G.Connected) : Suitable (piece G) G := by
  have hs := piece_separated G
  exact ⟨component_connected (removeRoot G) (inner (piece G)) none (piece_range G),
    hs.rest_connected hc,hs.contacts_nonempty hc,hs⟩

lemma Suitable.piece_eq (hs : Suitable s G) : piece G = s := by
  obtain ⟨hh,_,_,h⟩ := hs
  ext j
  rw [piece_mem,← mem_side s j]
  constructor
  · intro hr
    refine along hr (fun v => ∃ a, inner s a = v) ⟨none,rfl⟩ ?_
    rintro u v _ e ⟨a,rfl⟩
    rcases unrooted_sides s v with hv|⟨i,rfl⟩
    · exact hv
    · exact (Option.some_ne_none i (h a (some i) e)).elim
  · rintro ⟨a,ha⟩
    rw [← ha]
    exact reach_map (J := removeRoot G) (inner s) (hh none a)

lemma suitable_iff : Suitable s G ↔ G.Connected ∧ piece G = s := by
  refine ⟨fun h => ⟨h.connected,h.piece_eq⟩,?_⟩
  rintro ⟨hc,rfl⟩
  exact piece_suitable hc

end
end MayerRatios.Test.Block
