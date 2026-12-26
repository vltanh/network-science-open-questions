module

public import FactorObstructions.Matching

@[expose] public section

open Finset SimpleGraph
open scoped Classical

namespace FactorObstructions.Barrier

universe u

variable {W : Type u} {I : Type*} [Fintype W] [Fintype I] {H : SimpleGraph W}
  {f : W → Option I} {v u : W} {i j : I}

def Coherent (H : SimpleGraph W) (f : W → Option I) :=
  ∀ u v, H.Adj u v → f u = none ∨ f v = none ∨ f u = f v

noncomputable def count (f : W → Option I) (a : Option I) :=
  (univ.filter fun v => f v = a).card

noncomputable def cost (f : W → Option I) :=
  count f none + ∑ i, count f (some i) / 2

structure Bad (H : SimpleGraph W) (f : W → Option I) : Prop where
  agrees : Coherent H f
  short : 2 * cost f < Fintype.card W

lemma total (f : W → Option I) : count f none + ∑ i, count f (some i) = Fintype.card W := by
  rw [← Fintype.sum_option (count f)]
  unfold count
  rw [sum_card_fiberwise_eq_card_filter]
  simp

lemma short_of_odd (f : W → Option I)
    (h : count f none < (univ.filter fun i => Odd (count f (some i))).card) :
    2 * cost f < Fintype.card W := by
  have he (n : ℕ) : (if Odd n then 1 else 0) + 2 * (n / 2) = n := by
    simp only [Nat.odd_iff]
    split <;> omega
  have hs := sum_congr (s₁ := univ) (s₂ := univ) rfl fun i _ => he (count f (some i))
  rw [sum_add_distrib, ← mul_sum,sum_boole,Nat.cast_id] at hs
  unfold cost
  have ht := total f
  omega

theorem color_of_missing (H : SimpleGraph W)
    (hn : ¬∃ M : H.Subgraph, M.IsPerfectMatching) :
    ∃ (I : Type u) (_ : Fintype I) (f : W → Option I), Bad H f := by
  obtain ⟨U,hu⟩ := not_forall.mp (mt tutte.mpr hn)
  let J := (⊤ : H.Subgraph).deleteVerts U
  let I := J.coe.ConnectedComponent
  let : Fintype I := Fintype.ofFinite I
  let f (v : W) : Option I := if hv : v ∈ U then none else
    some (J.coe.connectedComponentMk ⟨v,Set.mem_univ v,hv⟩)
  refine ⟨I, inferInstance, f, ?_, short_of_odd f ?_⟩
  · intro u v h
    by_cases hu' : u ∈ U
    · left; simp [f,hu']
    by_cases hv : v ∈ U
    · right; left; simp [f,hv]
    right; right
    have ha : J.coe.Adj ⟨u,Set.mem_univ u,hu'⟩ ⟨v,Set.mem_univ v,hv⟩ :=
      Subgraph.deleteVerts_adj.mpr ⟨Set.mem_univ _,hu',Set.mem_univ _,hv,
        Subgraph.top_adj.mpr h⟩
    simp [f,hu',hv,ConnectedComponent.sound ha.reachable]
  have hd : count f none = U.ncard := by
    rw [count,Set.ncard_eq_toFinset_card']
    congr 1
    ext v
    by_cases hv : v ∈ U <;> simp [f,hv]
  have hi (i : I) : count f (some i) = i.supp.ncard := by
    rw [count,Set.ncard_eq_toFinset_card',
      ← card_image_of_injective i.supp.toFinset Subtype.val_injective]
    congr 1
    ext v
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨_,he⟩
      by_cases hv : v ∈ U
      · simp [f,hv] at he
      exact ⟨⟨v,Set.mem_univ _,hv⟩,Set.mem_toFinset.mpr
        ((i.mem_supp_iff _).mpr (by simpa [f,hv] using he)),rfl⟩
    rintro ⟨a,ha,rfl⟩
    exact ⟨mem_univ _,by simp [f,a.property.2,
      (i.mem_supp_iff a).mp (Set.mem_toFinset.mp ha)]⟩
  have ho : (univ.filter fun i => Odd (count f (some i))) =
      J.coe.oddComponents.toFinset := by
    ext i
    simp only [mem_filter,mem_univ,true_and,hi,Set.mem_toFinset]
    rfl
  rw [hd,ho,← Set.ncard_eq_toFinset_card']
  exact not_not.mp hu

end FactorObstructions.Barrier
