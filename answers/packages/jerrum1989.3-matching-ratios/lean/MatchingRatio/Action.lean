module

public import MatchingRatio.Aggregate

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

variable {π : V ↪ V}

def Preserves (G : Edges V) (x : Finset V → ℝ) (π : V ↪ V) :=
  (∀ e ∈ G, e.map π ∈ G) ∧ ∀ e ∈ G, x (e.map π) = x e

section
omit [DecidableEq V]

def lift (π : V ↪ V) : Finset V ↪ Finset V :=
  ⟨map π, map_injective _⟩

@[simp] theorem lift_apply (π : V ↪ V) (S : Finset V) : lift π S = S.map π := rfl

theorem same_map {A : Type*} {f : A ↪ A} {T : Finset A}
    (sub : ∀ t ∈ T, f t ∈ T) : T.map f = T := by
  refine eq_of_subset_of_card_le ?_ (card_map _).ge
  intro x hx
  obtain ⟨t,h,rfl⟩ := mem_map.mp hx
  exact sub t h

theorem Matching.map (h : Matching M) (π : V ↪ V) : Matching (lift (lift π) M) := by
  intro a ha d hd u hu gu
  obtain ⟨e,he,rfl⟩ := mem_map.mp ha
  obtain ⟨f,hf,rfl⟩ := mem_map.mp hd
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hu
  exact congrArg _ (h _ he _ hf _ hv ((mem_map' π).mp gu))

theorem Preserves.maps (h : Preserves G b π) (m : M ∈ ensemble G) :
    lift (lift π) M ∈ ensemble G := by
  obtain ⟨a,d⟩ := mem_ensemble.mp m
  refine mem_ensemble.mpr ⟨?_,d.map π⟩
  intro f hf
  obtain ⟨e,u,rfl⟩ := mem_map.mp hf
  exact h.1 _ (a u)

theorem Preserves.wt (h : Preserves G b π) (m : M ∈ ensemble G) :
    MatchingRatio.wt G b (lift (lift π) M) = MatchingRatio.wt G b M := by
  rw [MatchingRatio.wt,MatchingRatio.wt,mass,mass,lift_apply,prod_map]
  congr 1
  exact prod_congr rfl fun _ he => h.2 _ ((mem_ensemble.mp m).1 he)

theorem map_free (M : Edges V) (π : V ↪ V) (u : V) :
    free (lift (lift π) M) (π u) ↔ free M u := by
  constructor
  · intro h e he hu
    exact h _ (mem_map.mpr ⟨e,he,rfl⟩) (mem_map.mpr ⟨u,hu,rfl⟩)
  intro h f hf hu
  obtain ⟨e,he,rfl⟩ := mem_map.mp hf
  exact h e he ((mem_map' π).mp hu)

end

variable [Fintype V]

omit [DecidableEq V] in
theorem surj (π : V ↪ V) : Function.Surjective π := by
  intro v
  have eq : univ.map π = univ := same_map fun _ _ => mem_univ _
  have a : v ∈ univ.map π := eq.symm ▸ mem_univ v
  obtain ⟨w,_,rfl⟩ := mem_map.mp a
  exact ⟨w,rfl⟩

theorem map_missed (π : V ↪ V) (M : Edges V) :
    missed (lift (lift π) M) = (missed M).map π := by
  ext v
  obtain ⟨u,rfl⟩ := surj π v
  rw [mem_missed,mem_map',mem_missed,map_free]

theorem Preserves.ratio (h : Preserves G b π) (A : Finset V) :
    MatchingRatio.ratio G b (A.map π) = MatchingRatio.ratio G b A := by
  classical
  have eq : (ensemble G).map (lift (lift π)) = ensemble G :=
    same_map fun _ m => h.maps m
  rw [MatchingRatio.ratio,MatchingRatio.ratio,state_iff,state_iff,sum_filter,sum_filter]
  conv_lhs => rw [← eq,sum_map]
  refine sum_congr rfl ?_
  intro M hm
  simp only [map_missed π M,h.wt hm,map_inj]

theorem Preserves.pair (h : Preserves G b π) (v w : V) :
    C G b (π v) (π w) = C G b v w := by
  simpa only [map_insert,map_singleton,C] using h.ratio {v,w}

theorem Preserves.row (h : Preserves G b π) (v : V) :
    height G b (π v) = height G b v := by
  obtain ⟨u,a⟩ := attain G b (π v)
  obtain ⟨w,rfl⟩ := surj π u
  obtain ⟨p,c⟩ := attain G b v
  rw [h.pair] at a
  have t := C_le G b (π v) (π p)
  rw [h.pair,c] at t
  exact le_antisymm (a.symm.le.trans (C_le _ _ _ _)) t

end MatchingRatio
