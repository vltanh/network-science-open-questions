module

public import DimerLimit.Blocks
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

open Finset

namespace DimerLimit

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {S : Finset V} {b : Finset V → ℝ}
    {u v z : V} {e : Finset V}

variable {x : Finset V → ℝ} {π : V ↪ V}

def Preserves (G : Edges V) (x : Finset V → ℝ) (π : V ↪ V) :=
  (∀ e ∈ G, e.map π ∈ G) ∧ ∀ e ∈ G, x (e.map π) = x e

def Invariant (G : Edges V) (x : Finset V → ℝ) (w : Finset V → ℕ) :=
  ∀ π, Preserves G x π → ∀ e ∈ G, w (e.map π) = w e

def Tests (G : Edges V) (x : Finset V → ℝ) :=
  ∀ w : Finset V → ℕ, (∀ e ∈ G, w e ≤ 2) → Invariant G x w →
    ∃ M ∈ ensemble G, (∑ e ∈ G, (w e : ℝ) * x e) ≤ ∑ e ∈ M, (w e : ℝ)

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

theorem Preserves.edge (h : Preserves G x π) (e : Finset V) : e.map π ∈ G ↔ e ∈ G := by
  have eq : G.map (lift π) = G := same_map h.1
  have m := mem_map' (lift π) (a := e) (s := G)
  rw [eq] at m
  exact m

end

theorem Preserves.vert (h : Preserves G x π) (u : V) :
    slack G x (π u) = slack G x u := by
  unfold slack
  simp only [incident,sum_filter]
  conv_lhs =>
    arg 2
    rw [← same_map (f := lift π) h.1,sum_map]
  congr 1
  refine sum_congr rfl ?_
  intro e he
  simp only [lift_apply,mem_map',h.2 _ he]

theorem Preserves.odd (h : Preserves G x π) (g : Pairs G) (S : Finset V) :
    defect G x (S.map π) = defect G x S := by
  rw [defect_eq g,defect_eq g,card_map]
  simp only [inside,sum_filter]
  conv_lhs =>
    arg 2
    arg 2
    rw [← same_map (f := lift π) h.1,sum_map]
  congr 2
  refine sum_congr rfl ?_
  intro e he
  simp only [lift_apply,map_subset_map,h.2 _ he]

theorem incidence_score (x : Finset V → ℝ) (G : Edges V) (S : Finset V) :
    (∑ e ∈ G, (#(e ∩ S) : ℝ) * x e) = ∑ v ∈ S, (1 - slack G x v) := by
  simp only [slack,sub_sub_cancel,incidence_sum]

theorem matching_score (m : Matching M) (S : Finset V) : ∑ e ∈ M, (#(e ∩ S) : ℝ) ≤ #S := by
  have d (v : V) : #(incident M v) ≤ 1 := by
    rcases incident_cases m v with h|⟨e,_,_,h⟩ <;> simp [h]
  have r := incidence_sum (fun _ => 1) M S
  simp only [sum_const,nsmul_eq_mul,mul_one] at r
  rw [← r]
  simpa using (sum_le_sum (s := S) (fun v _ =>
    (show (#(incident M v) : ℝ) ≤ 1 by exact_mod_cast d v)))

variable [Fintype V]

theorem Tests.degree (t : Tests G x) (g : Pairs G) (v : V) : 0 ≤ slack G x v := by
  classical
  by_contra! bad
  let D := univ.filter fun u => slack G x u < 0
  let w (e : Finset V) := #(e ∩ D)
  have d : D.Nonempty := ⟨v,mem_filter.mpr ⟨mem_univ _,bad⟩⟩
  have c : ∀ e ∈ G, w e ≤ 2 :=
    fun e he => (card_le_card inter_subset_left).trans (g e he).le
  have inv : Invariant G x w := by
    intro π h e _
    have eq : D.map π = D := by
      refine same_map fun u hu => ?_
      obtain ⟨_,a⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨mem_univ _,(h.vert u).trans_lt a⟩
    unfold w
    calc
      _ = #((e ∩ D).map π) := by rw [map_inter,eq]
      _ = _ := card_map _
  obtain ⟨M,hm,s⟩ := t w c inv
  unfold w at s
  rw [incidence_score] at s
  have high : (#D : ℝ) < ∑ u ∈ D, (1 - slack G x u) := by
    have r := sum_lt_sum_of_nonempty d (f := fun _ => (1 : ℝ))
      (g := fun u => 1 - slack G x u) (fun u h => by
        have l : slack G x u < 0 := (mem_filter.mp h).2
        linarith)
    simpa using r
  exact high.not_ge (s.trans (matching_score (mem_ensemble.mp hm).2 D))

end DimerLimit
