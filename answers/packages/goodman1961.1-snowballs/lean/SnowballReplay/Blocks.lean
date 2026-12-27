module

public import SnowballReplay.Design

@[expose] public section

open Finset
noncomputable section

namespace SnowballReplay

variable {C S B V : People} {T R : Groups} {m : ℕ}

theorem hits_sub (T : Groups) (S : People) : hits T S ⊆ T :=
  filter_subset _ _

private theorem insert_hits (hC : Disjoint C (members T)) (hS : S ⊆ C)
    (hB : B ⊆ members T) :
    hits (insert C T) (S ∪ B) =
      if S = ∅ then hits T B else insert C (hits T B) := by
  have he : Disjoint C (S ∪ B) ↔ S = ∅ := by
    constructor
    · intro hh
      exact eq_empty_of_forall_notMem fun x hx =>
        disjoint_left.mp hh (hS hx) (mem_union.mpr (Or.inl hx))
    · rintro rfl
      rw [empty_union]
      exact disjoint_of_subset_right hB hC
  have he' : hits T (S ∪ B) = hits T B :=
    member_hits (disjoint_of_subset_left hS hC)
  unfold hits at *
  simp only [filter_insert, he', he, ite_not]

/-- The number of sampled blocks has the binomial law, including for the empty family. -/
theorem hit_law (hT : UniformBlocks T m) (p : ℝ) (f : ℕ → ℝ) :
    avg p (members T) (fun S => f (hits T S).card) =
      binomial (hitChance p m) T.card f := by
  induction T using Finset.induction_on generalizing f with
  | empty => simp [hits,members]
  | @insert C T hC ih =>
    have hU : UniformBlocks T m := hT.subfamily (subset_insert _ _)
    have hD : Disjoint C (members T) :=
      (disjoint_biUnion_right _ _ _).mpr fun E hE =>
        hT.2 C (mem_insert_self _ _) E (mem_insert_of_mem hE) (by
          intro hh
          exact hC (hh.symm ▸ hE))
    have hc := hT.1 C (mem_insert_self _ _)
    have hm : members (insert C T) = C ∪ members T := biUnion_insert
    rw [hm, avg_union hD, card_insert_of_notMem hC, binomial_succ]
    let a := hitChance p m
    calc
      _ = avg p C (fun S => if S = ∅ then binomial a T.card f
            else binomial a T.card (fun n => f (n+1))) := by
        apply avg_congr
        intro S hS
        by_cases hs : S = ∅
        · rw [ite_eq_left hs, ← ih hU]
          refine avg_congr fun B hB => ?_
          rw [insert_hits hD hS hB, ite_eq_left hs]
        · rw [ite_eq_right hs, ← ih hU]
          refine avg_congr fun B hB => ?_
          rw [insert_hits hD hS hB, ite_eq_right hs, card_insert_of_notMem (fun hh =>
            hC (hits_sub _ _ hh))]
      _ = _ := by rw [avg_two_values, hc]

theorem hits_union (T R : Groups) (S : People) :
    hits (T ∪ R) S = hits T S ∪ hits R S := by
  ext C
  simp only [mem_hits, mem_union, or_and_right]

theorem members_union (T R : Groups) : members (T ∪ R) = members T ∪ members R :=
  union_biUnion

theorem disjoint_hit_pair (ht : UniformBlocks T m) (hr : R ⊆ T) (p : ℝ)
    (f : ℕ → ℕ → ℝ) :
    avg p (members T)
      (fun S => f (hits (T \ R) S).card (hits R S).card) =
    binomial (hitChance p m) (T.card-R.card)
      (fun n => binomial (hitChance p m) R.card (f n)) := by
  have hD := ht.disjoint hr
  have he : members T = members (T \ R) ∪ members R := by
    rw [← members_union, sdiff_union_of_subset hr]
  rw [he, avg_union hD.symm, ← card_sdiff_of_subset hr,
    ← hit_law (ht.subfamily (sdiff_subset (s:=T) (t:=R)))]
  refine avg_congr fun B hB => ?_
  rw [← hit_law (ht.subfamily hr)]
  refine avg_congr fun S hS => ?_
  rw [member_hits (disjoint_of_subset_left hB hD.symm), union_comm B S,
    member_hits (disjoint_of_subset_left hS hD)]

theorem outside_law (hT : members T ⊆ V) (p : ℝ) (f : People → ℝ) :
    avg p V f = avg p (outside T V) (fun B => avg p (members T) fun S => f (B ∪ S)) := by
  have he := avg_union (disjoint_sdiff (s:=members T) (t:=V)).symm p f
  rw [sdiff_union_of_subset hT] at he
  exact he

theorem full_hit_law (hT : UniformBlocks T m) (hV : members T ⊆ V)
    (p : ℝ) (f : ℕ → ℝ) :
    avg p V (fun S => f (hits T S).card) =
      binomial (hitChance p m) T.card f := by
  rw [outside_law hV]
  conv_rhs => rw [← avg_const p (outside T V) (binomial _ _ _)]
  refine avg_congr fun B hB => ?_
  rw [← hit_law hT]
  exact avg_congr fun S _ => by rw [member_hits (disjoint_of_subset_left hB disjoint_sdiff.symm)]

end SnowballReplay
