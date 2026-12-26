module

public import CriticalExit.Local

@[expose] public section

open Finset
open scoped Classical
namespace CriticalExit

variable {V I : Type*} {p a w : ℝ} {n M : ℕ}

lemma restart {l r i j k c m : ℕ}
    (ha : 1 ≤ a) (hw : 1 ≤ w) (size : c+i ≤ j+l*m) (queue : k ≤ r+m) :
    a^c * (a^i * w^k) ≤ (a^j * w^r) * (w*a^l)^m := by
  have e := pow_le_pow_right₀ ha size
  have f := pow_le_pow_right₀ hw queue
  have t := mul_le_mul e f (pow_nonneg (zero_le_one.trans hw) _) (pow_nonneg (zero_le_one.trans ha) _)
  rw [pow_add,pow_add,pow_add,pow_mul] at t
  rw [mul_pow]
  linarith

lemma queue {S Y C : Finset V} {x : V} (hs : x ∈ S) (hc : x ∈ C) :
    #((S \ C) ∪ Y) ≤ #S - 1 + #Y := by
  apply (card_union_le _ _).trans
  have a : S \ C ⊆ S.erase x := fun i h => mem_erase.mpr
    ⟨fun e => (mem_sdiff.mp h).2 (e.symm ▸ hc),(mem_sdiff.mp h).1⟩
  have b := card_le_card a
  rw [card_erase_of_mem hs] at b
  exact Nat.add_le_add_right b _

namespace Medium
variable (G : Medium V I)

theorem moment (hp : p ∈ Set.Icc (0 : ℝ) 1) (ha : 1 ≤ a) (hw : 1 ≤ w)
    (cap : ∀ u, #(G.layer u n) ≤ M)
    (localBound : ∀ s : Finset I, ∀ U : Finset V, ∀ x,
      avg p s (fun o => (w*a^((n+1)*M))^#(G.fresh n U x o)) ≤ w)
    (s : Finset I) (U S : Finset V) (hs : S ⊆ U) :
    avg p s (fun o => a ^ #(reach G.edge o U S)) ≤ a ^ #(G.area n U S) * w ^ #S := by
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  have hw0 : 0 ≤ w := zero_le_one.trans hw
  induction U using Finset.strongInductionOn generalizing S with
  | _ U ih =>
    by_cases alive : S.Nonempty
    case neg =>
      have sz := not_nonempty_iff_eq_empty.mp alive
      subst S
      simp [reach,area,avg_const]
    obtain ⟨x,hx⟩ := alive
    let D := fun o => touches G.edge s (G.swept n U x o)
    have stable : ∀ o ⊆ s, ∀ b ⊆ s, D (splice (D o) o b) = D o := by
      intro o ho b hb
      unfold D swept
      rw [stable_core _ ho hb]
    rw [refresh p s D stable]
    let K := a ^ #(G.area n U S) * w ^ (#S - 1)
    let L := (n+1)*M
    refine le_trans (b := avg p s (fun o => K * (w*a^L)^#(G.fresh n U x o))) ?_ ?_
    · refine avg_mono hp fun o ho => ?_
      let C := G.swept n U x o
      let Y := G.fresh n U x o
      let T := (S \ C) ∪ Y
      have hc : C ⊆ G.ball x n ∩ U := filter_subset _ _
      have xc : x ∈ C := core_mem o (mem_inter.mpr ⟨G.center _ _,hs hx⟩)
      have yc : Y ⊆ G.layer x n := fun _ h => (mem_inter.mp (mem_filter.mp h).1).1
      have sub : U \ C ⊂ U := sdiff_ssubset (Subset.trans hc inter_subset_right) ⟨x,xc⟩
      have hT : T ⊆ U \ C := G.pending o n U S x hs
      calc
        _ ≤ avg p s (fun b => a^#C * a^#(reach G.edge b (U \ C) T)) := by
          refine avg_mono hp fun b hb => ?_
          rw [← pow_add]
          exact pow_le_pow_right₀ ha ((card_le_card (G.last_visit ho hb x U n S)).trans
            (card_union_le _ _))
        _ = a^#C * avg p s (fun b => a^#(reach G.edge b (U \ C) T)) := avg_mul _ _ _ _
        _ ≤ a^#C * (a^#(G.area n (U \ C) T) * w^#T) :=
          mul_le_mul_of_nonneg_left (ih _ sub T hT) (pow_nonneg ha0 _)
        _ ≤ _ := restart ha hw (G.area_cost cap hx hc yc) (queue hx xc)
    · rw [avg_mul]
      refine le_trans (mul_le_mul_of_nonneg_left (localBound s U x)
        (show 0 ≤ K from mul_nonneg (pow_nonneg ha0 _) (pow_nonneg hw0 _))) ?_
      have pos := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
      unfold K
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel pos]

end Medium
end CriticalExit
