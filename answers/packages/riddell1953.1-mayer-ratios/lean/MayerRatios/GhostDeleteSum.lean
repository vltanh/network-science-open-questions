module

public import MayerRatios.GhostDeleteWeight
public import MayerRatios.ProfileRootLabels

@[expose] public section

namespace MayerRatios.Ghost.Delete

open Finset MayerRatios.Tree
open Graft (Branch Trunk)
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {d : ℕ} {f g : Space d → ℝ}

def total (S : Finset ι) (f g : Space d → ℝ) (b : ℕ → ℝ) :=
  ∑ t ∈ univ.filter (fun t : Tree ι => t.leavesᶜ ⊆ S), b #t.leaves * amount S t f g

lemma reorder (n : ℕ) (b : ℕ → ℝ) :
    (∑ t : Tree ι, b #t.leaves * face t f g n) =
      ∑ S ∈ (univ : Finset ι).powersetCard n, total S f g b := by
  unfold face occupied total amount
  simp_rw [sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]

variable (S : Finset ι)

/-- Each choice of a retained tree and parents occurs exactly once. -/
lemma enumerate (b : ℕ → ℝ) :
    total S f g b = ∑ a : Tree (Branch S), ∑ p : Choices S,
      b #(enlarge S a p).leaves * amount S (enlarge S a p) f g := by
  let e : Tree (Branch S) × Choices S ↪ Tree ι :=
    ⟨fun c => enlarge S c.1 c.2,injective S⟩
  have he : univ.filter (fun t : Tree ι => t.leavesᶜ ⊆ S) = univ.map e := by
    ext t
    rw [mem_filter,mem_map]
    constructor
    · rintro ⟨_,ht⟩
      obtain ⟨c,hc⟩ := recover S t ht
      exact ⟨c,mem_univ _,hc⟩
    rintro ⟨c,_,rfl⟩
    exact ⟨mem_univ _,admissible S c.1 c.2⟩
  rw [total,he,sum_map,Fintype.sum_prod_type]
  rfl

lemma reduction (hf : Repulsive f) (hg : Gate g) (b : ℕ → ℝ) (hb : Antitone b) :
    total S f g b ≤ (Fintype.card (Choices S) : ℝ) *
      ∑ a : Tree (Branch S), b #a.leaves * Profile.amount a f g := by
  rw [enumerate,mul_sum]
  refine sum_le_sum fun a _ => ?_
  calc
    _ ≤ ∑ _p : Choices S, b #a.leaves * Profile.amount a f g := by
      refine sum_le_sum fun p _ => ?_
      rw [amount_enlarge S a p hf g]
      exact mul_le_mul_of_nonneg_right (hb (leaf_count S a p)) (Profile.amount_le hf hg a).1
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

lemma fixed_set {n j : ℕ} (hN : Fintype.card ι = n+j) (hS : #S = n)
    (hf : Repulsive f) (hg : Gate g) (b : ℕ → ℝ) (hb : Antitone b) :
    total S f g b ≤ ((n:ℝ)+1)^j *
      ∑ a : Tree (Fin n), b #a.leaves * Profile.amount a f g := by
  have hc : Fintype.card (Branch S) = n := (Fintype.card_coe S).trans hS
  have hj : Fintype.card (Trunk S) = j := by
    rw [outside_card,hS,hN,Nat.add_sub_cancel_left]
  have hp : Fintype.card (Choices S) = (n+1)^j := by
    unfold Choices
    rw [Fintype.card_fun,Fintype.card_option,hc,hj]
  refine (reduction S hf hg b hb).trans_eq ?_
  rw [hp,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  congr 1
  let e := Fintype.equivFinOfCardEq hc
  refine Fintype.sum_equiv (relabel e) _ _ fun a => ?_
  rw [card_relabel,Profile.amount_relabel hf]

end
end MayerRatios.Ghost.Delete
