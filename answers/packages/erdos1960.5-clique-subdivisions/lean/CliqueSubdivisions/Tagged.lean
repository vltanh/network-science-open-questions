module

public import CliqueSubdivisions.TagSymmetry

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace Arrival

variable {Ω : Type} [Fintype Ω] {n m : ℕ}

variable (w : Ω → ℝ) (cut : Fin (m+1) → Ω → Prop)

theorem tag_sum (n : ℕ) (hw : ∑ a, w a = 1) :
    ∑ x : Tags Ω n, tagWeight w x = 1 := by
  exact Product.weight_sum w (n.choose 2) hw

theorem tag_marginal (i : Fin (m+1)) (hw : ∑ a, w a = 1) (E : EdgeSet n → Prop) :
    prob (tagWeight w) (fun x => E (seen cut x i)) =
      prob (independent (prob w (cut i))) E := by
  have he := Product.unchanged w hw (F := cut i) (G := cut i) (fun _ h => h) E
  simp only [eq_self, true_and] at he
  exact he.symm

theorem tag_deletion (hw : ∑ a, w a = 1) (E : Tags Ω n → Prop) :
    prob (tagWeight w) (fun x => E (restrictTags x)) = prob (tagWeight w) E := by
  rw [Product.split_prob w (fun x _ => E x)]
  apply sum_congr rfl
  intro x _
  by_cases h : E x
  · simp only [h, prob, ite_true, Product.weight_sum w _ hw, mul_one]
  simp [prob, h]

theorem tag_le (D : Fin (m+1) → ℕ) (x : Tags Ω (n+1)) :
    counts D (seen cut (restrictTags x)) ≤ counts D (seen cut x) := by
  intro i
  unfold counts
  rw [Product.split_seen cut x i]
  exact attach_supply_le _ _ _

theorem tag_static (hw : ∑ a, w a = 1) (hp : ∀ a, 0 ≤ w a)
    (hc : ∀ i j, i ≤ j → ∀ a, cut i a → cut j a)
    (E : (Fin (m+1) → EdgeSet (n+1)) → Prop) :
    (∑ x : Tags Ω n, tagWeight w x *
      prob (incidentWeight (prob w (cut 0)) (prob w (cut (Fin.last m))))
        (fun A => E (fun i => attachVertex (seen cut x i) A))) ≤
    prob (tagWeight w) (fun x => E (seen cut x)) := by
  let R (x : Tags Ω n) (z : Fin n → Ω) :=
    E (fun i => attachVertex (seen cut x i) (Product.view (cut i) z))
  have he : (fun x : Tags Ω (n+1) => E (seen cut x)) =
      fun x => R (restrictTags x) (Product.incident x) := by
    funext x
    exact congrArg E (funext (Product.split_seen cut x))
  rw [he, Product.split_prob]
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (Product.weight_nonneg hp x)
  rw [Product.unchanged w hw (hc 0 (Fin.last m) (Fin.zero_le _))]
  apply prob_mono (Product.weight_nonneg hp)
  rintro z ⟨hz,hE⟩
  unfold R
  simp_rw [Product.static_view hc hz]
  exact hE

theorem tag_mark (n : ℕ) (D : Fin (m+1) → ℕ) (j : Fin (m+1))
    (b : ℕ) (E : (Fin (m+1) → ℕ) → Prop) :
    (b:ℝ) * prob (tagWeight w) (fun x : Tags Ω (n+1) =>
      counts D (seen cut x) j = b ∧ E (counts D (seen cut x))) =
    (n+1:ℝ) * prob (tagWeight w) (fun x : Tags Ω (n+1) =>
      counts D (seen cut x) j = b ∧ E (counts D (seen cut x)) ∧
      Fin.last n ∈ qualified (host (seen cut x j)) (D j)) := by
  let M (v : Fin (n+1)) := prob (tagWeight w) (fun x : Tags Ω (n+1) =>
    counts D (seen cut x) j = b ∧ E (counts D (seen cut x)) ∧
      v ∈ qualified (host (seen cut x j)) (D j))
  have he (v : Fin (n+1)) : M v = M (Fin.last n) := by
    have hm := Product.mark_move w cut D j b E (Equiv.swap v (Fin.last n)) v
    simpa only [Equiv.swap_apply_left, M] using hm
  calc
    _ = ∑ v, M v := Product.sum_marks (tagWeight w)
      (fun x : Tags Ω (n+1) => qualified (host (seen cut x j)) (D j)) b
      (fun x => E (counts D (seen cut x)))
    _ = ∑ _v : Fin (n+1), M (Fin.last n) := sum_congr rfl fun v _ => he v
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]

end Arrival
end CliqueSubdivisions
