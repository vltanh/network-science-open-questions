module

public import CliqueSubdivisions.TagBase

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions
namespace Arrival

namespace Product

variable {Ω : Type} [Fintype Ω] {n : ℕ}

def weight (w : Ω → ℝ) (z : Fin n → Ω) := ∏ e, w (z e)

def view (F : Ω → Prop) (z : Fin n → Ω) := univ.filter fun e => F (z e)

lemma weight_sum (w : Ω → ℝ) (n : ℕ) (hw : ∑ a, w a = 1) :
    ∑ z : Fin n → Ω, weight w z = 1 := by
  simpa only [hw, prod_const_one, weight] using
    (Fintype.prod_sum (fun (_ : Fin n) (a : Ω) => w a)).symm

omit [Fintype Ω] in
lemma weight_nonneg {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a) (z : Fin n → Ω) :
    0 ≤ weight w z := prod_nonneg fun _ _ => hw _

lemma rectangle (w : Ω → ℝ) (F : Fin n → Ω → Prop) :
    prob (weight w) (fun z => ∀ e, F e (z e)) = ∏ e, prob w (F e) := by
  unfold prob
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro z _
  simp only [prod_ite_zero, mem_univ, forall_true_left, weight]
  split_ifs <;> rfl

omit [Fintype Ω] in
private lemma endpoints {F G : Ω → Prop} (hc : ∀ a, F a → G a)
    (z : Fin n → Ω) (A : Finset (Fin n)) :
    (view F z = A ∧ view G z = A) ↔ ∀ e, if e ∈ A then F (z e) else ¬ G (z e) := by
  constructor
  · rintro ⟨h₁,h₂⟩ e
    split
    next he => exact (mem_filter.mp (h₁.symm ▸ he : e ∈ view F z)).2
    next he => exact fun hg => he (h₂ ▸ (mem_filter.mpr ⟨mem_univ _, hg⟩ : e ∈ view G z))
  intro h
  constructor <;> ext e <;> simp only [view, mem_filter, mem_univ, true_and]
  · by_cases he : e ∈ A
    · exact iff_of_true (by simpa only [ite_eq_left he] using h e) he
    exact iff_of_false (fun hf => (show ¬ G (z e) by simpa only [ite_eq_right he] using h e)
      (hc _ hf)) he
  by_cases he : e ∈ A
  · exact iff_of_true (hc _ (by simpa only [ite_eq_left he] using h e)) he
  exact iff_of_false (by simpa only [ite_eq_right he] using h e) he

/-- Mass of a prescribed set present at both nested cuts. -/
lemma atom (w : Ω → ℝ) (hw : ∑ a, w a = 1) {F G : Ω → Prop} (hc : ∀ a, F a → G a)
    (A : Finset (Fin n)) :
    prob (weight w) (fun z => view F z = A ∧ view G z = A) =
      incidentWeight (prob w F) (prob w G) A := by
  let P (e : Fin n) (a : Ω) := if e ∈ A then F a else ¬ G a
  have he : (fun z => view F z = A ∧ view G z = A) = fun z => ∀ e, P e (z e) :=
    funext fun z => propext (endpoints hc z A)
  have hp (e : Fin n) : prob w (P e) = if e ∈ A then prob w F else 1 - prob w G := by
    by_cases h : e ∈ A
    · simp [P, h]
    simp only [P, ite_eq_right h, prob_not hw]
  rw [he, rectangle]
  simp_rw [hp]
  rw [prod_ite, prod_const, prod_const, incidentWeight]
  have hz : univ.filter (fun e => e ∈ A) = A := by ext; simp
  have hy : univ.filter (fun e => e ∉ A) = Aᶜ := by ext; simp
  rw [hz, hy, card_compl, Fintype.card_fin]

lemma unchanged (w : Ω → ℝ) (hw : ∑ a, w a = 1) {F G : Ω → Prop} (hc : ∀ a, F a → G a)
    (E : Finset (Fin n) → Prop) :
    prob (incidentWeight (prob w F) (prob w G)) E =
      prob (weight w) (fun z => view F z = view G z ∧ E (view F z)) := by
  calc
    _ = ∑ A, prob (weight w) (fun z => view F z = A ∧ view G z = A ∧ E A) := by
      apply sum_congr rfl
      intro A _
      by_cases h : E A
      · simp only [h, and_true, ite_true, atom w hw hc]
      simp only [h, and_false, ite_false, prob, sum_const_zero]
    _ = _ := by
      unfold prob
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      rw [sum_eq_single (view F z)]
      · by_cases h : view F z = view G z
        · simp [h]
        simp [h, Ne.symm h]
      · intro A _ hA
        simp [Ne.symm hA]
      simp

end Product

end Arrival
end CliqueSubdivisions
