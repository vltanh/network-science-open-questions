module

public import CliqueSubdivisions.InsertionBase

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions

namespace Insertion

variable {n : ℕ} {p q : ℝ}

structure Rates (p q : ℝ) : Prop where
  lo : 0 ≤ p
  order : p ≤ q
  hi : q ≤ 1

lemma Rates.nonneg (h : Rates p q) (A : Finset (Fin n)) :
    0 ≤ incidentWeight p q A :=
  mul_nonneg (pow_nonneg h.lo _) (pow_nonneg (sub_nonneg.mpr h.hi) _)

lemma prob_filter {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (E : Ω → Prop) [DecidablePred E] :
    prob w E = ∑ x ∈ univ.filter E, w x := by
  rw [prob, sum_filter]
  apply sum_congr rfl
  intro x _
  split_ifs <;> rfl

/-- Force the edges in T. Each free edge contributes p plus 1 minus q. -/
lemma forced (p q : ℝ) (T : Finset (Fin n)) :
    prob (incidentWeight p q) (fun A => T ⊆ A) =
      p ^ T.card * (p + (1-q)) ^ (n-T.card) := by
  let S := (univ : Finset (Fin n)) \ T
  have hs : S.card = n - T.card := by
    rw [show S = univ \ T from rfl, card_sdiff_of_subset (subset_univ _), card_univ,
      Fintype.card_fin]
  have he := Finset.prod_add (fun _ : Fin n => p) (fun _ : Fin n => 1-q) S
  simp only [prod_const, hs] at he
  rw [prob_filter, he, mul_sum]
  refine sum_bij' (fun A _ => A \ T) (fun R _ => T ∪ R) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    exact mem_powerset.mpr (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))
  · intro R hR
    exact mem_filter.mpr ⟨mem_univ _, subset_union_left⟩
  · intro A hA
    exact union_sdiff_of_subset (mem_filter.mp hA).2
  · intro R hR
    have hsub := mem_powerset.mp hR
    ext x
    constructor
    · intro hx
      exact (mem_union.mp (mem_sdiff.mp hx).1).resolve_left (mem_sdiff.mp hx).2
    intro hx
    exact mem_sdiff.mpr ⟨mem_union_right _ hx, (mem_sdiff.mp (hsub hx)).2⟩
  intro A hA
  have ht := (mem_filter.mp hA).2
  have ht' := card_le_card ht
  have hsub : A \ T ⊆ S := sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
  rw [incidentWeight, card_sdiff_of_subset hsub, hs, card_sdiff_of_subset ht,
    show n - T.card - (A.card - T.card) = n - A.card by omega, ← mul_assoc, ← pow_add,
    Nat.add_sub_of_le ht']

lemma Rates.forced_le (h : Rates p q) (T : Finset (Fin n)) :
    prob (incidentWeight p q) (fun A => T ⊆ A) ≤ p ^ T.card := by
  rw [forced]
  exact mul_le_of_le_one_right (pow_nonneg h.lo _) (pow_le_one₀
    (add_nonneg h.lo (sub_nonneg.mpr h.hi)) (by linarith only [h.order]))

lemma Rates.forced_ge (h : Rates p q) (T : Finset (Fin n)) :
    p ^ T.card * (1 - n * (q-p)) ≤ prob (incidentWeight p q) (fun A => T ⊆ A) := by
  rw [forced, show p + (1-q) = 1 + (p-q) by ring]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg h.lo _)
  refine le_trans ?_ (one_add_mul_le_pow (show -2 ≤ p-q by linarith only [h.lo, h.hi]) _)
  have hn : ((n-T.card:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n T.card
  linarith only [mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr h.order)]

lemma union_bound {Ω ι : Type} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (I : Finset ι) {E : Ω → Prop} (J : ι → Ω → Prop) (c : ℝ)
    (he : ∀ x, E x → ∃ i ∈ I, J i x)
    (hc : ∀ i ∈ I, prob w (J i) ≤ c) :
    prob w E ≤ I.card * c := by
  have hu := prob_union (A := E) (B := fun _ => False) hw I J (fun x h _ => he x h)
  have hz : prob w (fun _ => False) = 0 := by simp [prob]
  rw [hz, zero_add] at hu
  refine hu.trans ((sum_le_sum hc).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul]

end Insertion

end CliqueSubdivisions
