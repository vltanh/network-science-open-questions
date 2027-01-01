module

public import ScoreLift.Defs
public import Mathlib.Algebra.MvPolynomial.Basic

@[expose] public section
open Finset MvPolynomial
open scoped Classical BigOperators
noncomputable section
namespace ScoreLift

variable {V : Type} [Fintype V] [LinearOrder V]

private def pairs (V : Type) [Fintype V] [LinearOrder V] :=
  (univ : Finset (V × V)).filter (fun e => e.1 < e.2)

private def play (A : Finset (V × V)) : Arcs V := fun x y =>
  decide ((x,y) ∈ A ∨ (y,x) ∈ pairs V \ A)

private theorem games (A : Finset (V × V)) (h : A ⊆ pairs V) :
    Tournament (play A) := by
  have lt (x y : V) (ha : (x,y) ∈ A) : x < y := (mem_filter.mp (h ha)).2
  constructor
  · intro x
    have n : (x,x) ∉ A := fun ha => (lt_irrefl x) (lt x x ha)
    simp [play, pairs, n]
  intro x y ne
  rcases lt_or_gt_of_ne ne with xy|yx
  · have n : (y,x) ∉ A := fun ha => xy.not_gt (lt _ _ ha)
    simp [play, pairs, xy, xy.not_gt, n]
  · have n : (x,y) ∉ A := fun ha => yx.not_gt (lt _ _ ha)
    simp [play, pairs, yx, yx.not_gt, n]

private theorem degree (A : Finset (V × V)) (h : A ⊆ pairs V) :
    (∑ e ∈ A, Finsupp.single e.1 1) + (∑ e ∈ pairs V \ A, Finsupp.single e.2 1)
      = Finsupp.equivFunOnFinite.symm (wins (play A)) := by
  apply Finsupp.equivFunOnFinite.injective
  rw [Equiv.apply_symm_apply]
  funext x
  rw [Finsupp.equivFunOnFinite_apply, Finsupp.add_apply, sum_apply', sum_apply', wins]
  simp only [Finsupp.single_apply]
  have first (T : Finset (V × V)) :
      (∑ e ∈ T, if e.1 = x then 1 else 0 : ℕ) =
        ∑ y, if (x,y) ∈ T then 1 else 0 := by
    calc
      _ = ∑ e : V × V, if e.1 = x then (if e ∈ T then 1 else 0) else 0 := by
        rw [← sum_subset (subset_univ T) (fun e _ he => by simp [he])]
        exact sum_congr rfl fun e he => by simp [he]
      _ = _ := by rw [Fintype.sum_prod_type_right]; simp
  have second (T : Finset (V × V)) :
      (∑ e ∈ T, if e.2 = x then 1 else 0 : ℕ) =
        ∑ y, if (y,x) ∈ T then 1 else 0 := by
    calc
      _ = ∑ e : V × V, if e.2 = x then (if e ∈ T then 1 else 0) else 0 := by
        rw [← sum_subset (subset_univ T) (fun e _ he => by simp [he])]
        exact sum_congr rfl fun e he => by simp [he]
      _ = _ := by rw [Fintype.sum_prod_type]; simp
  rw [first, second, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases ha : (x,y) ∈ A
  · have xy : x < y := (mem_filter.mp (h ha)).2
    simp [play, pairs, xy.not_gt, ha]
  · by_cases hb : (y,x) ∈ pairs V \ A <;> simp [play, ha, hb]

private theorem product (A : Finset (V × V)) (h : A ⊆ pairs V) :
    (∏ e ∈ A, (X e.1 : MvPolynomial V ℕ)) * (∏ e ∈ pairs V \ A, X e.2) =
      monomial (Finsupp.equivFunOnFinite.symm (wins (play A))) 1 := by
  rw [← degree A h, ← mul_one (1 : ℕ), ← monomial_mul_monomial, monomial_sum_one, monomial_sum_one]
  rfl

private def select (F : Arcs V) := (pairs V).filter (fun e => F e.1 e.2 = true)

private theorem readPlay (A : Finset (V × V)) (h : A ⊆ pairs V) :
    select (play A) = A := by
  ext ⟨x,y⟩
  by_cases xy : x < y
  · simp [select, play, pairs, xy, xy.not_gt]
  · have n : (x,y) ∉ A := fun ha => xy (mem_filter.mp (h ha)).2
    simp [select, pairs, xy, n]

private theorem playRead (F : Arcs V) (h : Tournament F) : play (select F) = F := by
  funext x y
  rcases lt_trichotomy x y with xy|eq|yx
  · simp [play, select, pairs, xy, xy.not_gt]
  · subst y
    simp [play, select, pairs, h.1]
  · simp [play, select, pairs, yx, yx.not_gt, h.2 _ _ yx.ne.symm]

/-- Each term selects the winner in every game. The resulting exponent at a
vertex is its score. See `thm:coefficient`. -/
theorem coefficient {V : Type} [Fintype V] [LinearOrder V] (s : V → ℕ) :
    (∏ e ∈ (univ : Finset (V × V)).filter (fun e => e.1 < e.2),
        (MvPolynomial.X e.1 + MvPolynomial.X e.2 : MvPolynomial V ℕ)).coeff
      (Finsupp.equivFunOnFinite.symm s) = Nat.card (Fiber s) := by
  let P := (pairs V).powerset.filter (fun A => wins (play A) = s)
  have count : #P = Nat.card (Fiber s) := by
    let f (A : ↥P) : Fiber s :=
      ⟨play A.val, games _ (mem_powerset.mp (mem_filter.mp A.property).1),
        (mem_filter.mp A.property).2⟩
    let g (F : Fiber s) : ↥P :=
      ⟨select F.val, mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),
        by rw [playRead _ F.property.1, F.property.2]⟩⟩
    let e : ↥P ≃ Fiber s := ⟨f,g,fun a =>
      Subtype.ext (readPlay _ (mem_powerset.mp (mem_filter.mp a.property).1)),
      fun F => Subtype.ext (playRead F.val F.property.1)⟩
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  change (∏ e ∈ pairs V, (X e.1 + X e.2 : MvPolynomial V ℕ)).coeff
    (Finsupp.equivFunOnFinite.symm s) = _
  rw [← count, Finset.prod_add (fun e : V × V => X e.1) (fun e => X e.2), coeff_sum]
  unfold P
  rw [card_filter]
  refine sum_congr rfl fun A ha => ?_
  rw [product A (mem_powerset.mp ha), coeff_monomial]
  simp

end ScoreLift
