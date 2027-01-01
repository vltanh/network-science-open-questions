module

public import ScoreLift.Defs
import Mathlib.Combinatorics.Hall.Finite

@[expose] public section
open Finset
open scoped Classical BigOperators
noncomputable section
namespace ScoreLift

variable {V : Type} [Fintype V]

private theorem landauBound (s : V → ℕ) (d : ℕ)
    (total : 2 * (∑ v, s v) + Fintype.card V = Fintype.card V ^ 2)
    (width : 2 * d ≤ Fintype.card V)
    (near : ∀ v, 2 * s v + 1 ≤ Fintype.card V + d ∧ Fintype.card V ≤ 2 * s v + 1 + d)
    (U : Finset V) : U.card.choose 2 ≤ ∑ x ∈ U, s x := by
  let n := Fintype.card V
  have eq : #U + #Uᶜ = n := by rw [card_compl, Nat.add_sub_of_le (card_le_univ U)]
  have bound : #U * #U ≤ 2 * (∑ x ∈ U, s x) + #U := by
    by_cases h : 2 * #U ≤ n
    · have low : ∀ x ∈ U, #U ≤ 2 * s x + 1 := by
        intro x _
        have := (near x).2
        dsimp [n] at *
        omega
      simpa [sum_add_distrib, ← mul_sum] using sum_le_sum low
    · have up : 2 * (∑ x ∈ Uᶜ, s x) + #Uᶜ ≤ #Uᶜ * (n + d) := by
        simpa [sum_add_distrib, ← mul_sum] using
          sum_le_sum (s := Uᶜ) (fun x _ => (near x).1)
      have gap : d ≤ #U := by dsimp [n] at *; omega
      have mult := Nat.mul_le_mul_left (#Uᶜ) (Nat.add_le_add_left gap n)
      rw [← sum_add_sum_compl U s] at total
      change _ + n = n ^ 2 at total
      have prod : #Uᶜ * (n + #U) + #U * #U = n ^ 2 := by rw [← eq]; ring
      omega
  rw [Nat.choose_two_right, Nat.mul_sub, mul_one]
  omega

private theorem totalWins (F : Arcs V) (ok : Tournament F) :
    2 * (∑ v, wins F v) + Fintype.card V = Fintype.card V ^ 2 := by
  have cell : ∀ x y, (F x y).toNat + (F y x).toNat + (if y = x then 1 else 0) = 1 := by
    intro x y
    by_cases h : x = y
    · subst y
      simp [ok.1]
    rw [ok.2 _ _ h, ite_eq_right (Ne.symm h)]
    cases F x y <;> rfl
  have twice := sum_congr (rfl : (univ : Finset V) = univ) fun x _ =>
    sum_congr (rfl : (univ : Finset V) = univ) fun y _ => cell x y
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,
    smul_eq_mul, mul_one] at twice
  rw [sum_comm (f := fun x y => (F y x).toNat)] at twice
  simpa only [wins, two_mul, pow_two] using twice

/-- A score vector with the correct total and radius at most a quarter of the order is
realizable. See `thm:feasible`. -/
theorem feasible (s : V → ℕ) (d : ℕ)
    (total : 2 * (∑ v, s v) + Fintype.card V = Fintype.card V ^ 2)
    (width : 2 * d ≤ Fintype.card V)
    (near : ∀ v, 2 * s v + 1 ≤ Fintype.card V + d ∧ Fintype.card V ≤ 2 * s v + 1 + d) :
    Nonempty (Fiber s) := by
  let E := {e : Finset V // #e = 2}
  let slots (x : V) := (univ : Finset (Fin (s x)))
  let choices (e : E) := e.val.sigma slots
  have hall : ∀ S : Finset E, #S ≤ #(S.biUnion choices) := by
    intro S
    let U := S.biUnion (fun e => e.val)
    have pairs : S.image Subtype.val ⊆ U.powersetCard 2 := by
      intro e he
      obtain ⟨a, ha, rfl⟩ := mem_image.mp he
      exact mem_powersetCard.mpr ⟨fun x hx => mem_biUnion.mpr ⟨a, ha, hx⟩, a.property⟩
    have allowed : U.sigma slots ⊆ S.biUnion choices := by
      intro a ha
      obtain ⟨e, he, h⟩ := mem_biUnion.mp (mem_sigma.mp ha).1
      exact mem_biUnion.mpr ⟨e, he, mem_sigma.mpr ⟨h, (mem_sigma.mp ha).2⟩⟩
    calc
      #S = #(S.image Subtype.val) := (card_image_of_injective S Subtype.val_injective).symm
      _ ≤ #(U.powersetCard 2) := card_le_card pairs
      _ = U.card.choose 2 := card_powersetCard _ _
      _ ≤ ∑ x ∈ U, s x := landauBound s d total width near U
      _ = #(U.sigma slots) := by simp [card_sigma, slots]
      _ ≤ _ := card_le_card allowed
  obtain ⟨f, inj, allowed⟩ := (all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
  let edge (x y : V) (h : x ≠ y) : E := ⟨{x, y}, card_pair h⟩
  let F : Arcs V := fun x y => if h : x ≠ y then decide ((f (edge x y h)).1 = x) else false
  have ok : Tournament F := by
    constructor
    · intro x
      simp [F]
    intro x y ne
    have e : edge y x ne.symm = edge x y ne := Subtype.ext (pair_comm y x)
    have endpoint : (f (edge x y ne)).1 ∈ ({x,y} : Finset V) :=
      (mem_sigma.mp (allowed (edge x y ne))).1
    simp only [mem_insert, mem_singleton] at endpoint
    unfold F
    rw [dite_eq_left ne.symm, dite_eq_left ne, e]
    rcases endpoint with h|h <;> simp [h, ne, ne.symm]
  have lim : ∀ x, wins F x ≤ s x := by
    intro x
    let W := {y : V // F x y = true}
    have ne (y : W) : x ≠ y.val := by
      intro eq
      have h := y.property
      rw [← eq, ok.1] at h
      contradiction
    let game (y : W) := edge x y.val (ne y)
    have win (y : W) : (f (game y)).1 = x := by
      have h := y.property
      simpa [F, ne y, game] using h
    let slot (y : W) : Fin (s x) := ⟨(f (game y)).2.val, by
      simpa only [win y] using (f (game y)).2.isLt⟩
    have one : Function.Injective slot := by
      intro y z eq
      have heq : f (game y) = f (game z) := by
        apply Sigma.ext ((win y).trans (win z).symm)
        have val : (f (game y)).2.val = (f (game z)).2.val := congrArg Fin.val eq
        have fst := (win y).trans (win z).symm
        generalize f (game y) = a, f (game z) = b at val fst ⊢
        obtain ⟨a, i⟩ := a
        obtain ⟨b, j⟩ := b
        simp only at fst val
        subst b
        exact heq_of_eq (Fin.ext val)
      have same : ({x,y.val} : Finset V) = {x,z.val} := congrArg Subtype.val (inj heq)
      have mem : y.val ∈ ({x,z.val} : Finset V) := by rw [← same]; simp
      exact Subtype.ext (by simpa [(ne y).symm] using mem)
    calc
      wins F x = Fintype.card W := by
        rw [wins, Fintype.card_subtype, card_filter]
        apply sum_congr rfl
        intro y _
        cases F x y <;> rfl
      _ ≤ Fintype.card (Fin (s x)) := Fintype.card_le_of_injective _ one
      _ = s x := Fintype.card_fin _
  have eq : ∑ v, wins F v = ∑ v, s v := by have := totalWins F ok; omega
  exact ⟨F, ok, funext fun x => (sum_eq_sum_iff_of_le (fun y _ => lim y)).mp eq x (mem_univ _)⟩

end ScoreLift
