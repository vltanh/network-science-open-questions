module

public import DisjointDensity.Projection

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

local instance (priority := high) prodDecidable (α β : Type) : DecidableEq (α × β) :=
  fun x y => Classical.propDecidable (x = y)

variable {V : Type} [Fintype V]

theorem sheets_stochastic {H : Kernel V} (hH : Stochastic H) : Stochastic (sheets H) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold sheets
    split
    · exact hH.1 _ _
    · exact le_rfl
  · rintro ⟨i,x⟩ ⟨j,y⟩
    cases i <;> cases j <;> simp [sheets, hH.2.1 x y]
  · rintro ⟨b,x⟩
    cases b <;> simp [Fintype.sum_prod_type, sheets, hH.2.2]

theorem sheets_compose (A B : Kernel V) :
    compose (sheets A) (sheets B) = sheets (compose A B) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  cases i <;> cases j <;> simp [compose, sheets, Fintype.sum_prod_type]

theorem form_sheets (H : Kernel V) (f g : Bool × V → ℝ) :
    form (sheets H) f g =
      form H (fun i => f (true,i)) (fun j => g (true,j)) +
      form H (fun i => f (false,i)) (fun j => g (false,j)) := by
  simp [form, sheets, Fintype.sum_prod_type]

def sheet (X : Finset (Bool × V)) (b : Bool) := univ.filter fun i => (b,i) ∈ X

theorem sheet_cut (H : Kernel V) (X : Finset (Bool × V)) :
    rectangle (sheets H) X Xᶜ =
      rectangle H (sheet X true) (sheet X true)ᶜ +
      rectangle H (sheet X false) (sheet X false)ᶜ := by
  have e (b : Bool) : (fun i => mark X (b,i)) = mark (sheet X b) := by
    ext i
    simp [sheet, mark]
  rw [← form_mark, form_sheets, e, e,
    show (fun i => mark Xᶜ (true,i)) = mark (sheet X true)ᶜ by ext; simp [mark, sheet],
    show (fun i => mark Xᶜ (false,i)) = mark (sheet X false)ᶜ by ext; simp [mark, sheet],
    form_mark, form_mark]

theorem sheet_bound {H : Kernel V} {γ : ℝ} (h : CutBound H γ) :
    CutBound (sheets H) γ := by
  intro X
  change 2 * rectangle (sheets H) X Xᶜ ≤ γ * Fintype.card (Bool × V)
  rw [sheet_cut, Fintype.card_prod, Fintype.card_bool]
  push_cast
  linarith only [h (sheet X true), h (sheet X false)]

def opposite (S : Finset V) : Finset (Bool × V) :=
  univ.filter fun p => if p.1 then p.2 ∈ S else p.2 ∉ S

theorem opposite_card (S : Finset V) : #(opposite S) = Fintype.card V := by
  have he : ∑ i, mark (opposite S) i = (Fintype.card V : ℝ) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
    have hh (i : V) : mark (opposite S) (true,i) + mark (opposite S) (false,i) = 1 := by
      by_cases hi : i ∈ S <;> simp [opposite, mark, hi]
    simp [hh]
  rw [sum_mark] at he
  exact_mod_cast he

theorem exchange_cut (S : Finset V) :
    rectangle (shuffle (exchange V)) (opposite S) (opposite S)ᶜ = #(opposite S) := by
  rw [← form_mark, form_action, ← sum_mark]
  apply sum_congr rfl
  rintro ⟨b,i⟩ _
  rw [shuffle_action]
  by_cases h : i ∈ S <;> cases b <;> simp [exchange, mark, opposite, h]

theorem opposite_profile (H : Kernel V) (γ : ℝ) (hH : Stochastic H) (hd : ∀ i, H i i = 0)
    (hc : CutBound H γ) (S : Finset V) (hs : 2 * rectangle H S Sᶜ = γ * Fintype.card V) :
    Realizes (sheets H) (shuffle (exchange V)) γ := by
  refine ⟨sheets_stochastic hH, fun i => by simp [sheets, hd], shuffle_stochastic _ ?_,
    sheet_bound hc, opposite S, by simp [opposite_card], ?_, exchange_cut S⟩
  · rintro ⟨b,i⟩
    simp [exchange]
  · change 2 * rectangle (sheets H) (opposite S) (opposite S)ᶜ = γ * Fintype.card (Bool × V)
    rw [sheet_cut, show sheet (opposite S) true = S by ext; simp [sheet, opposite],
      show sheet (opposite S) false = Sᶜ by ext; simp [sheet, opposite], compl_compl,
      rectangle_flip hH.2.1 Sᶜ, Fintype.card_prod, Fintype.card_bool]
    push_cast
    linarith

/-- A disjoint union of two sheets converts any maximum cut fraction into a balanced witness.
See `thm:dartProfile`. -/
theorem dartProfile (I U : Type) [Fintype I] [Fintype U]
    (v : I → U) (τ : Equiv.Perm I) (γ : ℝ)
    (hi : Function.Involutive τ) (hl : ∀ i, v i ≠ v (τ i)) (hγ : MaxFraction v τ γ) :
    Realizes (threeStep (sheets (project v)) (sheets (shuffle τ)))
      (shuffle (exchange I)) γ := by
  have hs := three_stochastic (project_stochastic v) (shuffle_stochastic τ hi)
  obtain ⟨hc, S, hS⟩ := projected_cut v τ hl γ hγ
  rw [threeStep, sheets_compose, sheets_compose]
  exact opposite_profile _ _ hs (projected_zero v τ hl) hc S hS

end DisjointDensity
