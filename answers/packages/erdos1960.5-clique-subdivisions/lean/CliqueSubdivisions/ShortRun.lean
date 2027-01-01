module

public import CliqueSubdivisions.ShortFuel

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace Short

variable {Ω I V α : Type} [DecidableEq I] [DecidableEq V] [Fintype I]
  {H : Finset Ω} {R U : Finset I} {P : Ω → I → I} {f : I → V} {root : α → I}
  {L : V → Option α} {F : α → Finset I} {a : α} {i j : I}
variable {D A N K b T J c t k d h : ℕ} {lam τ ρ : ℝ}

open Arms (mass child rest mass_le)
variable [Fintype α] [DecidableEq α] {Y : Finset α} {E : Ω → Prop}
  {C : ℝ} {W X : ℕ}

/-- At completion of the active arm only the ports in Y remain to be explored. -/
def Continue (D A N K b T u : ℕ) (C : ℝ) (E : Ω → Prop) (f : I → V)
    (root : α → I) (P : Ω → I → I) (Y : Finset α) :=
  ∀ {H R U L F t c}, Ready D T f root P H R U L F → Stage D A N K b t c f R U F →
    t ≤ u → (∀ x, Waiting b c root Y F x) → mass H E ≤ H.card * (C + c/(b:ℝ))

omit [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype α] [DecidableEq α] in
private lemma trivial_bound (h : 1 ≤ C) : mass H E ≤ H.card * C :=
  (mass_le _ _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h)

omit [Fintype α] [DecidableEq α] in
private lemma guarded {Z : Finset I} (hb : Budget D A N K b T J lam τ ρ)
    (hC : 0 ≤ C) (hj : j ∈ Z ∨ j ∉ U ∧ k-h ≤ 2) (f : I → V) (d : ℕ) :
    1 ≤ charge f U Z b (base lam τ) (delay b T lam τ) C (perk k h) d k h j := by
  have he := delay_nonneg hb
  have hu := forecast_nonneg f U hb.base_range.1 d k h j
  unfold charge
  apply le_add_of_le_of_nonneg _ (mul_nonneg he hu)
  rcases hj with hj | ⟨hj,hk⟩
  · rw [ite_eq_left hj]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left hC) (by split <;> positivity)
  rw [ite_eq_right hj,perk,ite_eq_left hk,Nat.cast_one]
  exact le_add_of_nonneg_of_le (by split <;> positivity) (le_add_of_nonneg_left (by positivity))

lemma run (hb : Budget D A N K b T J lam τ ρ) (ha : Fintype.card α = A)
    (hC : 0 ≤ C) (haY : a ∉ Y)
    (hr : Ready D T f root P H R U L F) (st : Stage D A N K b t c f R U F)
    (hl : Layer f root P H L F a d h) (hd : d ≤ T)
    (hk : 0 < (F a).card) (hs : ∀ x, x ≠ a → Waiting b c root Y F x)
    (hW : fuel T (4*b) d (F a).card h ≤ W)
    (hX : fuel T 2 d (F a).card h ≤ X) {u : ℕ}
    (ht : t + W ≤ u) (hu : u ≤ trials A b T)
    (hc : Continue D A N K b T u C E f root P Y)
    (l : ℕ) (hn : T-d + W ≤ l) :
    mass H E ≤ H.card * (reserve C ρ b c W X +
      delay b T lam τ * potential (base lam τ) d (F a).card h) := by
  induction l using Nat.strong_induction_on generalizing H R U L F c t d h W X with
  | ind l ih =>
  have hq := hb.base_range.1
  have hp := hb.positive
  have he := delay_nonneg hb
  have hρ := hb.nonneg
  have hf := mul_nonneg he (potential_nonneg hq d (F a).card h)
  have hb₁ : C + (c:ℝ)/b ≤ reserve C ρ b c W X := by
    unfold reserve
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  by_cases hstop : b ≤ c
  · exact trivial_bound (((le_add_of_nonneg_of_le hC
      ((one_le_div (by positivity)).mpr (Nat.cast_le.mpr hstop))).trans hb₁).trans
      (le_add_of_nonneg_right hf))
  by_cases hfin : 4*b ≤ (F a).card
  · apply (hc hr st (by omega) ?_).trans
    · exact mul_le_mul_of_nonneg_left (hb₁.trans (le_add_of_nonneg_right hf)) (Nat.cast_nonneg _)
    intro x
    by_cases hx : x = a
    · subst x; rw [Waiting,ite_eq_right haY]; omega
    exact hs x hx
  by_cases hend : d = T
  · subst d
    exact trivial_bound (le_add_of_nonneg_of_le (reserve_nonneg hC hρ)
      (delay_charge hb hk (st.bounded a)))
  have hr' : d < T := by omega
  have hh : h ≤ (F a).card := by obtain ⟨_,_,h',_⟩ := hl; omega
  rcases eq_or_lt_of_le hh with eq | hlt
  · subst h
    rw [rollover _ _ hk]
    exact ih (l-1) (by omega) hr st hl.roll (by omega) hk hs
      ((fuel_roll _ _ hr').trans hW) ((fuel_roll _ _ hr').trans hX) ht (by omega)
  have h₁ : 0 < W := by
    rw [fuel,ite_eq_left hr'] at hW
    omega
  let X' := X - perk (F a).card h
  have h₂ : X' + perk (F a).card h ≤ X := by
    rw [fuel,ite_eq_left hr'] at hX
    unfold X' perk
    split <;> omega
  let C' := reserve C ρ b c (W-1) X'
  have hC' : 0 ≤ C' := reserve_nonneg hC hρ
  obtain ⟨i,hi,hadv⟩ := advance hr hl hr' hlt
  have hiR := hr.live a hi
  have hiU := disjoint_left.mp (hr.apart a) hi
  have ht' := st.rates hb ha (by omega) (by omega) hiR (subset_erase.mpr ⟨hr.sub,hiU⟩)
  have hy : (Y.image root).card ≤ A := card_image_le.trans ((card_le_univ Y).trans_eq ha)
  refine hr.law.bound hiR ht'.pos E _
    ?_ ((ht'.mean hb hy he (Nat.cast_nonneg _) C' d hlt).trans
      (mul_le_mul_of_nonneg_left (add_le_add
        (reserve_toll hρ (by omega : W-1+1 ≤ W) h₂) le_rfl) (Nat.cast_nonneg _)))
  intro j hj
  by_cases hjg : j ∈ Y.image root ∨ j ∉ U ∧ (F a).card-h ≤ 2
  · exact trivial_bound (guarded hb hC' hjg f d)
  obtain ⟨U',L',F',h',hr₂,hl₂,hw,hx,hy',hz,hv,hz₀,hz₁,hz₂⟩ := hadv j hj
  have hclass : j ∈ clean f U ∨ j ∈ big f U ∨ j ∉ U := by
    by_cases hm : j ∈ U
    · exact or_iff_not_imp_left.mpr fun hn => Or.inl (mem_sdiff.mpr ⟨hm,hn⟩)
    exact Or.inr (Or.inr hm)
  have ha' : 0 < (F' a).card ∧ (F' a).card ≤ 4*b ∧
      (F' a).card+h < (F a).card+h' := by
    rcases hclass with hm|hm|hm
    · obtain ⟨h₀,h₁⟩ := hz₀ hm; omega
    · obtain ⟨h₀,h₁⟩ := hz₁ hm; omega
    have hg : ¬(F a).card-h ≤ 2 := fun h => hjg (Or.inr ⟨hm,h⟩)
    obtain ⟨h₀,h₁,h₂,h₃⟩ := hz₂ hm
    omega
  have hF (x : α) : (F' x).card ≤ 4*b := by
    by_cases he : x = a
    · subst x; exact ha'.2.1
    rw [hw x he]
    exact (card_le_card (erase_subset _ _)).trans (st.bounded x)
  have st' := st.succ hiR hj hF hx hy' hz hv
  have hs' := fun x h => waiting_next (hs x h) (hw x h) (not_or.mp hjg).1 (hr.apart x)
  obtain ⟨hw',hx'⟩ := fuel_next hr' hlt (st.bounded a) ha'.2.2
  have hx₂ : fuel T 2 d (F' a).card h' ≤ X' := by unfold X'; omega
  have hw₂ : fuel T (4*b) d (F' a).card h' ≤ W-1 := by omega
  refine (ih (l-1) (by omega) hr₂ st' hl₂ hd ha'.1 hs' hw₂ hx₂ (by omega) (by omega)).trans ?_
  have hp' := forecast_bound (d := d) hb hlt hz₀ hz₁ hz₂
  unfold charge
  rw [ite_eq_right (not_or.mp hjg).1,add_zero]
  exact mul_le_mul_of_nonneg_left
    (add_le_add reserve_pay (mul_le_mul_of_nonneg_left hp' he)) (Nat.cast_nonneg _)

end Short
end CliqueSubdivisions
