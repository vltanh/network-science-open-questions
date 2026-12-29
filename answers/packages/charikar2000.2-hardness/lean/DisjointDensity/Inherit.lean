module

public import DisjointDensity.Darts

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

variable {C V : Type} [Fintype C] [Fintype V]

theorem stochastic_inflate (C : Type) [Fintype C] [Nonempty C] {H : Kernel V}
    (hH : Stochastic H) : Stochastic (inflate C H) := by
  refine ⟨fun p q => div_nonneg (hH.1 _ _) (Nat.cast_nonneg _), ?_, ?_⟩
  · intro p q
    unfold inflate
    rw [hH.2.1 p.1 q.1]
  · intro p
    have hp : (Fintype.card C : ℝ) ≠ 0 := by positivity
    simp [inflate, Fintype.sum_prod_type, mul_div_cancel₀ _ hp, hH.2.2]

theorem scatter_inflate (C : Type) [Fintype C] (H R : Kernel V) (μ : ℝ) :
    inflate C (calibrated H R μ) = calibrated (inflate C H) (inflate C R) μ := by
  ext p q
  unfold calibrated inflate
  rw [Fintype.card_prod, Nat.cast_mul, ← div_div]
  ring

theorem rect_inflate (C : Type) [Fintype C] [Nonempty C] (H : Kernel V)
    (S T : Finset V) :
    rectangle (inflate C H) (S ×ˢ (univ : Finset C)) (T ×ˢ univ) =
      Fintype.card C * rectangle H S T := by
  have hm (A : Finset V) : means (mark (A ×ˢ (univ : Finset C))) = mark A := by
    ext i
    by_cases hi : i ∈ A <;> simp [means, avg, slice, mark, hi, Fintype.card_ne_zero]
  rw [← form_mark, form_inflate, hm, hm, form_mark]

attribute [local instance high] prodDecidable

theorem inflate_profile (C : Type) [Fintype C] [Nonempty C] {H R : Kernel V}
    {γ : ℝ} (h : Realizes H R γ) :
    Realizes (inflate C H) (inflate C R) γ := by
  obtain ⟨hH, hd, hR, hcut, S, hs, hc, hr⟩ := h
  refine ⟨stochastic_inflate C hH, fun p => by simp [inflate, hd],
    stochastic_inflate C hR, blockCut V C H hd γ hcut, S ×ˢ univ, ?_, ?_, ?_⟩
  · rw [card_product, card_univ, Fintype.card_prod, ← mul_assoc, hs]
  · have he : (S ×ˢ (univ : Finset C))ᶜ = Sᶜ ×ˢ univ := by ext; simp
    rw [he, rect_inflate, Fintype.card_prod, Nat.cast_mul]
    linarith only [congrArg (fun z : ℝ => z * Fintype.card C) hc]
  · have he : (S ×ˢ (univ : Finset C))ᶜ = Sᶜ ×ˢ univ := by ext; simp
    rw [he, rect_inflate, hr, card_product, card_univ, Nat.cast_mul, mul_comm]

theorem form_times (a : ℝ) (H : Kernel V) (f g : V → ℝ) :
    form (times a H) f g = a * form H f g := by
  simp only [form, times, mul_sum, mul_assoc]

theorem near_times {H R : Kernel V} {δ : ℝ} (h : Near H R δ) {a : ℝ} (ha : 0 ≤ a) :
    Near (times a H) (times a R) (a * δ) := by
  intro f g
  rw [form_times, form_times, ← mul_sub, abs_mul, abs_of_nonneg ha]
  exact (mul_le_mul_of_nonneg_left (h f g) ha).trans_eq (by ring)

theorem near_add {A B C : Kernel V} {u v : ℝ} (h : Near A B u) (h' : Near B C v) :
    Near A C (u + v) := by
  intro f g
  rw [add_mul, add_mul]
  exact (abs_sub_le _ (form B f g) _).trans (add_le_add (h f g) (h' f g))

omit [Fintype V] in
theorem rect_adj (G : Arc V) (S T : Finset V) :
    rectangle (adjacency G) S T = (edges G S T : ℝ) := by
  rw [edges, ← sum_boole, sum_product]
  rfl

end DisjointDensity
