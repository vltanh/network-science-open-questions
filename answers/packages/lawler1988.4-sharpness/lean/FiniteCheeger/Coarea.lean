module

public import FiniteCheeger.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiniteCheeger

variable {V E : Type} [Fintype V] [Fintype E]

private def supp (g : V → ℝ) := univ.filter fun x => 0 < g x
private def flag (g : V → ℝ) (x : V) : ℝ := if 0 < g x then 1 else 0

omit [Fintype V] in
private theorem residual {g : V → ℝ} (hg : ∀ x, 0 ≤ g x)
    {d : ℝ} (hd : ∀ x, 0 < g x → d ≤ g x) (x y : V) :
    |(g x - d * flag g x) - (g y - d * flag g y)| =
      |g x - g y| - d * |flag g x - flag g y| := by
  rcases (hg x).eq_or_lt with h|h <;> rcases (hg y).eq_or_lt with k|k
  · simp [flag,← h,← k]
  · have hk := hd y k
    simp [flag,← h,k,abs_of_nonneg k.le,abs_of_nonpos (sub_nonpos.mpr hk)]
  · have hh := hd x h
    simp [flag,h,← k,abs_of_nonneg h.le,abs_of_nonneg (sub_nonneg.mpr hh)]
  · simp [flag,h,k]

private theorem layer {G : Network V E} {h : ℝ} (hc : G.expands h)
    (n : ℕ) (g : V → ℝ) (hg : ∀ x, 0 ≤ g x) (hn : #(supp g) ≤ n) :
    h * G.vol g ≤ G.flow g := by
  induction n generalizing g with
  | zero =>
    have hz : g = fun _ => 0 := by
      funext x
      symm
      apply (hg x).eq_or_lt.resolve_right
      exact fun h => (card_pos.mpr (show (supp g).Nonempty from
        ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩)).not_ge hn
    exact hc g (by simp [hz,indicator])
  | succ n ih =>
    by_cases hs : (supp g).Nonempty
    · obtain ⟨x,hx,hmin⟩ := exists_min_image (supp g) g hs
      have hp := (mem_filter.mp hx).2
      have hd (y : V) (hy : 0 < g y) := hmin y (mem_filter.mpr ⟨mem_univ _,hy⟩)
      let f := fun y => g y - g x * flag g y
      have hf (y : V) : 0 ≤ f y := by
        rcases (hg y).eq_or_lt with h|h
        · simp [f,flag,← h]
        · simpa [f,flag,h] using sub_nonneg.mpr (hd y h)
      have ht : supp f ⊂ supp g := by
        have sub : supp f ⊆ supp g := by
          intro y hy
          refine mem_filter.mpr ⟨mem_univ y,?_⟩
          rcases (hg y).eq_or_lt with h|h
          · have hh := (mem_filter.mp hy).2
            simp [f,flag,← h] at hh
          exact h
        refine (ssubset_iff_of_subset sub).mpr ⟨x,hx,?_⟩
        simp [supp,f,flag,hp]
      have hi := ih f hf (by have := card_lt_card ht; omega)
      have ha : G.vol f = G.vol g - g x * G.vol (flag g) := by
        simp only [Network.vol,f,mul_sub,sum_sub_distrib,mul_sum]
        congr 1
        exact sum_congr rfl fun y _ => by ring
      have hb : G.flow f = G.flow g - g x * G.flow (flag g) := by
        have eq (a b : V) : |f a - f b| = |g a - g b| -
            g x * |flag g a - flag g b| := residual hg hd a b
        simp only [Network.flow,eq]
        simp only [f,mul_sub,sum_sub_distrib,mul_add,mul_sum]
        simp only [show ∀ a b : ℝ, a * (g x * b) = g x * (a*b) from fun a b => by ring]
        ring
      rw [ha,hb] at hi
      have hv := hc (flag g) (by intro y; simp [flag]; exact le_or_gt _ _)
      linarith only [hi,mul_le_mul_of_nonneg_left hv hp.le]
    · exact ih g hg (by simp [not_nonempty_iff_eq_empty.mp hs])

/-- Finite coarea by removing the lowest positive layer, `lem:coarea`. -/
theorem coarea {V E : Type} [Fintype V] [Fintype E]
    {G : Network V E} {h : ℝ} (hc : G.expands h) (g : V → ℝ) (hg : ∀ x, 0 ≤ g x) :
    h * G.vol g ≤ G.flow g := by
  exact layer hc _ g hg le_rfl

end FiniteCheeger
