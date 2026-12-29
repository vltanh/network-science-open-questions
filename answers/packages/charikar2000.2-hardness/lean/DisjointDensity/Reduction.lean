module

public import DisjointDensity.Blocks

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

variable {V C : Type}

private theorem arc_total (G : Arc V) (S T : Finset V) :
    edges G S T + missing G S T = #S * #T := by
  unfold edges missing
  rw [card_filter_add_card_filter_not, card_product]

private theorem balance (x a L s t B : ℕ) (hs : s = x*L) (ht : s+t = 2*(a*L))
    (hg : 4*B < L) (he : (a*L)^2 ≤ s*t+4*B) : x = a := by
  let m := a*L
  have hl : 4*B < L^2 := by nlinarith
  have ht' : s+t = 2*m := ht
  have he' : m^2 ≤ s*t + 4*B := he
  rcases lt_trichotomy x a with h|h|h
  · have hu : s+L ≤ m := by
      rw [hs, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right L h
    nlinarith [congrArg (s * ·) ht']
  · exact h
  · have hu : m+L ≤ s := by
      rw [hs, show m = a*L from rfl, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right L h
    nlinarith [congrArg (s * ·) ht']

/-- Threshold feasibility is equivalent to a small bisection. See `thm:reduction`. -/
theorem reduction (V : Type) [Fintype V] (H : Arc V) (a B : ℕ)
    (ha : 1 ≤ a) (hn : Fintype.card V = 2*a) (hb : B ≤ a^2) :
    Accepts (build H) (half V) B ↔ Bisects H B := by
  have hw : width V = 2*a*((2*a+1)*2) := by
    simp [width, Copies, hn]
  have hg : 4*B + 2 < width V := by rw [hw]; nlinarith
  have hh : half V = a*width V := by simp [half, hn]
  have hp : Fintype.card (Point V) = 2*half V := by
    change Fintype.card (V × Copies V) = _
    rw [Fintype.card_prod, hn, mul_assoc, hh, width]
  have hb' : 4*B < half V := by
    rw [hh]
    nlinarith
  constructor
  · rintro ⟨S,T,hs,ht,hd,hm⟩
    have hu := card_union_of_disjoint hd
    have hle : #S + #T ≤ 2*half V := by
      rw [← hu, ← hp]
      exact card_le_univ _
    obtain ⟨he,hq,hr⟩ := deficit _ _ _ _ _ _ (card_pos.mpr hs) (card_pos.mpr ht) hle
      (arc_total (build H) S T) hb' hm
    have hc := eq_univ_of_card (S ∪ T) (hu.trans (he.trans hp.symm))
    obtain ⟨X, rfl, rfl⟩ := blocks V H S T hd hc (by omega)
    rw [cost] at hq
    rw [hh] at hr he
    have hx := balance _ _ _ _ _ _ (card_block X) he (by omega) hr
    exact ⟨X, by omega, by omega⟩
  · rintro ⟨X,hx,hc⟩
    have hs : #(block X) = half V := by rw [card_block, hh, show #X = a by omega]
    have ht : #(block Xᶜ) = half V := by
      rw [card_block, hh, show #Xᶜ = a by rw [card_compl]; omega]
    have hd : Disjoint (block X) (block Xᶜ) :=
      disjoint_product.mpr (Or.inl (show Disjoint X Xᶜ from disjoint_left.mpr (fun _ h h' => mem_compl.mp h' h)))
    refine ⟨block X, block Xᶜ, card_pos.mp (by omega), card_pos.mp (by omega), hd, ?_⟩
    have he := arc_total (build H) (block X) (block Xᶜ)
    rw [cost, hs, ht] at he
    have hu : (half V)^2 ≤ 2*B + edges (build H) (block X) (block Xᶜ) := by
      rw [sq]
      omega
    have hp' : 0 < half V := by omega
    have hs' : 0 < (half V : ℝ) := by exact_mod_cast hp'
    unfold Meets density scale
    rw [hs, ht, Real.sqrt_mul_self hs'.le, mul_div_cancel₀ _ hs'.ne']
    exact_mod_cast hu

end DisjointDensity
