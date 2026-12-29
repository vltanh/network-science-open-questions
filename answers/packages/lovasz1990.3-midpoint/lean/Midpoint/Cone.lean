module

public import Midpoint.Source

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Midpoint

variable {X I : Type}

/-- An axial midpoint has zero label exactly when its starting point does. See `lem:apex`. -/
theorem apex {I : Type} [Nontrivial I] {L : ℕ} {x y z : I → ℕ}
    (hz : cone L z) (e : I) (h : ∀ j, j ≠ e → z j = x j)
    (mid : ∀ j, 2*y j = x j + z j) :
    y = 0 ↔ x = 0 := by
  constructor
  · intro h0
    subst y
    funext i
    have := mid i
    simp only [Pi.zero_apply] at this ⊢
    omega
  · intro hx
    subst x
    obtain ⟨i,hi⟩ := exists_ne e
    have zi : z i = 0 := h i hi
    funext j
    have hl := hz.2 j i
    have hh := mid j
    simp only [Pi.zero_apply] at hh ⊢
    omega

/-- Adjacent unit steps connect every lattice point of the truncated cone to the tip. See `lem:joins`. -/
theorem joins {I : Type} [Fintype I] {L : ℕ} (x : I → ℕ) (h : cone L x) :
    Relation.ReflTransGen (descent L) x 0 := by
  suffices ∀ k (a : I → ℕ), (∑ i, a i) = k → cone L a →
      Relation.ReflTransGen (descent L) a 0 by
    exact this _ x rfl h
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a hk ha
    by_cases h0 : a = 0
    · subst a
      exact Relation.ReflTransGen.refl
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h0
    obtain ⟨i,_,hmax⟩ := exists_max_image univ a ⟨j,mem_univ j⟩
    have hmax' (b) := hmax b (mem_univ _)
    have hpos : 0 < a i := by
      have := hmax' j
      simp only [Pi.zero_apply] at hj
      omega
    let b := Function.update a i (a i-1)
    have bi : b i = a i-1 := Function.update_self _ _ _
    have bj (z : I) (hz : z ≠ i) : b z = a z := Function.update_of_ne hz _ _
    have hle (z : I) : b z ≤ a z := by
      by_cases he : z = i
      · subst z
        omega
      · exact (bj _ he).le
    have hb : cone L b := by
      refine ⟨fun z => (hle z).trans (ha.1 z),?_⟩
      intro z v
      have hl := hle z
      by_cases hv : v = i
      · subst v
        have := hmax' z
        omega
      · rw [bj v hv]
        exact hl.trans (ha.2 z v)
    have hlt : (∑ z, b z) < k := by
      rw [← hk]
      exact sum_lt_sum (fun z _ => hle z) ⟨i,mem_univ _,by omega⟩
    exact Relation.ReflTransGen.head ⟨hb,i,by omega,fun z hz => (bj z hz).symm⟩
      (ih _ hlt b rfl hb)

/-- The central box is contained in the truncated cone. See `lem:sandwich`. -/
theorem sandwich {I : Type} {L : ℕ} (x : I → ℕ)
    (lo : ∀ i, 2*L ≤ 3*x i) (hi : ∀ i, 3*x i ≤ 4*L) :
    cone L x := by
  constructor
  · intro i
    have := hi i
    omega
  · intro i j
    have := hi i
    have := lo j
    omega

end Midpoint
