module

public import FiberBound.CartesianWindow

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

/-- Theorem G `thm:uniformRegion`.
At every sufficiently large exact degree the whole region is approximated uniformly. -/
theorem uniformRegion (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ d : ℕ, N ≤ d → ∀ x y : ℝ,
      0 ≤ x → x ≤ 1 → x/(2-x) ≤ y → y ≤ x →
      ∃ a b : ℝ, realized d a b ∧ |a/d-x| < ε ∧ |b/d-y| < ε := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (Cartesian.uniform ε hε)
  refine ⟨N,fun d hd x y hx hx' hy hy' => ?_⟩
  obtain ⟨a,b,h,hdist⟩ := hN d hd (x,y) ⟨hx,hx',hy,hy'⟩
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff] at hdist
  exact ⟨a,b,h,hdist⟩

/-- Equation (8) `thm:exactDegreeRegion`.
Limit region at all prescribed sufficiently large degrees. -/
theorem exactDegreeRegion (x y : ℝ) :
    (0 ≤ x ∧ x ≤ 1 ∧ x/(2-x) ≤ y ∧ y ≤ x) ↔
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ d : ℕ, N ≤ d →
      ∃ a b : ℝ, realized d a b ∧ |a/d-x| < ε ∧ |b/d-y| < ε := by
  constructor
  · rintro ⟨hx,hx',hy,hy'⟩ ε hε
    obtain ⟨N,hN⟩ := uniformRegion ε hε
    exact ⟨N,fun d hd => hN d hd x y hx hx' hy hy'⟩
  · intro h
    refine (bondRegion x y).mpr fun ε hε n => ?_
    obtain ⟨N,hN⟩ := h ε hε
    obtain ⟨a,b,⟨V,G,v,i,g,R,e,S,he,hs,had,hglb,ha,hb⟩,hx,hy⟩ :=
      hN (max N (n+1)) (le_max_left _ _)
    rw [← hs] at had hglb hx hy
    exact ⟨V,G,v,i,g,R,e,S,a,b,he,by omega,hglb,ha,hb,had,hx,hy⟩

end FiberBound
