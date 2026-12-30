module

public import TailCut.Local

@[expose] public section
open Finset

open scoped Classical
noncomputable section

namespace TailCut


private lemma smallSupport (q : ℕ) (hq : 100000 ≤ q) (s : Profile)
    (hs : feasible q s) (hc : cut q s ≤ q+1)
    (hv : s.second = false) : 1 ≤ s.right := by
  unfold feasible at hs
  unfold cut at hc
  simp only [hv, Bool.false_eq_true, ↓reduceIte] at hc hs
  obtain ⟨sum,_,_,bnd,br⟩ := hs
  by_contra! hr
  have hlarge : q < large q := by
    unfold large
    have h : 1 ≤ q^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_left q h]
  have ht : 0 < s.tail := by omega
  specialize br (by omega) ht
  omega

/-- Every low-cost bisection pays a large omitted-mode penalty. See `lem:barrier`. -/
theorem barrier (q : ℕ) (hq : 100000 ≤ q) (s : Profile) (hs : feasible q s)
    (B G e : ℝ) (hb : 1/(2*q:ℝ) ≤ B) (hu : B ≤ 1/((q:ℝ)+3/4))
    (hg : 80*(q:ℝ)^3 ≤ G) (he : |e| ≤ 8/(q:ℝ)^2) (hc : cut q s ≤ q+1) :
    5*(q:ℝ) ≤ treeScore q s B G e := by
  have h : (100000:ℝ) ≤ q := by exact_mod_cast hq
  have qp : 0 < (q:ℝ) := by linarith
  have bp : 0 < B := lt_of_lt_of_le (by positivity) hb
  have er := abs_le.mp he
  have err : 8/(q:ℝ)^2 ≤ 1/(4*q:ℝ) := by
    field_simp
    linarith
  have high : 1/(2*q:ℝ) ≤ 1 - (q:ℝ)*(1/(q+3/4:ℝ)) := by
    field_simp
    linarith
  have twice : 1/(2*q:ℝ) = 2*(1/(4*q:ℝ)) := by ring
  have hit : 1/(4*q:ℝ) ≤ |(if s.second then (1:ℝ) else 0) - s.right*B + e| := by
    cases hv : s.second with
    | true =>
      simp only [↓reduceIte]
      have hr : (s.right:ℝ) ≤ q := by exact_mod_cast hs.2.2.1
      have bound := mul_le_mul hr hu bp.le qp.le
      apply le_trans _ (le_abs_self _)
      linarith
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      have hr : (1:ℝ) ≤ s.right := by exact_mod_cast smallSupport q hq s hs hc hv
      have bound := mul_le_mul_of_nonneg_right hr bp.le
      refine le_trans ?_ (neg_le_abs _)
      linarith
  have sq := pow_le_pow_left₀ (show 0 ≤ 1/(4*q:ℝ) by positivity) hit 2
  rw [sq_abs] at sq
  have h0 := mul_le_mul hg sq (sq_nonneg _) (le_trans (by positivity) hg)
  have h1 : 80*(q:ℝ)^3*(1/(4*q:ℝ))^2 = 5*q := by
    field_simp
    ring
  unfold treeScore
  linarith only [h0,h1,Nat.cast_nonneg (α := ℝ) (cut q s)]

/-- Every minimizing profile cuts exactly q+2 edges. See `thm:tree`. -/
theorem treeOptimum (q : ℕ) (hq : 100000 ≤ q) (s : Profile) (hs : feasible q s)
    (B G e z : ℝ) (hb : 1/(2*q:ℝ) ≤ B) (hu : B ≤ 1/((q:ℝ)+3/4))
    (hg : 80*(q:ℝ)^3 ≤ G) (hG : G ≤ 1200*(q:ℝ)^3)
    (he : cut q s ≤ q+2 → |e| ≤ 8/(q:ℝ)^2) (hz : |z| ≤ 8/(q:ℝ)^2)
    (opt : treeScore q s B G e ≤ treeScore q (trial q) B G z) :
    cut q s = q+2 := by
  have h : (100000:ℝ) ≤ q := by exact_mod_cast hq
  have qp : 0 < (q:ℝ) := by linarith
  have gp : 0 ≤ G := le_trans (by positivity) hg
  have sq := pow_le_pow_left₀ (abs_nonneg z) hz 2
  rw [sq_abs] at sq
  have trialBound : G*z^2 < 1 := by
    refine lt_of_le_of_lt (mul_le_mul hG sq (sq_nonneg _) (by positivity)) ?_
    field_simp
    linarith
  have score : treeScore q s B G e < (q:ℝ)+3 := by
    refine lt_of_le_of_lt opt ?_
    simp [treeScore,trial,cut]
    linarith
  have low : (cut q s:ℝ) < (q:ℝ)+3 :=
    lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg gp (sq_nonneg _))) score
  have hc : cut q s < q+3 := by exact_mod_cast low
  by_contra hn
  have hlow := barrier q hq s hs B G e hb hu hg (he (by omega)) (by omega)
  linarith

end TailCut
