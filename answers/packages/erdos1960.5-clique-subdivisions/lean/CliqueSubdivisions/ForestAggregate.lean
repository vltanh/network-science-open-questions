module

public import CliqueSubdivisions.ForestNormalizer

/-! Sum over the possible core vertex sets and sizes at a prescribed
internal edge count. A uniform local estimate for the Poisson and Borel factors
leaves a renewal sum bounded by one. -/

@[expose] public section

namespace CliqueSubdivisions.Forest

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Real Simplicity

variable {n m : ℕ} {w x y c h : ℝ}

def tilted (w h : ℝ) (S : EdgeSet n) :=
  independent (w/(1+w)) S * exp (h*coreSurplus S)

/-- Surplus-weighted graph probability at m internal edges. -/
def strip (n m : ℕ) (w h : ℝ) :=
  ∑ S : EdgeSet n, if size S = m then tilted w h S else 0

def layerBound (n m : ℕ) (w x h : ℝ) (s : ℕ) := normalizer n w *
    (6*exp (-m)*tilt x h ^ s*renewal (2*m+1) s (2*m) (x*exp h) *
      rootedWeight s (n-s) w)

lemma strip_by_cell (n m : ℕ) (w h : ℝ) :
    strip n m w h = ∑ C ∈ (univ : Finset (Fin n)).powerset, ∑ S ∈ cell C m, tilted w h S := by
  have he (S : EdgeSet n) (_ : S ∈ univ.filter (fun S : EdgeSet n => size S = m)) :
      verts S ∈ (univ : Finset (Fin n)).powerset := mem_powerset.mpr (subset_univ _)
  rw [strip,← sum_filter,← sum_fiberwise_of_maps_to he]
  apply sum_congr rfl
  intro C _
  apply sum_congr _ (fun _ _ => rfl)
  ext S
  simp [cell,and_comm]

lemma layer_bound (hw : 0 < w) (hx : 0 ≤ x) (hxx : x^2 = 2*m*w)
    (h : ℝ) (C : Finset (Fin n)) :
    ∑ S ∈ cell C m, tilted w h S ≤ layerBound n m w x h C.card := by
  have he (S : EdgeSet n) (hS : S ∈ cell C m) :
      tilted w h S = normalizer n w * (w^S.card * exp (h*(2*m-2*C.card))) := by
    obtain ⟨ha,hm⟩ := cell_iff.mp hS
    have hs : coreSize S = C.card := congrArg card ha
    have ht := profile_eq S
    rw [hm,hs] at ht
    have hu : (coreSurplus S:ℝ) = 2*m-2*C.card := by
      have h' : 2*(m:ℝ) = 2*C.card+coreSurplus S := by exact_mod_cast ht
      linarith only [h']
    rw [tilted,independent_eq hw,hu,mul_assoc]
  rw [sum_congr rfl he,← mul_sum,← sum_mul,layerBound]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact (mul_le_mul_of_nonneg_right (cell_mass hw.le C m) (exp_pos _).le).trans
    ((mul_right_comm _ _ _).le.trans (mul_le_mul_of_nonneg_right
      (interior_bound hw hx hxx h C) (rooted_nonneg hw.le _ _)))

lemma strip_sum (hw : 0 < w) (hx : 0 ≤ x) (hxx : x^2 = 2*m*w) (n : ℕ) (h : ℝ) :
    strip n m w h ≤ ∑ s ∈ range (n+1), (n.choose s:ℝ)*layerBound n m w x h s := by
  rw [strip_by_cell]
  have h' := sum_powerset_bound (univ : Finset (Fin n))
    (f := fun C => ∑ S ∈ cell C m, tilted w h S) (g := layerBound n m w x h)
    (fun C _ => layer_bound hw hx hxx h C)
  rw [card_univ,Fintype.card_fin] at h'
  exact h'

lemma rooted_control (hw : 0 < w) (hy : 0 ≤ y) (hy' : y ≤ 1) (s b : ℕ)
    {R p : ℝ} (hp : 0 ≤ p) (hR : ∀ t, p * borel s t y ≤ R) :
    p * (rootedWeight s b w * arg w y ^ b / b.factorial *
      exp (-(s:ℝ)*y - pure w y)) ≤ R := by
  rcases hp.eq_or_lt with he|he
  · subst p
    simpa only [zero_mul] using hR 0
  have h := rooted_bound hw hy hy' s b (R := R/p)
    (fun t => (le_div_iff₀ he).mpr ((mul_comm _ _).le.trans (hR t)))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (exp_pos _).le) hp).trans_eq ?_
  rw [show -(s:ℝ)*y - pure w y = -(s*y + pure w y) by ring,exp_neg]
  field_simp

lemma strip_upper (hw : 0 < w) (hx : 0 ≤ x) (hxx : x^2 = 2*m*w)
    (hy : 0 < y) (hy' : y ≤ 1) (hn : 0 < n) (hc : c = n*w) (hc' : c ≤ 2)
    (h : ℝ) {R : ℝ} (hr : 0 ≤ R)
    (hR : ∀ s t, poissonAtom (rate w x y h) s * borel s t y ≤ R) :
    strip n m w h ≤ 18*exp 3*√n * exp (action c x y h / w) * R := by
  refine (strip_sum hw hx hxx n h).trans ?_
  have hq := common_nonneg n m hw x hy h
  let f s := renewal (2*m+1) s (2*m) (x*exp h)
  calc
    _ ≤ ∑ s ∈ range (n+1), common n m w x y h * f s * R := by
      apply sum_le_sum
      intro s hs
      rw [layerBound,weight_identity hw hy (Nat.le_of_lt_succ (mem_range.mp hs)),
        mul_assoc _ (poissonAtom _ s) _]
      have hr' : 0 ≤ rate w x y h := mul_nonneg (by positivity) (tilt_nonneg hx _)
      exact mul_le_mul_of_nonneg_left (rooted_control hw hy.le hy' s _
        (Histogram.atom_nonneg hr' _) (hR s))
        (mul_nonneg hq (renewal_nonneg (by positivity) _ _ _))
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum]
      apply mul_le_mul_of_nonneg_right _ hr
      exact (mul_le_of_le_one_right hq (renewal_sum (by positivity) _ _ _)).trans
        (common_upper hw hy hn hc hc' hxx h)

lemma strip_crude (hw : 0 < w) (hx : 0 ≤ x) (hxx : x^2 = 2*m*w)
    (hy : 0 < y) (hy' : y ≤ 1) (hn : 0 < n) (hc : c = n*w) (hc' : c ≤ 2) :
    strip n m w 0 ≤ 18*exp 3*√n * exp (action c x y 0 / w) := by
  rw [← mul_one (18*exp 3*√n * exp _)]
  refine strip_upper hw hx hxx hy hy' hn hc hc' 0 zero_le_one ?_
  intro s t
  have hr : 0 ≤ rate w x y 0 := mul_nonneg (by positivity) (tilt_nonneg hx _)
  exact (mul_le_of_le_one_right (Histogram.atom_nonneg hr s) (borel_one hy.le s t)).trans
    ((Histogram.atom_sum _).summable.le_tsum s (fun j _ => Histogram.atom_nonneg hr j) |>.trans_eq
      (Histogram.atom_sum _).tsum_eq)

end

end CliqueSubdivisions.Forest
