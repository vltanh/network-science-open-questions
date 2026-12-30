module

public import FiberBound.CartesianTriple
public import FiberBound.Threshold

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

open MeasureTheory

namespace Cartesian

open Filter

def region : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.1/(2-p.1) ≤ p.2 ∧ p.2 ≤ p.1}

def close (d : ℕ) (p : ℝ × ℝ) (ε : ℝ) : Prop :=
  ∃ a b : ℝ, realized d a b ∧ dist (a/d,b/d) p < ε

lemma in_square {p : ℝ × ℝ} (h : p ∈ region) :
    p ∈ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1 := by
  obtain ⟨hx,hx',hy,hy'⟩ := h
  exact ⟨⟨hx,hx'⟩,⟨(div_nonneg hx (by linarith)).trans hy,hy'.trans hx'⟩⟩

lemma seed {p : ℝ × ℝ} (h : p ∈ region) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ close k p ε := by
  obtain ⟨V,G,v,i,g,R,e,S,a,b,he,hs,hglb,ha,hb,had,hx,hy⟩ :=
    (bondRegion p.1 p.2).mp h ε hε 0
  refine ⟨S.card,hs,a,b,⟨V,G,v,i,g,R,e,S,he,rfl,had,hglb,ha,hb⟩,?_⟩
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  exact max_lt hx hy

/-- Copying a degree-k graph m times leaves a remainder r for the clique.
Its effect on either normalized coordinate is bounded by r/d. -/
lemma coordinate {k d m r : ℕ} {x a ε : ℝ} (hk : 0 < k) (hd : 0 < d)
    (heq : m*k+r = d) (hr : (r:ℝ) < ε*d/2)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (ha : |a/k-x| < ε/2) :
    |(m*a+r)/d-x| < ε := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have he : (m:ℝ)*k+r = d := by exact_mod_cast heq
  have hh : (m*a+r)/d-x = ((m:ℝ)*k*(a/k-x) + r*(1-x))/d := by
    rw [eq_div_iff hd'.ne',sub_mul,div_mul_cancel₀ _ hd'.ne',← he]
    field_simp
    ring
  have hu : |(m:ℝ)*k*(a/k-x)| < d*(ε/2) := by
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ m*k)]
    have hle : (m:ℝ)*k ≤ d := by linarith [Nat.cast_nonneg (α := ℝ) r]
    exact (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left ha hd')
  have hv : |(r:ℝ)*(1-x)| ≤ r := by
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hx.2))]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (sub_le_self _ hx.1)
  rw [hh,abs_div,abs_of_pos hd',div_lt_iff₀ hd']
  exact (abs_add_le _ _).trans_lt (by linarith)

lemma pointwise {p : ℝ × ℝ} (h : p ∈ region) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, close d p ε := by
  obtain ⟨k,hk,a,b,ht,hdist⟩ := seed h (ε/2) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt ((k:ℝ)/(ε/2))
  rw [div_lt_iff₀ (by positivity)] at hN
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff] at hdist
  have hs := in_square h
  refine eventually_atTop.mpr ⟨max k N,fun d hd => ?_⟩
  obtain ⟨hkd,hNd⟩ := max_le_iff.mp hd
  have hd' := hk.trans_le hkd
  let m := d / k
  let r := d % k
  have heq : m*k+r = d := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hr : (r:ℝ) < ε*d/2 := by
    have hrk : (r:ℝ) < k := by exact_mod_cast Nat.mod_lt d hk
    have hn : (N:ℝ) ≤ d := by exact_mod_cast hNd
    linarith [mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ ε/2)]
  have hu := pad (copies ht m (Nat.div_pos hkd hk)) r
  rw [heq] at hu
  refine ⟨_,_,hu,?_⟩
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  exact max_lt (coordinate hk hd' heq hr hs.1 hdist.1)
    (coordinate hk hd' heq hr hs.2 hdist.2)

/-- A finite net removes the dependence of the degree cutoff on the target point. -/
lemma uniform (ε : ℝ) (hε : 0 < ε) : ∀ᶠ d : ℕ in atTop, ∀ p ∈ region, close d p ε := by
  have ht : TotallyBounded region := TotallyBounded.subset (fun _ => in_square)
    (isCompact_Icc.prod isCompact_Icc).totallyBounded
  have hδ : 0 < ε/2 := by positivity
  obtain ⟨F,hF,hf,hcover⟩ := Metric.finite_approx_of_totallyBounded ht _ hδ
  have hu : ∀ᶠ d : ℕ in atTop, ∀ p ∈ F, close d p (ε/2) :=
    (eventually_all_finite hf).mpr fun p hp => pointwise (hF hp) _ hδ
  filter_upwards [hu] with d hd
  intro p hp
  obtain ⟨q,hq,hpq⟩ := Set.mem_iUnion₂.mp (hcover hp)
  obtain ⟨a,b,hab,hdist⟩ := hd q hq
  have hqp : dist q p < ε/2 := (dist_comm p q) ▸ Metric.mem_ball.mp hpq
  exact ⟨a,b,hab,(dist_triangle _ q _).trans_lt (by linarith)⟩

end Cartesian
end FiberBound
