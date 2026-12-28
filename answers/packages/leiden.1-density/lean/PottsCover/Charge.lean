module

public import PottsCover.Costs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PottsCover

variable {V : Type}

variable (G : SimpleGraph V) (g : ℝ) {C : Finset V} {u v : V}

def around (C : Finset V) :=
  C.filter (fun y => ∃ x ∈ low G g C, G.Adj x y)

lemma low_sub (C : Finset V) : low G g C ⊆ C :=
  filter_subset _ _

lemma low_degree_le (hg : 0 < g) (hd : Dense G g C)
    (hu : u ∈ low G g C) (hv : v ∈ C) : deg G C u ≤ deg G C v := by
  have ht := (mem_filter.mp hu).2
  have hs := (inequalities G g C hd).1 v hv
  unfold slack at ht hs
  have h : deg G C u < deg G C v + 1 := by linarith
  rw [deg_nat, deg_nat] at h ⊢
  norm_cast at h ⊢
  omega

lemma low_degree (hg : 0 < g) (hd : Dense G g C)
    (hu : u ∈ low G g C) (hv : v ∈ low G g C) : deg G C u = deg G C v :=
  le_antisymm (low_degree_le G g hg hd hu (low_sub G g C hv))
    (low_degree_le G g hg hd hv (low_sub G g C hu))

lemma around_sub (hd : Dense G g C) : around G g C ⊆ C \ low G g C := by
  intro y hy
  obtain ⟨hyC, x, hx, he⟩ := mem_filter.mp hy
  refine mem_sdiff.mpr ⟨hyC, fun h => ?_⟩
  have hxy := (inequalities G g C hd).2 x (low_sub G g C hx) y hyC he
  linarith [(mem_filter.mp hx).2, (mem_filter.mp h).2]

lemma high_slack (v : V) (hv : v ∈ C \ low G g C) :
    1-g ≤ slack G g C v := by
  obtain ⟨h, hn⟩ := mem_sdiff.mp hv
  exact le_of_not_gt fun ht => hn (mem_filter.mpr ⟨h, ht⟩)

lemma around_degree (hu : u ∈ low G g C) :
    deg G (around G g C) u = deg G C u := by
  apply sum_subset (filter_subset _ _)
  intro y hy ny
  have h : ¬ G.Adj u y := fun he => ny (mem_filter.mpr ⟨hy, u, hu, he⟩)
  simp [edge, h]

lemma incidence (hg : 0 < g) (hd : Dense G g C) (hu : u ∈ low G g C) :
    (low G g C).card * deg G C u ≤ ∑ v ∈ around G g C, deg G C v := by
  have he : arcs G (low G g C) (around G g C) =
      (low G g C).card * deg G C u := by
    unfold arcs
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun v hv => (around_degree G g hv).trans
      (low_degree G g hg hd hv hu)
  rw [← he, arcs_symm]
  exact sum_le_sum fun v _ => deg_mono G (low_sub G g C) v

lemma pair_price (b l q t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ b)
    (hl : 0 ≤ l) (hq : l ≤ 2*q) :
    b*(q + l/2) ≤ q*(2*b-t) + l*t := by
  by_cases h : q ≤ l
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) ht,
      mul_nonneg (sub_nonneg.mpr hq) (ht.trans ht')]
  · nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr ht'),
      mul_nonneg hl (ht.trans ht')]

lemma degree_price (b l q d t : ℝ) (hb : b ≤ 1) (ht : 0 ≤ t)
    (hq : 0 ≤ q) (h : 2*q ≤ l) (hd : 2 ≤ d) :
    b*(q + l/2) ≤ l*d - q*(d-t) + l*t := by
  have hl : 0 ≤ l := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ q + l/2 by linarith),
    mul_nonneg (show 0 ≤ l-q by linarith) (sub_nonneg.mpr hd),
    mul_nonneg hl ht, mul_nonneg hq ht]

lemma low_sum (hg : 0 < g) (hd : Dense G g C) (hu : u ∈ low G g C) :
    (∑ v ∈ low G g C, slack G g C v) = (low G g C).card * slack G g C u := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun v hv => ?_
  rw [slack, slack, low_degree G g hg hd hv hu]

lemma group_cost (hg : 0 < g) (hd : Dense G g C) (hu : u ∈ low G g C)
    (h : (low G g C).card ≤ 2 * (around G g C).card ∨ 2 ≤ deg G C u) :
    (1-g)*((around G g C).card + (low G g C).card / (2 : ℝ)) ≤
      (∑ v ∈ around G g C, slack G g C v) + ∑ v ∈ low G g C, slack G g C v := by
  rw [low_sum G g hg hd hu]
  have ht := (inequalities G g C hd).1 u (low_sub G g C hu)
  by_cases hq : (low G g C).card ≤ 2 * (around G g C).card
  · refine le_trans (pair_price _ _ _ _ ht (mem_filter.mp hu).2.le (by positivity)
      (by exact_mod_cast hq)) (add_le_add_left ?_ _)
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro y hy
    obtain ⟨hyC, x, hx, he⟩ := mem_filter.mp hy
    have hxy := (inequalities G g C hd).2 x (low_sub G g C hx) y hyC he
    simp only [slack, low_degree G g hg hd hx hu] at hxy ⊢
    linarith
  · have h := h.resolve_left hq
    have hq' : 2 * ((around G g C).card : ℝ) ≤ (low G g C).card := by
      exact_mod_cast (le_of_not_ge hq)
    refine le_trans (degree_price (1-g) _ _ _ _ (by linarith) ht (by positivity)
      hq' h) (add_le_add_left ?_ _)
    simp only [slack, sum_sub_distrib, sum_const, nsmul_eq_mul]
    linarith [incidence G g hg hd hu]

end PottsCover
