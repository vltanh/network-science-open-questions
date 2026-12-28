module

public import PottsCover.Comparison

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PottsCover

variable {V : Type}

variable (G : SimpleGraph V) (g : ℝ) {C : Finset V}

lemma deg_nonneg (C : Finset V) (v : V) : 0 ≤ deg G C v :=
  sum_nonneg fun y _ => edge_nonneg G v y

lemma deg_one (hg : 0 < g) (hd : Dense G g C) (hc : 2 ≤ C.card)
    (v : V) (hv : v ∈ C) : 1 ≤ deg G C v := by
  have h := (inequalities G g C hd).1 v hv
  have hc' : (2 : ℝ) ≤ C.card := by exact_mod_cast hc
  unfold slack at h
  have hdv : 0 < deg G C v := by nlinarith
  rw [deg_nat] at hdv ⊢
  norm_cast at hdv ⊢

lemma high_volume (hg : 0 < g) (hd : Dense G g C) (hc : 2 ≤ C.card) :
    (C.card : ℝ) - (low G g C).card / (2:ℝ) ≤
      ∑ v ∈ C \ low G g C, deg G C v := by
  by_cases h : (low G g C).Nonempty
  · obtain ⟨u,hu⟩ := h
    have h₁ := deg_one G g hg hd hc u (low_sub G g C hu)
    have ha := mul_le_mul_of_nonneg_left h₁
      (show 0 ≤ ((low G g C).card:ℝ) by positivity)
    have hb := (incidence G g hg hd hu).trans
      (sum_le_sum_of_subset_of_nonneg (around_sub G g hd)
        (fun v _ _ => deg_nonneg G C v))
    have hd₂ : (2:ℝ) * (C \ low G g C).card ≤
        ∑ v ∈ C \ low G g C, deg G C v := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun v hv => ?_
      have hh := high_slack G g v hv
      have hl := (mem_filter.mp hu).2
      unfold slack at hh hl
      have hx : 1 < deg G C v := by linarith
      rw [deg_nat] at hx ⊢
      norm_cast at hx ⊢
    rw [card_diff (low_sub G g C)] at hd₂
    linarith
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero, zero_div,
      sub_zero, sdiff_empty, ← mul_one (C.card:ℝ), ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (deg_one G g hg hd hc)

/-- The surplus paid on internal edges covers half the block price. See `lem:returned`. -/
theorem returned {V : Type} (G : SimpleGraph V) (g : ℝ) (C : Finset V)
    (hg : 0 < g) (hd : Dense G g C) :
    (∑ v ∈ C, price G g C v) + arcs G C C ≤
      2 * ∑ v ∈ C, deg G C v * price G g C v := by
  by_cases hc : 2 ≤ C.card
  · have hh : (∑ v ∈ C \ low G g C, deg G C v * price G g C v) =
        ∑ v ∈ C \ low G g C, deg G C v := by
      exact sum_congr rfl fun v hv => by simp [price, hc, (mem_sdiff.mp hv).2]
    have hl : (∑ v ∈ low G g C, deg G C v * price G g C v) =
        (∑ v ∈ low G g C, deg G C v) * (1/2:ℝ) := by
      rw [sum_mul]
      exact sum_congr rfl fun v hv => by simp [price, hc, hv]
    unfold arcs
    rw [price_total G g hc, ← sum_sdiff (low_sub G g C),
      ← sum_sdiff (low_sub G g C) (f := fun v => deg G C v * price G g C v), hh, hl]
    linarith [high_volume G g hg hd hc]
  · by_cases h : C.Nonempty
    · obtain ⟨x,hx⟩ := h
      rw [small_part hx hc]
      norm_num [price, arcs, deg]
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp [arcs]

def excess (x : V → ℝ) (u v : V) :=
  edge G u v * x u + edge G v u * x v - edge G u v

lemma total_excess (x : V → ℝ) (C : Finset V) :
    (∑ u ∈ C, ∑ v ∈ C, excess G x u v) =
    2 * (∑ v ∈ C, deg G C v * x v) - arcs G C C := by
  have hs : (∑ u ∈ C, ∑ v ∈ C, edge G v u * x v) =
      ∑ v ∈ C, ∑ u ∈ C, edge G v u * x v := sum_comm
  simp only [excess, sum_sub_distrib, sum_add_distrib, hs, arcs, deg, sum_mul, two_mul]

lemma covered_excess {x : V → ℝ} (hx : Covers G x) (u v : V) :
    0 ≤ excess G x u v := by
  unfold excess
  rw [edge_symm G v u]
  by_cases h : G.Adj u v
  · simpa only [edge, ite_eq_left h, one_mul, sub_nonneg] using hx.2 u v h
  simp [edge,h]

/-- The same fractional cover pays a degree budget after the internal correction. See `thm:budget`. -/
theorem budget {V : Type} [Fintype V] (G : SimpleGraph V) (g : ℝ)
    (P : Finset (Finset V)) (hg : 0 < g) (hlt : g < 1)
    (hp : IsPartition P) (hd : ∀ C ∈ P, Dense G g C) (hn : NodeOptimal G g P) :
    ∃ x : V → ℝ, Covers G x ∧ (1-g) * (∑ v, x v) ≤ 2 * quality G g P ∧
      arcs G univ univ ≤ ∑ v, (2 * deg G univ v - 1) * x v := by
  obtain ⟨x,hp',hx,hq⟩ := priced G g P hg hlt hp hd hn
  refine ⟨x,hx,hq,?_⟩
  have h : (∑ v, x v) ≤ ∑ v, ∑ u, excess G x v u := by
    rw [sum_parts hp, sum_parts hp (fun v => ∑ u, excess G x v u)]
    apply sum_le_sum
    intro C hc
    refine le_trans (b := ∑ v ∈ C, ∑ u ∈ C, excess G x v u) ?_ ?_
    · rw [total_excess]
      have h₁ := sum_congr (s₁ := C) rfl (hp' C hc)
      have h₂ := sum_congr (s₁ := C) rfl fun v hv =>
        congrArg (deg G C v * ·) (hp' C hc v hv)
      rw [h₁, h₂]
      linarith [returned G g C hg (hd C hc)]
    · exact sum_le_sum fun v _ => sum_le_sum_of_subset_of_nonneg (subset_univ C)
        fun u _ _ => covered_excess G hx v u
  rw [total_excess] at h
  simp only [sub_mul, one_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
  linarith

/-- The edge count yields an a priori quality guarantee at bounded degree. See `thm:floor`. -/
theorem edgeFloor {V : Type} [Fintype V] (G : SimpleGraph V) (g Δ : ℝ)
    (P Q : Finset (Finset V)) (hg : 0 < g) (hlt : g < 1)
    (hp : IsPartition P) (hd : ∀ C ∈ P, Dense G g C) (hn : NodeOptimal G g P)
    (hq : IsPartition Q) (hΔ : 1 ≤ Δ) (hb : ∀ v, deg G univ v ≤ Δ) :
    quality G g Q ≤ (1-g) * (arcs G univ univ / 2) ∧
      (1-g) * (arcs G univ univ / 2) ≤ (2 * Δ - 1) * quality G g P := by
  constructor
  · have ha : (∑ C ∈ Q, arcs G C C) ≤ arcs G univ univ := by
      unfold arcs
      rw [sum_parts hq (deg G univ)]
      exact sum_le_sum fun C _ => sum_le_sum fun v _ => deg_mono G (subset_univ C) v
    have hc : quality G g Q ≤ ∑ C ∈ Q, (1-g) * (arcs G C C / 2) := by
      refine sum_le_sum fun C _ => ?_
      unfold score
      linarith [mul_le_mul_of_nonneg_left (arcs_cap G C) hg.le]
    simp only [div_eq_mul_inv, ← mul_sum, ← sum_mul] at hc ⊢
    exact hc.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  · obtain ⟨x,hx,hq',he⟩ := budget G g P hg hlt hp hd hn
    have hcap : arcs G univ univ ≤ (2*Δ-1) * ∑ v, x v := by
      rw [mul_sum]
      exact he.trans (sum_le_sum fun v _ => mul_le_mul_of_nonneg_right
        (by linarith [hb v]) (hx.1 v).1)
    linarith [mul_le_mul_of_nonneg_left hcap (show 0 ≤ 1-g by linarith),
      mul_le_mul_of_nonneg_left hq' (show 0 ≤ 2*Δ-1 by linarith)]

end PottsCover
