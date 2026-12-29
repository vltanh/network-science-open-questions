module

public import PottsCover.Partition

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PottsCover

variable {V : Type}

variable (G : SimpleGraph V) (C : Finset V) (x : V → ℝ)

lemma arcs_cap : arcs G C C ≤ C.card * (C.card - (1:ℝ)) := by
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro v hv
  have hs : C.filter (G.Adj v) ⊆ C \ {v} := by
    intro u hu
    obtain ⟨hm, he⟩ := mem_filter.mp hu
    exact mem_sdiff.mpr ⟨hm, fun h => he.ne (mem_singleton.mp h).symm⟩
  rw [deg_nat]
  have h := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hs)
  simpa only [card_diff (singleton_subset_iff.mpr hv), card_singleton, Nat.cast_one] using h

lemma charge_block (hx : Covers G x) :
    arcs G C C ≤ 2 * ∑ v ∈ C, deg G C v * x v := by
  have h : arcs G C C ≤ ∑ v ∈ C, ∑ u ∈ C,
      (edge G v u * x v + edge G u v * x u) := by
    apply sum_le_sum
    intro v _
    apply sum_le_sum
    intro u _
    rw [edge_symm G u v]
    by_cases e : G.Adj v u
    · simpa only [edge, ite_eq_left e, one_mul] using hx.2 v u e
    simp [edge, e]
  have hs : (∑ v ∈ C, ∑ u ∈ C, edge G u v * x u) = ∑ v ∈ C, deg G C v * x v := by
    rw [sum_comm]
    simp only [deg, sum_mul]
  simp only [sum_add_distrib] at h
  rw [hs] at h
  rw [two_mul]
  simpa only [deg, sum_mul] using h

/-- A fractional cover pays for all internal edges of every comparison partition. See `lem:charge`. -/
theorem charge {V : Type} [Fintype V] (G : SimpleGraph V) (g : ℝ)
    (Q : Finset (Finset V)) (x : V → ℝ) (hg : 0 ≤ g) (hlt : g ≤ 1)
    (hq : IsPartition Q) (hx : Covers G x) :
    quality G g Q ≤ (1-g) * ∑ v, deg G univ v * x v := by
  rw [sum_parts hq, quality, mul_sum]
  apply sum_le_sum
  intro C _
  have ha := mul_le_mul_of_nonneg_left (arcs_cap G C) hg
  have hb := mul_le_mul_of_nonneg_left (charge_block G C x hx) (sub_nonneg.mpr hlt)
  have hc : (∑ v ∈ C, deg G C v * x v) ≤ ∑ v ∈ C, deg G univ v * x v :=
    sum_le_sum fun v _ => mul_le_mul_of_nonneg_right
      (deg_mono G (subset_univ C) v) (hx.1 v).1
  unfold score
  linarith [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hlt)]

/-- The cover bound implies a maximum degree comparison. See `cor:degree`. -/
theorem comparison {V : Type} [Fintype V] (G : SimpleGraph V) (g Δ : ℝ)
    (P Q : Finset (Finset V)) (hg : 0 ≤ g) (hlt : g ≤ 1)
    (hq : IsPartition Q) (hc : CostBound G g P) (hΔ : 0 ≤ Δ)
    (hb : ∀ v, deg G univ v ≤ Δ) :
    quality G g Q ≤ 2 * Δ * quality G g P := by
  obtain ⟨x,hx,h⟩ := hc
  refine le_trans (charge G g Q x hg hlt hq hx) ?_
  have hu : (∑ v, deg G univ v * x v) ≤ Δ * (∑ v, x v) := by
    rw [mul_sum]
    exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hb v) (hx.1 v).1
  linarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hlt),
    mul_le_mul_of_nonneg_left h hΔ]

end PottsCover
