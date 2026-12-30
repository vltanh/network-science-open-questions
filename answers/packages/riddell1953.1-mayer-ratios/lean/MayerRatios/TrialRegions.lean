module

public import MayerRatios.TrialLattice

@[expose] public section

namespace MayerRatios.Trial

open Finset MeasureTheory
open scoped Classical
noncomputable section

def spacing (w : ℝ) := Real.sqrt 2 / 2 + 10*w

lemma room {L : ℝ} {j : ℕ} (hL : 1 ≤ L) {u : ℝ} (hu : u ∈ Set.Ioc (0:ℝ) 1)
    (h : (j:ℝ) + u ≤ Real.sqrt 2 * L) :
    spacing (u / (100*L)) * j + u / (100*L) ≤ L := by
  have hpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hL' : (1:ℝ) ≤ L := by exact hL
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hs₁ : 1 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hs₂ : Real.sqrt 2 ≤ 2 := by nlinarith
  have hj : (j:ℝ) ≤ 2*L := by
    linarith only [hu.1,h,mul_le_mul_of_nonneg_right hs₂ ((show 0 ≤ L by linarith))]
  have hr : Real.sqrt 2 / 2 * (j:ℝ) + u/2 ≤ L := by
    have hi := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2)
    rw [← mul_assoc,← sq,hs] at hi
    linarith only [hi,mul_le_mul_of_nonneg_right hs₁ hu.1.le]
  have hb : (u / (100*L)) * (10*(j:ℝ)+1) ≤ u/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left
      (show 10*(j:ℝ)+1 ≤ 50*L by linarith only [hL',hj]) hu.1.le]
  unfold spacing
  linarith only [hr,hb]

private lemma axis_lt {i k : ℕ} {x y w : ℝ} (hw : 0 ≤ w) (h : i < k)
    (hx : x ≤ spacing w * i + w) (hy : spacing w * k ≤ y) :
    (Nat.dist i k : ℝ) ≤ 2 * (x-y)^2 := by
  have hgap : (i:ℝ)+1 ≤ k := by exact_mod_cast h
  have hs : Real.sqrt 2 / 2 * ((k:ℝ)-i) ≤ y-x := by
    unfold spacing at hx hy
    linarith only [hx,hy,hw,mul_le_mul_of_nonneg_left hgap hw]
  have he : 2 * (Real.sqrt 2 / 2)^2 = 1 := by
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hi : (0:ℝ) ≤ k-(i:ℝ) := by linarith only [hgap]
  rw [Nat.dist_eq_sub_of_le h.le,Nat.cast_sub h.le]
  calc
    (k:ℝ) - i ≤ ((k:ℝ)-i)^2 := by nlinarith only [hgap]
    _ = 2 * (Real.sqrt 2 / 2 * ((k:ℝ)-i))^2 := by
      rw [mul_pow,← mul_assoc,he,one_mul]
    _ ≤ 2 * (y-x)^2 := by gcongr
    _ = 2 * (x-y)^2 := by ring

/-- The squared separation along an axis dominates half the lattice step count. -/
lemma axis {i k : ℕ} {x y w : ℝ} (hw : 0 ≤ w)
    (hx : spacing w * i ≤ x) (hx' : x ≤ spacing w * i + w)
    (hy : spacing w * k ≤ y) (hy' : y ≤ spacing w * k + w) :
    (Nat.dist i k : ℝ) ≤ 2 * (x-y)^2 := by
  rcases lt_trichotomy i k with h|rfl|h
  · exact axis_lt hw h hx' hy
  · simp only [Nat.dist_self,Nat.cast_zero]
    positivity
  rw [Nat.dist_comm,sub_sq_comm]
  exact axis_lt hw h hy' hx

variable {j : ℕ} {w : ℝ}

def region (w : ℝ) (z : Site j) : Set (Space 3) :=
  Set.Icc (fun l => spacing w * (z l).val) (fun l => spacing w * (z l).val + w)

lemma region_volume (hw : 0 ≤ w) (z : Site j) :
    volume.real (region w z) = w^3 := by
  have h : (fun l => spacing w * (z l).val) ≤ (fun l => spacing w * (z l).val + w) :=
    fun _ => le_add_of_nonneg_right hw
  simp [region,Measure.real,Real.volume_Icc_pi_toReal h]

lemma region_inside (hw : 0 ≤ w) {L : ℝ} (hr : spacing w * j + w ≤ L) (z : Site j) :
    region w z ⊆ Counts.freeCube L := by
  have hs : 0 ≤ spacing w := by unfold spacing; positivity
  intro x hx
  refine ⟨fun l => le_trans ?_ (hx.1 l),fun l => le_trans (hx.2 l) ?_⟩
  · exact mul_nonneg hs (Nat.cast_nonneg _)
  exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.le_of_lt_succ (z l).isLt)) hs) _) hr

lemma region_apart (hw : 0 ≤ w) {z v : Site j} (hne : z ≠ v) (hp : parity z = parity v)
    {x y : Space 3} (hx : x ∈ region w z) (hy : y ∈ region w v) :
    1 ≤ ∑ l, (x l-y l)^2 := by
  have h₀ : (2:ℝ) ≤ ∑ l, (Nat.dist (z l).val (v l).val : ℝ) := by
    exact_mod_cast distance hne hp
  have h₁ := h₀.trans (sum_le_sum (fun l _ => axis hw (hx.1 l) (hx.2 l) (hy.1 l) (hy.2 l)))
  rw [← mul_sum] at h₁
  linarith only [h₁]

end
end MayerRatios.Trial
