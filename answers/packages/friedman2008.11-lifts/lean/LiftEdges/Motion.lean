module

public import LiftEdges.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace LiftEdges

/-- Pass a coordinate bound to the full unit sphere of a leading subspace. See `lem:span`. -/
theorem span {V : Type} (j : ℕ) (u : Fin j → V → ℝ) (c : Fin j → ℝ) (h : ℝ)
    (hu : ∀ i v, u i v ^ 2 ≤ h) (hc : en c = 1) (v : V) :
    (combine u c v)^2 ≤ j * h := by
  have hs : (∑ i, (u i v)^2) ≤ ↑j * h := by
    simpa using sum_le_sum (s := univ) (fun i _ => hu i v)
  unfold en at hc
  unfold combine
  apply (sum_mul_sq_le_sq_mul_sq univ c (fun i => u i v)).trans
  rw [hc, one_mul]
  exact hs

private theorem change {V : Type} [Fintype V] (A B : V → V → ℝ) (x : V → ℝ) (m : ℝ)
    (hx : ∀ i, (x i)^2 ≤ m) :
    pair A x x - pair B x x ≤ size A B * m := by
  unfold pair size
  rw [← sum_sub_distrib, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_sub_distrib, sum_mul]
  refine sum_le_sum fun k _ => ?_
  have hv : |x i * x k| ≤ m := by
    rw [abs_le]
    constructor <;> nlinarith only [hx i, hx k, sq_nonneg (x i - x k), sq_nonneg (x i + x k)]
  calc
    _ = (A i k - B i k) * (x i * x k) := by ring
    _ ≤ _ := (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hv (abs_nonneg _))

private theorem oneSide {V : Type} [Fintype V] (A B : V → V → ℝ) (j : ℕ) (a b h : ℝ)
    (ha : edge A j a h) (hb : edge B j b h) : a-b ≤ size A B * (j*h) := by
  obtain ⟨u,hn,hu,hl⟩ := ha.1
  obtain ⟨c,hc,hr⟩ := hb.2 u hn
  exact (sub_le_sub (hl c hc) hr).trans
    (change A B (combine u c) _ (span j u c h hu hc))

/-- Estimate extreme eigenvalue shifts from localized matrix changes. See `thm:motion`. -/
theorem motion {V : Type} [Fintype V] (A B : V → V → ℝ) (j : ℕ) (a b h : ℝ)
    (ha : edge A j a h) (hb : edge B j b h) :
    |a-b| ≤ size A B * (j*h) := by
  refine abs_sub_le_iff.mpr ⟨oneSide A B j a b h ha hb, ?_⟩
  have h0 : size B A = size A B := by
    unfold size
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => abs_sub_comm _ _
  rw [← h0]
  exact oneSide B A j b a h hb ha

end LiftEdges
