module

public import CliqueSubdivisions.BareReadyGraph

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions
namespace Bare

open Histogram

variable {n : ℕ} {z : ℝ}

private lemma power_geom (p j : ℕ) :
    ((j:ℝ)+4)^p ≤ (4:ℝ)^p * ((2:ℝ)^p)^j := by
  have h : (j:ℝ)+4 ≤ 4 * 2^j := by
    exact_mod_cast (show j+4 ≤ 4*2^j by have := Nat.lt_two_pow_self (n:=j); omega)
  rw [← pow_mul, mul_comm p j, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h _

private lemma mean_charge (p n : ℕ) (hz : 0 < z) (hs : z ≤ 1/(2*2^p)) :
    (∑ i : Fin n, ((i.val:ℝ)+4)^p * degreeRates n z i.val) ≤
      4^p * n * z^4 * 2 := by
  have hg : HasSum (fun j : ℕ => (1/2:ℝ)^j) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
    norm_num
  have hq : (2:ℝ)^p * z ≤ 1/2 := by
    rw [le_div_iff₀ (by positivity)] at hs
    linarith only [hs]
  calc
    _ ≤ ∑ i : Fin n, 4^p * n * z^4 * (1/2:ℝ)^i.val := by
      refine sum_le_sum fun i _ => ?_
      calc
        _ ≤ 4^p * (2^p)^i.val * ((n:ℝ) * z^4 * z^i.val) :=
          mul_le_mul (power_geom p _) (exact_bound n hz i) (degree_nonneg n hz _) (by positivity)
        _ = 4^p * n * z^4 * (2^p*z)^i.val := by rw [mul_pow (2^p)]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hq _) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun j : ℕ => (1/2:ℝ)^j)]
      exact mul_le_mul_of_nonneg_left
        ((hg.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq hg.tsum_eq)
        (by positivity)

private lemma poisson_markov (p : ℕ) {q : ℝ} (hq : 0 < q) (hn : 0 < n) (hz : 0 < z) (hs : z ≤ 1/(2*2^p))
    (F : Finset (Fin n → ℕ)) (hf : ∀ x ∈ F, (n:ℝ)*z^3/q < powerMoment p x) :
    (∑ x ∈ F, poissonVector (fun i : Fin n => degreeRates n z i.val) x) ≤
      2*q * 4^p * z := by
  let a (i : Fin n) := degreeRates n z i.val
  let t (i : Fin n) := ((i.val:ℝ)+4)^p
  have ha : ∀ i, 0 ≤ a i := fun i => degree_nonneg n hz i.val
  have hm := (vector_moments a t).1
  have hN : (0:ℝ) < n := Nat.cast_pos.mpr hn
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (n:ℝ)*z^3/q)
  calc
    _ ≤ ∑ x ∈ F, poissonVector a x * (∑ i, t i * (x i:ℝ)) := by
      rw [sum_mul]
      refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (vector_nonneg ha _)
      simpa only [powerMoment, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
        Nat.cast_ofNat, t] using (hf x hx).le
    _ ≤ ∑ i, t i * a i := by
      apply le_trans _ hm.tsum_eq.le
      exact hm.summable.sum_le_tsum F fun x _ => mul_nonneg (vector_nonneg ha x)
        (sum_nonneg fun i _ => by unfold t; positivity)
    _ ≤ 4^p * n * z^4 * 2 := mean_charge p n hz hs
    _ = _ := by field_simp

private lemma prefix_set {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : Summable a)
    (F : Finset (Fin n → ℕ)) :
    HasSum (fun y => if truncate n y ∈ F then poissonSequence a y else 0)
      (∑ x ∈ F, poissonVector (fun i : Fin n => a i.val) x) := by
  have h := hasSum_sum (s:=F) fun x _ => sequence_prefix ha hs n x
  apply h.congr_fun
  intro y
  simp

/-- Probability bound for a large core degree moment under a graph law. -/
lemma core_moment_tail (p : ℕ) {q : ℝ} (hq : 0 < q) (hn : 0 < n) (hz : 0 < z) (hs : z ≤ 1/(2*2^p))
    (w : EdgeSet n → ℝ) :
    prob w (fun S => (n:ℝ)*z^3/q < coreMoment p S) ≤
      2*q * 4^p * z + 2 * variation (graphMass w) (poissonSequence (degreeRates n z)) := by
  let obs (S : EdgeSet n) := truncate n (coreCounts S)
  let F := (univ.image obs).filter fun x => (n:ℝ)*z^3/q < powerMoment p x
  have he : (fun S : EdgeSet n => (n:ℝ)*z^3/q < coreMoment p S) =
      (fun S => truncate n (coreCounts S) ∈ F) := by
    funext S
    change _ = (obs S ∈ F)
    have h : obs S ∈ univ.image obs := mem_image_of_mem _ (mem_univ S)
    simp only [F, mem_filter, h, true_and]
    rfl
  have ha := degree_nonneg n hz
  have hm := degree_summable n z
  have hp := Marginal.event_bound w (fun y => truncate n y ∈ F)
    (sequence_sum ha hm).summable ((prefix_set ha hm F).congr_fun
      (fun y => by by_cases h : truncate n y ∈ F <;> simp [h]))
  have hb := poisson_markov p hq hn hz hs F fun _ h => (mem_filter.mp h).2
  rw [he]
  linarith only [(abs_le.mp hp).2, hb]

lemma graph_moment_tail (hn : 0 < n) (hz : 0 < z) (hs : z ≤ 1/(2*2^128))
    (w : EdgeSet n → ℝ) :
    prob w (fun S => (n:ℝ)*z^3/48 < graphMoment S) ≤
      96 * 4^128 * z + 2 * variation (graphMass w) (poissonSequence (degreeRates n z)) := by
  simpa only [coreMoment, graphMoment, powerMoment, degreeMoment, show (2:ℝ)*48 = 96 by norm_num] using
    core_moment_tail 128 (q:=48) (by norm_num) hn hz hs w

end Bare
end CliqueSubdivisions
