module

public import CliqueSubdivisions.MarginalGraph
public import CliqueSubdivisions.Orthants

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions
namespace Bare

open Histogram

private lemma point_loss {X : Type} [Zero X] {p : X → ℝ}
    (hp : HasSum p 1) (hn : ∀ y, 0 ≤ p y) :
    variation (fun y => if y = 0 then 1 else 0) p ≤ 1 - p 0 := by
  let d : X → ℝ := fun y => if y = 0 then 1 else 0
  have hd : HasSum d 1 := hasSum_ite_eq 0 1
  have hc := hd.mul_left (p 0)
  rw [mul_one] at hc
  refine variation_loss hp hd (fun y => by unfold d; split <;> norm_num) (p 0) (hp.sub hc) ?_
  intro y
  refine ⟨?_, le_rfl⟩
  by_cases hy : y = 0
  · simp [d, hy]
  · simpa [d, hy] using hn y

private lemma zero_losses {X : Type} [Zero X] {p q : X → ℝ}
    (hp : HasSum p 1) (hn : ∀ y, 0 ≤ p y)
    (hq : HasSum q 1) (hm : ∀ y, 0 ≤ q y) :
    variation p q ≤ (1 - p 0) + (1 - q 0) := by
  let d : X → ℝ := fun y => if y = 0 then 1 else 0
  have hd : HasSum d 1 := hasSum_ite_eq 0 1
  refine (variation_triangle hp.summable hd.summable hq.summable).trans
    (add_le_add ?_ (point_loss hq hm))
  rw [show variation p d = variation d p by simp only [variation, abs_sub_comm]]
  exact point_loss hp hn

private lemma total_rates (n : ℕ) {z : ℝ} (hz : 0 < z) (hs : z ≤ 1/2) :
    (∑' i, degreeRates n z i) ≤ (n:ℝ) * z^4 * 2 := by
  have hg : HasSum (fun i : ℕ => (1/2:ℝ)^i) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
    norm_num
  refine hasSum_le ?_ (degree_summable n z).hasSum (hg.mul_left _)
  intro i
  have h : degreeRates n z i ≤ (n:ℝ) * z^4 * z^i :=
    exact_bound n hz ⟨i, Nat.lt_succ_self i⟩
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hs _) (by positivity))

/-- Comparison through the empty histogram costs at most the probability of a
core vertex of degree at least four plus a bound on the total Poisson intensity. -/
lemma empty_bound {n : ℕ} {w : EdgeSet n → ℝ} {z : ℝ}
    (hw : ∀ S, 0 ≤ w S) (h₁ : ∑ S, w S = 1) (hz : 0 < z) (hs : z ≤ 1/2) :
    variation (graphMass w) (poissonSequence (degreeRates n z)) ≤
      prob w (hubs 4 1) + (n:ℝ) * z^4 * 2 := by
  have hp := Marginal.graph_sum w
  rw [h₁] at hp
  have hd := degree_nonneg n hz
  have hq := sequence_sum hd (degree_summable n z)
  refine (zero_losses hp (fun _ => prob_nonneg hw _) hq (sequence_nonneg hd)).trans
    (add_le_add ?_ ?_)
  · rw [graphMass, ← prob_not h₁]
    refine prob_mono hw ?_
    intro S h
    by_contra hf
    apply h
    funext i
    change coreCounts S i = 0
    by_contra hi
    obtain ⟨v, hv⟩ := card_pos.mp (Nat.pos_of_ne_zero hi)
    obtain ⟨hc, he⟩ := mem_filter.mp hv
    exact hf (card_pos.mpr ⟨v, mem_filter.mpr ⟨hc, by omega⟩⟩)
  · have he : poissonSequence (degreeRates n z) 0 = Real.exp (-(∑' i, degreeRates n z i)) := by
      rw [poissonSequence]
      split
      · simp
      · rename_i h
        exact (h ⟨0, fun i _ => rfl⟩).elim
    rw [he]
    linarith only [Real.add_one_le_exp (-(∑' i, degreeRates n z i)), total_rates n hz hs]

end Bare
end CliqueSubdivisions
