module

public import CliqueSubdivisions.BareReadyGraph

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions
namespace Bare

variable {n B : ℕ} {z η : ℝ}

lemma cap_grows {z : ℕ → ℝ} (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop) :
    Tendsto (fun n => cap n (z n)) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/128)).comp hg)

lemma cap_bounds (n : ℕ) (hz : 0 < z) :
    (cap n z:ℝ)^128 ≤ n*z^3 ∧ (n:ℝ)*z^3 < ((cap n z:ℝ)+1)^128 := by
  let r := ((n:ℝ)*z^3)^(1/128:ℝ)
  have hr : 0 ≤ r := by unfold r; positivity
  have he : r^128 = (n:ℝ)*z^3 := by
    simpa only [r, one_div, Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow (x:=(n:ℝ)*z^3) (n:=128) (by positivity) (by decide)
  exact ⟨(pow_le_pow_left₀ (by positivity) (Nat.floor_le hr) 128).trans_eq he,
    he.symm.trans_lt (pow_lt_pow_left₀ (Nat.lt_floor_add_one r) hr (by decide))⟩

private lemma work_bound (hB : 8 ≤ B) : 48 * work B ^ 7 ≤ B^128 := by
  calc
    _ = 48 * 65536^7 * (B+1)^56 := by
      rw [work, mul_pow, ← pow_mul, ← mul_assoc]
    _ ≤ 48 * 65536^7 * (2*B)^56 := by
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 48 * 65536^7 * 2^56 * B^56 := by rw [mul_pow, ← mul_assoc]
    _ ≤ B^72 * B^56 := by
      apply Nat.mul_le_mul_right
      exact (show 48 * 65536^7 * 2^56 ≤ (8:ℕ)^72 by norm_num).trans (Nat.pow_le_pow_left hB _)
    _ = _ := by rw [← pow_add]

private lemma work_ge (B : ℕ) : B ≤ work B ^ 7 := by
  calc
    _ ≤ B+1 := Nat.le_succ B
    _ ≤ (B+1)^8 := Nat.le_self_pow (by decide) _
    _ ≤ work B := Nat.le_mul_of_pos_left _ (by decide)
    _ ≤ work B ^ 7 := Nat.le_self_pow (by decide) _

/-- A typical size and surplus together with a bounded power sum imply
the deterministic routing hypotheses. -/
lemma ready_of_profile {S : EdgeSet n} (hz : Forest.Small z)
    (hg : 1 ≤ (n:ℝ)*z^3) (hB : 8 ≤ cap n z) (hη : η ≤ 1/24)
    (hp : nearProfile (coreSize S) (coreSurplus S) n z η)
    (hq : (graphMoment S:ℝ) ≤ n*z^3/48) :
    ready (cap n z) (work (cap n z)) S := by
  obtain ⟨hs, _, hu, hu'⟩ := Pivot.raw_scales hz hη hp
  obtain ⟨h₁,h₂⟩ := cap_bounds n hz.pos
  have h₃ : (48:ℝ) * (work (cap n z):ℝ)^7 ≤ (cap n z:ℝ)^128 := by
    exact_mod_cast work_bound hB
  have h₄ : (cap n z:ℝ) ≤ (work (cap n z):ℝ)^7 := by exact_mod_cast work_ge _
  have hl : 1250 * ((n:ℝ)*z^3) ≤ coreSize S := by
    linarith only [hs, mul_le_mul_of_nonneg_left hz.small (by positivity : 0 ≤ (n:ℝ)*z^2)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (work (cap n z):ℝ)^7 ≤ coreSurplus S by
      linarith only [h₃, h₁, hu, hg])
  · exact_mod_cast (show (32:ℝ) ≤ coreSize S by linarith only [hl, hg])
  · have hc : (coreCost S:ℝ) ≤ 4 * coreSurplus S + graphMoment S := by
      exact_mod_cast cost_bound S
    exact_mod_cast (show 160*(coreCost S:ℝ) ≤ coreSize S by
      linarith only [hc, hu', hl, hq, hg])
  · have h : (coreSurplus S:ℝ) ≤ supply (host S) 3 + (graphMoment S:ℝ) := by
      exact_mod_cast surplus_bound S
    unfold hubs
    exact_mod_cast (show (cap n z:ℝ) ≤ supply (host S) 3 by
      linarith only [h, hu, hq, h₄, h₃, h₁])
  · intro h
    have he : ((cap n z:ℝ)+1)^128 ≤ graphMoment S := by
      exact_mod_cast hub_moment S (by omega) h
    linarith only [he, h₂, hq, hg]

end Bare
end CliqueSubdivisions
