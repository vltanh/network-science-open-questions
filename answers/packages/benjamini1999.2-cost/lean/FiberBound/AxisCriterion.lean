module

public import FiberBound.AxisLower
public import FiberBound.AxisUpper
public import FiberBound.AxisPeriod
public import FiberBound.AxisFinite
public import FiberBound.VInvariant

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Axis

variable {A : Finset ℕ} {b : ℝ}

lemma atSup (h₀ : 0 ∈ A) (h₁ : A.gcd id = 1)
    (hb : IsLUB (bondScores (adjacent A) frame (jumps A)) b)
    (L : ℕ) (hL : 0 < L) (ρ : ℝ) (hr : ∀ T, packing A T → covered A T L ≤ ρ) :
    2*(A.card:ℝ)*(1-ρ) ≤ (2*(A.card:ℝ)-1)*(2*(A.card:ℝ)-b) := by
  have h : (1:ℝ) ≤ A.card := by exact_mod_cast card_pos.mpr (show A.Nonempty from ⟨0,h₀⟩)
  have hh : 0 < 2*(A.card:ℝ)-1 := by linarith
  rw [mul_comm (2*(A.card:ℝ)-1),←div_le_iff₀ hh,le_sub_comm]
  apply hb.2
  intro z hz
  rw [le_sub_comm,div_le_iff₀ hh,mul_comm _ (2*(A.card:ℝ)-1)]
  exact packingUpper A h₀ h₁ L hL ρ hr z hz

lemma atPeriodic (h₀ : 0 ∈ A)
    (hb : IsLUB (Virtual.periodic (adjacent A) frame) b)
    {T : Set ℤ} (hp : packing A T) (P : ℕ) (hP : 0 < P) (ht : repeats T P) :
    2+(2*(A.card:ℝ)-2)*covered A T P ≤ b := by
  apply Rows.to_limit
  intro n hn
  obtain ⟨z,hz,hl⟩ := packingLower A h₀ _ hp P hP ht n hn
  exact hl.trans (hb.1 hz)

lemma misses {T : Set ℤ} {L : ℕ} (h : ¬ ∀ i ∈ range L, hit A T i) :
    covered A T L ≤ ((L:ℝ)-1)/L := by
  push Not at h
  obtain ⟨j,hj,hj'⟩ := h
  have hs : {i ∈ range L | hit A T (i:ℕ)} ⊂ range L :=
    ⟨filter_subset _ _,fun hh => hj' (mem_filter.mp (hh hj)).2⟩
  have hc := card_lt_card hs
  rw [card_range] at hc
  unfold covered
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [le_sub_iff_add_le]
  exact_mod_cast hc

/-- Companion Theorem 17 `thm:tilingCriterion`.
The invariant supremum reaches the finite bound exactly for integer tiles. -/
theorem tilingCriterion (A : Finset ℕ) (h₀ : 0 ∈ A) (h₁ : A.gcd id = 1) :
    ∃ b : ℚ, IsLUB (bondScores (adjacent A) frame (jumps A)) (b:ℝ) ∧
      IsLUB (Virtual.periodic (adjacent A) frame) (b:ℝ) ∧
      IsLUB (finiteScores (adjacent A)) (2*(A.card:ℝ)) ∧
      (b:ℝ) ≤ 2*A.card ∧ ((b:ℝ) = 2*A.card ↔ tiles A) := by
  have ht := (axisGraph A h₀ h₁).1
  obtain ⟨B,hB⟩ := Virtual.windowExists _ _ _ ht
  obtain ⟨b,_,_,_,_,_,hp,_,hb⟩ := Virtual.invariantExact _ _ _ ht B hB
  have hk : (1:ℝ) ≤ A.card := by exact_mod_cast card_pos.mpr (show A.Nonempty from ⟨0,h₀⟩)
  have hu : (b:ℝ) ≤ 2*A.card := by
    have h := atSup h₀ h₁ hb 1 one_pos 1 (by
      intro T _
      unfold covered
      simp
      exact le_trans (card_filter_le _ _) (by simp))
    rw [sub_self,mul_zero] at h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by linarith))
  refine ⟨b,hb,hp,(axisFinite A h₀ h₁).1,hu,?_,?_⟩
  · intro he
    by_contra hn
    let L := 2^(A.sup id)
    have hL : 0 < L := by unfold L; positivity
    have h := atSup h₀ h₁ hb L hL (((L:ℝ)-1)/L) (fun T hp =>
      misses (fun hc => hn ((tilePeriod A).mpr (Cycle.repeat_window hp hc))))
    rw [he,sub_self,mul_zero] at h
    have h' : ((L:ℝ)-1)/L < 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
    exact (mul_pos (by linarith) (sub_pos.mpr h')).not_ge h
  intro ht'
  obtain ⟨T,P,hm,hall,hP,_,hr⟩ := (tilePeriod A).mp ht'
  have hc : covered A T P = 1 := by
    rw [covered,filter_true_of_mem (fun _ _ => hall _),card_range,div_self (by positivity)]
  have h := atPeriodic h₀ hp hm P hP hr
  rw [hc] at h
  exact le_antisymm hu (by linarith)

end Axis

end FiberBound
