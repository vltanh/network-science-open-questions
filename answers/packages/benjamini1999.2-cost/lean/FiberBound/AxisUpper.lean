module

public import FiberBound.AxisPacking
public import FiberBound.Components
public import FiberBound.VInvariant

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Axis

namespace Selection

open MeasureTheory

def difference (A : Finset ℕ) (K : Finset Point) (v : Point) :=
  (2*(A.card:ℝ))*credit A K v - (2*(A.card:ℝ)-1)*induced (adjacent A) K v

lemma difference_bound {A : Finset ℕ} (h₀ : 0 ∈ A) {K : Finset Point} (hK : K.Nonempty) :
    2*(A.card:ℝ) - (2*(A.card:ℝ)-1)*(2*(A.card:ℝ)) ≤ meanCell (difference A) K := by
  rw [meanCell,le_div_iff₀ (show (0:ℝ) < K.card by exact_mod_cast card_pos.mpr hK)]
  simp only [difference,sum_sub_distrib,←mul_sum,total_credit,pick]
  linarith [Capacity.score A h₀ K (Virtual.Label.pin K)]

lemma comparison (A : Finset ℕ) (h₀ : 0 ∈ A) (h₁ : A.gcd id = 1)
    (L : ℕ) (hL : 0 < L) (ρ : ℝ) (hr : ∀ T, packing A T → covered A T L ≤ ρ) :
    ∀ b ∈ lawScores (adjacent A) frame,
      2*(A.card:ℝ)*(1-ρ) ≤ (2*(A.card:ℝ)-1)*(2*(A.card:ℝ)-b) := by
  rintro _ ⟨Ω,m,μ,C,hμ,hc,ho,ht,rfl⟩
  have he := (axisGraph A h₀ h₁).1.1
  let _ : Countable Words := Virtual.Tree.countable
  have hs : stable μ C := by
    intro x
    rw [← frame_shift]
    exact ht _
  have hro : readable C := ho
  have hshift : ∀ x K v, difference A (K.map (shift x).toEmbedding) (shift x v) =
      difference A K v := by
    intro x K v
    rw [difference,shifted_credit h₀,←frame_shift,induced_map _ (he.move_iff _)]
    rfl
  have hb : ∀ K v, v ∈ K → ‖difference A K v‖ ≤
      ‖2*(A.card:ℝ)‖*1 + ‖2*(A.card:ℝ)-1‖*(jumps A).card := by
    intro K v _
    unfold difference
    apply (norm_sub_le _ _).trans
    rw [norm_mul _ (credit A K v),norm_mul _ (induced (adjacent A) K v)]
    exact add_le_add (mul_le_mul_of_nonneg_left (credit_norm _ _ _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (he.bound _ _) (norm_nonneg _))
  have heq := average_fiber hc hro hs (difference A) hshift _ hb
  rw [Fintype.sum_unique,Fintype.sum_unique] at heq
  have hm : 2*(A.card:ℝ) - (2*(A.card:ℝ)-1)*(2*(A.card:ℝ)) ≤
      ∫ ω, difference A (C ω (1,())) (1,()) ∂μ := by
    rw [heq]
    have hs' := integral_mono (integrable_const (μ := μ) _)
      (hro.int _ (meanCell (difference A)) _ fun ω =>
        mean_bounded _ _ hb ((hc ω).card_pos (1,())))
      (fun ω => difference_bound h₀ (show (C ω (1,())).Nonempty from ⟨_,(hc ω).1 _⟩))
    simpa using hs'
  have hi := hro.int (μ := μ) (1,()) (fun K => credit A K (1,())) 1
    (fun _ => credit_norm _ _ _)
  have hj := hro.int (μ := μ) (1,()) (fun K => induced (adjacent A) K (1,())) _
    (fun _ => he.bound _ _)
  unfold difference at hm
  rw [integral_sub (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul] at hm
  have hh : frame 1 = (1,()) := by simp [frame]
  rw [hh]
  have hconv := mul_le_mul_of_nonneg_left (mean_bound h₀ hc hro hs L hL ρ hr)
    (by positivity : (0:ℝ) ≤ 2*A.card)
  linarith

end Selection

/-- Companion Proposition 22 `prop:packingUpper`.
An interval packing bound controls every invariant finite-cluster law. -/
theorem packingUpper (A : Finset ℕ) (h₀ : 0 ∈ A) (h₁ : A.gcd id = 1)
    (L : ℕ) (hL : 0 < L) (ρ : ℝ) (hr : ∀ T, packing A T → covered A T L ≤ ρ) :
    ∀ b ∈ bondScores (adjacent A) frame (jumps A),
      2*(A.card:ℝ)*(1-ρ) ≤ (2*(A.card:ℝ)-1)*(2*(A.card:ℝ)-b) := by
  let _ : Countable Words := Virtual.Tree.countable
  intro b hb
  obtain ⟨z,hz,hb'⟩ := (completion _ _ _ (axisGraph A h₀ h₁).1.1).2 b hb
  have h : (1:ℝ) ≤ A.card := by exact_mod_cast card_pos.mpr (show A.Nonempty from ⟨0,h₀⟩)
  exact (Selection.comparison A h₀ h₁ L hL ρ hr z hz).trans
    (mul_le_mul_of_nonneg_left (by linarith) (by linarith))

end Axis

end FiberBound
