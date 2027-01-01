module

public import ReceiverTest.ColumnTaylor
public import ReceiverTest.ColumnBlocks

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace ColumnCenter

open Matching

variable {n : ℕ}

def columnValue (x : Fin n → ℝ) (b : ℝ) (j : Fin n) (w : Draws n) :=
  extendedRem (∑ i, x i) (mixed x b j univ univ w)

def absentValue (x : Fin n → ℝ) (b : ℝ) (i j : Fin n) (w : Draws n) :=
  extendedRem (∑ i, x i) (mixed x b j univ (univ.erase i) w-center x b i j)

def jumpFactor (C : ℝ) := 256*(1+24*budget C)*rateFactor C
def diagonalFactor (C : ℝ) := 11520*budget C

lemma budget_pos (C : ℝ) : 0 < budget C := by unfold budget; positivity

lemma supports_value (x : Fin n → ℝ) (b : ℝ) (j : Fin n) :
    supports (footprint j univ) (columnValue x b j) :=
  fun _ _ h => congrArg (extendedRem _) (supports_mixed j x b univ univ _ _ h)

lemma supports_absent (x : Fin n → ℝ) (b : ℝ) (i j : Fin n) :
    supports (footprint j (univ.erase i)) (absentValue x b i j) := by
  intro u v h
  unfold absentValue
  rw [supports_mixed j x b univ (univ.erase i) u v h]

lemma mixed_full_eq (x : Fin n → ℝ) (b : ℝ) (j : Fin n) (s : Finset (Fin n)) (i : Fin n)
    (w : Draws n) :
    mixed x b j s univ w = mixed x b j s (univ.erase i) w + summand x b j s i w :=
  (sum_erase_add _ (fun k => summand x b j s k w) (mem_univ i)).symm

namespace Control

variable {x : Fin n → ℝ} {b C r : ℝ} (h : Control x b C r)

include h

lemma mixed_square (j : Fin n) (s : Finset (Fin n)) :
    MeanBound (experiment x b)
      (fun w => extendedRem (∑ i, x i) (mixed x b j s univ w) ^ 2)
      (diagonalFactor C / r^2) := by
  have hr := h.rpos
  have hm := ((h.mixed_exp j s univ).moment hr 6).scale (16/(∑ i, x i)^4) (by positivity)
  refine (hm.relax ?_).dominate (fun _ => sq_nonneg _) ?_
  swap
  · intro w
    have hp := pow_le_pow_left₀ (abs_nonneg _)
      (remainder_bound h.dpos (mixed x b j s univ w)) 2
    rw [sq_abs] at hp
    exact hp.trans_eq (by ring)
  · rw [← h.total]
    unfold diagonalFactor
    norm_num [Nat.factorial]
    field_simp
    linarith

lemma jump_square (i j : Fin n) :
    MeanBound (experiment x b)
      (fun w => (columnValue x b j w - absentValue x b i j w)^2)
      (jumpFactor C*x i/r^4) := by
  let S := mixed x b j univ (univ.erase i)
  let W := fun w => 1 + |S w|^4
  have hr := h.rpos
  have ht : 1 ≤ r^4 := one_le_pow₀ h.hr
  have hw : MeanBound (experiment x b) W ((1+24*budget C)*r^4) := by
    have h₁ := (h.mixed_exp j univ (univ.erase i)).moment hr 4
    have h₂ := (MeanBound.constant (P := experiment x b) 1 zero_le_one).add h₁
    apply h₂.relax
    norm_num [Nat.factorial]
    linarith
  have hs : supports (footprint j (univ.erase i)) W := by
    intro u v he
    unfold W S
    rw [supports_mixed j x b univ (univ.erase i) u v he]
  have hi := hs.indep (supports_signal i j x b) (separate j i _ (notMem_erase _ _)).symm x b
  have hsig : MeanBound (experiment x b) (signal x b i j) (rateFactor C*x i) :=
    ⟨fun w => (Margins.arc_bound _ _ _).1,(h.signal_mean i j).1,
      (h.signal_mean i j).2.trans_le (h.center_bound i j).2.2⟩
  have hm := (hw.multiply hsig hi).scale (256/(∑ i, x i)^4) (by positivity)
  refine (hm.relax ?_).dominate (fun _ => sq_nonneg _) ?_
  swap
  · intro w
    unfold columnValue absentValue
    rw [mixed_full_eq x b j univ i w]
    simp only [summand,mem_univ,ite_true,input]
    exact flip_square h.dpos (h.center_bound i j).1 (h.center_bound i j).2.1 _ _
      (binary x b i j w)
  · rw [← h.total]
    unfold jumpFactor
    exact le_of_eq (by field_simp)

end Control

end ColumnCenter

end ReceiverTest
