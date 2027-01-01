module

public import Entrance.ForwardRank

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace Entrance

namespace Forward

variable {n k : ℕ} {T : ℝ}

def lower (T : ℝ) (k : ℕ) (j : Fin k) := j.val * (T/k)

lemma levels_eq (T : ℝ) (k : ℕ) (j : Fin k) : levels T k j = lower T k j + T/k := by
  rw [levels,lower,add_mul,one_mul]

lemma level_order (hT : 0 < T) {i j : Fin k} (hij : i < j) :
    levels T k i ≤ lower T k j := by
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (show i.val+1 ≤ j.val from hij)

lemma lower_nonneg (hT : 0 < T) (j : Fin k) : 0 ≤ lower T k j := by
  unfold lower
  positivity

lemma levels_le (hT : 0 < T) (j : Fin k) : levels T k j ≤ T := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from Nat.zero_lt_of_lt j.isLt)
  exact (mul_le_mul_of_nonneg_right
    (show (j.val:ℝ)+1 ≤ k by exact_mod_cast j.isLt) (by positivity : 0 ≤ T/k)).trans_eq
      (mul_div_cancel₀ T hk.ne')

lemma step_eq (T : ℝ) (k : ℕ) (m : ℝ → ℝ) (h₀ : m 0 = 0) (j : Fin k) :
    step (fun i => m (levels T k i)) j = m (levels T k j) - m (lower T k j) := by
  rw [step,lower]
  split
  · next h => simp only [levels,Nat.cast_sub h,Nat.cast_one,sub_add_cancel]
  · next h => rw [Nat.eq_zero_of_not_pos h,Nat.cast_zero,zero_mul,h₀]

private lemma first_interval (T : ℝ) (hk : 0 < k) (P : ℝ → Prop)
    (h₀ : ¬ P 0) (h₁ : P T) :
    ∃ j : Fin k, ¬ P (lower T k j) ∧ P (levels T k j) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hp : P (k*(T/k)) := by rw [mul_div_cancel₀ _ hk'.ne']; exact h₁
  have he : ∃ l : ℕ, P (l*(T/k)) := ⟨k,hp⟩
  have hl : 0 < Nat.find he := (Nat.find_pos he).mpr (by simpa using h₀)
  have hu : Nat.find he ≤ k := Nat.find_min' he hp
  let j : Fin k := ⟨Nat.find he-1, by omega⟩
  refine ⟨j,Nat.find_min he (show j.val < Nat.find he by unfold j; simp; omega),?_⟩
  have hj : (j.val:ℝ)+1 = Nat.find he := by
    change ((Nat.find he-1:ℕ):ℝ)+1 = _
    rw [Nat.cast_sub hl,Nat.cast_one,sub_add_cancel]
  rw [levels,hj]
  exact Nat.find_spec he

lemma inBin_exists (hk : 0 < k) {a : ℝ} (ha : 0 < a) (haT : a ≤ T) :
    ∃ j : Fin k, inBin T k j a := by
  obtain ⟨j,h₁,h₂⟩ := first_interval T hk (fun x => a ≤ x) (not_le.mpr ha) haT
  exact ⟨j,lt_of_not_ge h₁,h₂⟩

lemma level_exists (hk : 0 < k) {s : ℝ} (hs : 0 ≤ s) (hsT : s < T) :
    ∃ j : Fin k, lower T k j ≤ s ∧ s < levels T k j := by
  obtain ⟨j,h₁,h₂⟩ := first_interval T hk (fun x => s < x) (not_lt.mpr hs) hsT
  exact ⟨j,le_of_not_gt h₁,h₂⟩

lemma inBin_unique (hT : 0 < T) {i j : Fin k} {a : ℝ}
    (hi : inBin T k i a) (hj : inBin T k j a) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact ((not_le.mpr hj.1) (hi.2.trans (level_order hT h))).elim
  · exact h
  exact ((not_le.mpr hi.1) (hj.2.trans (level_order hT h))).elim

def entry (z a : Fin n → ℝ) (T : ℝ) (k : ℕ) (j : Fin k) (i : Fin n) :=
  if inBin T k j (a i) then z i else 0

def binValue (z a : Fin n → ℝ) (T : ℝ) (k : ℕ) (j : Fin k) :=
  ∑ i, entry z a T k j i

lemma sample_work (z a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hT : 0 < T) (k : ℕ) :
    sample T k (work z a) = sorted (binValue z a T k) := by
  have h₀ : work z a 0 = 0 := by
    simp [work,marked,not_le.mpr (ha _)]
  unfold sample
  congr 1
  funext j
  rw [step_eq _ _ _ h₀,work,work,marked,marked,sum_filter,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hle : lower T k j ≤ levels T k j := by
    rw [levels_eq]
    exact le_add_of_nonneg_right (by positivity)
  unfold lower at hle ⊢
  by_cases h : a i ≤ j.val * (T/k)
  · simp [h,h.trans hle,entry,inBin,not_lt.mpr h]
  simp [h,entry,inBin,lt_of_not_ge h]

end Forward

end Entrance
