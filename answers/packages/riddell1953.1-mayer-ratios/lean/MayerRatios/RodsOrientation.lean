module

public import MayerRatios.RodsConvexDefs
public import MayerRatios.RodsPhaseArea

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open scoped ComplexConjugate

namespace Shift

def prev (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => w j

lemma minor {r i j : ℕ} {w : ℕ → ℝ} (hw : Concave.Weights r w) (h : i < j) :
    0 ≤ prev w j * w i - prev w i * w j := by
  cases j with
  | zero => omega
  | succ j =>
    cases i with
    | zero =>
      simp only [prev,zero_mul,sub_zero]
      exact mul_nonneg (hw.pos j) (hw.pos _)
    | succ i =>
      exact sub_nonneg.mpr ((hw.pair i j (by omega)).trans_eq (mul_comm _ _))

open Phase

lemma expand (s : Finset ℕ) (p w : ℕ → ℝ) (X : ℕ → ℂ) :
    (conj (∑ i ∈ s, (p i : ℂ) * X i) * ∑ i ∈ s, (w i : ℂ) * X i).im =
      ∑ i ∈ s, ∑ j ∈ s, p j * w i * area (X j) (X i) := by
  rw [map_sum,mul_sum,Complex.im_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_mul,Complex.im_sum]
  apply sum_congr rfl
  intro j _
  simp [area,Complex.mul_im]
  ring

end Shift

open Shift Phase

lemma paired {m r i j : ℕ} {w : ℕ → ℝ} {X : ℕ → ℂ}
    (hw : Concave.Weights r w)
    (ho : ∀ i j, i ≤ j → j ≤ m+1 → 0 ≤ area (X j) (X i))
    (hi : i ≤ m+1) (hj : j ≤ m+1) :
    0 ≤ prev w j * w i * area (X j) (X i) + prev w i * w j * area (X i) (X j) := by
  have he : area (X i) (X j) = -area (X j) (X i) := by simp [area,Complex.mul_im]; ring
  rw [he]
  rcases lt_trichotomy i j with h|h|h
  · linarith only [mul_nonneg (minor hw h) (ho i j h.le hj)]
  · subst j; ring_nf; exact le_rfl
  · have hz := ho j i h.le hi
    rw [he] at hz
    linarith only [mul_nonneg (minor hw h) hz]

namespace Shift

variable {m : ℕ} {w : ℕ → ℝ}

def capped (m : ℕ) (w : ℕ → ℝ) (i : ℕ) :=
  if i ≤ m+1 then cumulative w (min i m) else 0

lemma cm (hw : ∀ i, 0 ≤ w i) : Monotone (cumulative w) :=
  fun _ _ hij => sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.succ_le_succ hij)) (fun i _ _ => hw i)

/-- Both terminal coefficients are the full mass. -/
lemma cap_weights (m : ℕ) (hw : ∀ i, 0 ≤ w i) (hc : LogGrid w) :
    Concave.Weights (m+2) (capped m w) := by
  have hn (i : ℕ) : 0 ≤ capped m w i := by
    unfold capped
    split
    · exact sum_nonneg fun j _ => hw j
    exact le_rfl
  refine ⟨hn,fun i hi => ite_eq_right (show ¬ i ≤ m+1 by omega),?_⟩
  intro i j hij
  by_cases hj : j ≤ m
  · by_cases hj' : j = m
    · subst j
      have he : capped m w (m+1) = capped m w m := by simp [capped]
      rw [he]
      apply mul_le_mul_of_nonneg_right _ (hn _)
      rw [capped,capped,ite_eq_left (by omega),ite_eq_left (by omega)]
      exact cm hw (min_le_min (Nat.le_succ i) le_rfl)
    have hh : i+1 ≤ m := by omega
    have hg : j+1 ≤ m := by omega
    simpa only [capped,ite_eq_left (show i ≤ m+1 by omega),ite_eq_left (show j ≤ m+1 by omega),
      ite_eq_left (show i+1 ≤ m+1 by omega),ite_eq_left (show j+1 ≤ m+1 by omega),
      min_eq_left (hij.trans hj),min_eq_left hj,min_eq_left hh,min_eq_left hg]
      using hc i j hij
  rw [show capped m w (j+1) = 0 from ite_eq_right (by omega : ¬ j+1 ≤ m+1),mul_zero]
  exact mul_nonneg (hn _) (hn _)

end Shift

namespace Shift

/-- Summation by parts, with the last endpoint retained. -/
lemma byParts (w : ℕ → ℝ) (X : ℕ → ℂ) (m : ℕ) :
    ∑ i ∈ range (m+1), (w i : ℂ) * X i =
      ∑ i ∈ range m, (cumulative w i : ℂ) * (X i - X (i+1)) +
        (cumulative w m : ℂ) * X m := by
  induction m with
  | zero => simp [cumulative]
  | succ m ih =>
    rw [sum_range_succ _ (m+1),ih,sum_range_succ _ m,
      show cumulative w (m+1) = cumulative w m + w (m+1) by
        rw [cumulative,cumulative,sum_range_succ],Complex.ofReal_add]
    ring

def step (m n : ℕ) (Z : ℕ → ℂ) (i : ℕ) :=
  if i ≤ m then Z (n+1-m-i) - Z (n-m-i) else Z (n+1-m-i)

lemma previous (m n : ℕ) (w : ℕ → ℝ) (Z : ℕ → ℂ) :
    lag m w Z n = ∑ i ∈ range (m+2), (prev (capped m w) i : ℂ) * step m n Z i := by
  rw [sum_range_succ',prev,Complex.ofReal_zero,zero_mul,add_zero,sum_range_succ,
    lag,byParts w (fun i => Z (n-m-i))]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have hl := mem_range.mp hi
    rw [prev,capped,ite_eq_left (by omega),min_eq_left hl.le,step,ite_eq_left (by omega),
      show n+1-m-(i+1) = n-m-i by omega]
  rw [prev,capped,ite_eq_left (by omega),min_self,step,ite_eq_right (by omega),
    show n+1-m-(m+1) = n-m-m by omega]

lemma following (m n : ℕ) (w : ℕ → ℝ) (Z : ℕ → ℂ) :
    lag m w Z (n+1) = ∑ i ∈ range (m+2), (capped m w i : ℂ) * step m n Z i := by
  rw [sum_range_succ,lag,byParts w (fun i => Z (n+1-m-i)),sum_range_succ _ m,
    add_assoc]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have hl := mem_range.mp hi
    rw [capped,ite_eq_left (by omega),min_eq_left hl.le,step,ite_eq_left hl.le,
      show n+1-m-(i+1) = n-m-i by omega]
  simp only [capped,ite_eq_left (show m ≤ m+1 by omega),ite_eq_left le_rfl,min_self,
    min_eq_right (show m ≤ m+1 by omega),step,ite_eq_right (by omega : ¬ m+1 ≤ m),
    show n+1-m-(m+1) = n-m-m by omega]
  ring

end Shift

/-- Adjacent translates of cumulative probabilities preserve orientation of increments. -/
lemma orientedSteps {m n : ℕ} {w : ℕ → ℝ} {Z : ℕ → ℂ} (hw : ∀ i, 0 ≤ w i)
    (hc : LogGrid w) (ho : ∀ i j : ℕ, i ≤ j → j ≤ m+1 →
      0 ≤ area (step m n Z j) (step m n Z i)) :
    0 ≤ area (lag m w Z n) (lag m w Z (n+1)) := by
  rw [previous m n,following m n,area,expand]
  let p := capped m w
  let X := step m n Z
  let t (i j : ℕ) := prev p j * p i * area (X j) (X i)
  let s := range (m+2)
  have hn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (t i j + t j i) := by
    refine sum_nonneg fun i hi => sum_nonneg fun j hj => ?_
    exact paired (m := m) (X := X) (cap_weights m hw hc) ho
      (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj))
  simp only [sum_add_distrib] at hn
  rw [sum_comm (f := fun i j => t j i)] at hn
  exact nonneg_of_mul_nonneg_right (by rw [two_mul]; exact hn) (by norm_num : (0:ℝ)<2)

end
end MayerRatios.Rods
