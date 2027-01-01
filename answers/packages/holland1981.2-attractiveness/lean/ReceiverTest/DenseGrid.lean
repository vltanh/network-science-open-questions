module

public import ReceiverTest.DenseDefs
public import ReceiverTest.Correction

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Dense

open Score

variable {n : ℕ}

lemma abs_sum_fin {a : ℝ} (u : Fin n → ℝ) (h : ∀ i, |u i| ≤ a) : |∑ i, u i| ≤ n*a := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

lemma off_mul (a : ℝ) (g : Grid n) :
    off (fun i j => a*g i j) = a*off g := by simp [off, mul_sum, mul_ite]

lemma off_div (a : ℝ) (g : Grid n) :
    off (fun i j => g i j/a) = off g/a := by simp [off, sum_div, ite_div]

lemma off_const (n : ℕ) (a : ℝ) :
    off (fun (_ _ : Fin n) => a) = n*((n:ℝ)-1)*a := by
  have h := mainDiagonal (fun (_ _ : Fin n) => a)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith

lemma off_bound {a : ℝ} (f : Grid n) (h : ∀ i j, i ≠ j → f i j ≤ a) :
    off f ≤ n*((n:ℝ)-1)*a := by
  rw [← off_const]
  unfold off
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split <;> [exact le_rfl; exact h _ _ (by assumption)]

lemma off_bound' {a : ℝ} (ha : 0 ≤ a) (f : Grid n) (h : ∀ i j, i ≠ j → f i j ≤ a) :
    off f ≤ (n:ℝ)^2*a :=
  (off_bound f h).trans (mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg (α := ℝ) n)]) ha)

lemma abs_off {a : ℝ} (ha : 0 ≤ a) (f : Grid n) (h : ∀ i j, i ≠ j → |f i j| ≤ a) :
    |off f| ≤ (n:ℝ)^2*a := by
  refine le_trans ?_ (off_bound' ha (fun i j => |f i j|) h)
  unfold off
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i _ => ?_)
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun j _ => ?_)
  split <;> simp

lemma off_congr {f g : Grid n} (h : ∀ i j, i ≠ j → f i j = g i j) : off f = off g := by
  unfold off
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split <;> [rfl; exact h _ _ (by assumption)]

lemma sh_sub (w v : Effects n) (i j : Fin n) :
    sh (w-v) i j = sh w i j - sh v i j := by simp [sh]; ring

lemma dot_centered (x : Fin n → ℝ) (b : ℝ) (A : Digraph n) (w : Effects n) :
    dot (centeredArc x b A) w = off (fun i j => centeredArc x b A i j * sh w i j) := by
  rw [dot, mainDiagonal]
  simp [centeredArc]

def corr (R : Grid n) (i j : Fin n) :=
  (R i i + R j j - (∑ k, R k k) / (n-1)) / (n-2)

lemma corr_symm (R : Grid n) (i j : Fin n) : corr R i j = corr R j i := by
  unfold corr
  rw [add_comm (R i i)]

lemma corr_row (hn : 4 ≤ n) (R : Grid n) (i : Fin n) :
    ∑ j, (if i = j then 0 else corr R i j) = R i i := by
  have h : (∑ j, if i = j then 0 else corr R i j) = (∑ j, corr R i j) - corr R i i := by
    have hd : (∑ j, if i = j then corr R i j else 0) = corr R i i := by simp
    rw [← hd, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by split <;> simp
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (0:ℝ) < n-1 := by linarith
  have h₂ : (0:ℝ) < n-2 := by linarith
  rw [h]
  simp only [corr, ← sum_div, sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma corr_bound {B : ℝ} (hB : 0 ≤ B) (hn : 4 ≤ n) (R : Grid n)
    (h : ∀ i, |R i i| ≤ B) (i j : Fin n) : |corr R i j| ≤ 8*B/n := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : (0:ℝ) < n := by linarith
  have h₁ : (0:ℝ) < n-1 := by linarith
  have h₂ : (0:ℝ) < n-2 := by linarith
  have hv : |(∑ k, R k k) / (n-1)| ≤ 2*B := by
    rw [abs_div, abs_of_pos h₁, div_le_iff₀ h₁]
    refine le_trans (abs_sum_fin _ h) ?_
    nlinarith
  rw [corr, abs_div, abs_of_pos h₂, div_le_div_iff₀ h₂ h₀]
  have hu : |R i i + R j j - (∑ k, R k k) / (n-1)| ≤ 4*B := by
    apply le_trans (abs_sub _ _)
    linarith [abs_add_le (R i i) (R j j), h i, h j]
  apply le_trans (mul_le_mul_of_nonneg_right hu h₀.le)
  nlinarith

lemma corr_sh (hn : 4 ≤ n) (R : Grid n) (w : Effects n) :
    off (fun i j => corr R i j * sh w i j) = ∑ i, R i i * sh w i i := by
  have h (v : Fin n → ℝ) :
      off (fun i j => corr R i j * v i) = ∑ i, R i i * v i := by
    unfold off
    refine sum_congr rfl fun i _ => ?_
    simpa [sum_mul, ite_mul] using congrArg (fun x => x*v i) (corr_row hn R i)
  simp only [sh, mul_add, offAdd, sum_add_distrib, h]
  congr 1
  rw [← h, ← reverse (fun i j => corr R i j * w.2 i)]
  exact off_congr fun i j _ => by rw [corr_symm R]

lemma meanFit.corrected {Z R : Grid n} {f : Bool} (hf : meanFit Z R f)
    (hn : 4 ≤ n) {w : Effects n} (hw : admissible f w) :
    dot Z w = off (fun i j => (R i j + corr R i j) * sh w i j) := by
  rw [hf w hw, dot, mainDiagonal]
  simp only [add_mul, offAdd, corr_sh hn]

def arcMatch (Z G : Grid n) (f : Bool) : Prop :=
  ∀ w : Effects n, admissible f w → dot Z w = off (fun i j => G i j * sh w i j)

lemma meanFit.match_corr {Z R : Grid n} {f : Bool} (hf : meanFit Z R f)
    (hn : 4 ≤ n) : arcMatch Z (fun i j => R i j + corr R i j) f :=
  fun _ hw => hf.corrected hn hw

end Dense
end ReceiverTest
