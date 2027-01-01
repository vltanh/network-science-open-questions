module

public import ReceiverTest.GraphMargins
public import ReceiverTest.Entropy

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Margins

private lemma multiplier {z u r : ℝ} (hz : 0 ≤ z) (hu : 0 ≤ u)
    (hr : 0 ≤ r) (h : |u-z| ≤ 4*r*z) :
    ∃ H, 0 ≤ H ∧ u = z*H ∧ |H-1| ≤ 4*r := by
  rcases hz.eq_or_lt with he|he
  · rw [← he,mul_zero,sub_zero,abs_of_nonneg hu] at h
    exact ⟨1,zero_le_one,by linarith,by simp [hr]⟩
  refine ⟨u/z,div_nonneg hu hz,(mul_div_cancel₀ _ he.ne').symm,?_⟩
  rw [div_sub_one he.ne',abs_div,abs_of_pos he]
  exact (div_le_iff₀ he).mpr h

private lemma factor_square {a r : ℝ} (hr : 0 ≤ r) (h : 12*r ≤ 1)
    (ha : |a-1| ≤ 4*r) : (a-1)^2 ≤ 4/3*r := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at h₁
  nlinarith [mul_le_mul_of_nonneg_right h hr]

private lemma small_arc {z u r : ℝ} (hr : 0 ≤ r) (h : 12*r ≤ 1) (hz : z ≤ r)
    (hu : |u-z| ≤ 4*r*z) : u ≤ 4/3*r := by
  nlinarith [(abs_le.mp hu).2, mul_le_mul_of_nonneg_right hz hr]

def cost (z u r : ℝ) := u*Real.log z-z+(4/3*r)*z+(8/3*r)*u

lemma singleton_fit {z w U V r : ℝ} (hr : 0 ≤ r) (ht : 12*r ≤ 1)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hz' : z ≤ r) (hw' : w ≤ r) (hU : |U-z| ≤ 4*r*z) (hV : |V-w| ≤ 4*r*w)
    (x y a : ℝ) :
    U*x + V*y - Real.log (1+Real.exp x+Real.exp y+Real.exp a*Real.exp x*Real.exp y)
      ≤ cost z U r + cost w V r := by
  obtain ⟨H,h₁,rfl,h₂⟩ := multiplier hz hu hr hU
  obtain ⟨K,h₃,rfl,h₄⟩ := multiplier hw hv hr hV
  have hs : z*H + w*K ≤ 8/3*r :=
    by linarith [small_arc hr ht hz' hU,small_arc hr ht hw' hV]
  have hs' : z*H + w*K ≤ 1/2 := by linarith
  have h := entropy z w H K 0 (Real.exp x) (Real.exp y) (Real.exp a)
    hz hw h₁ h₃ le_rfl hs' (by simp) (by simp) (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _)
  simp only [zero_mul,add_zero,Real.log_exp,penalty] at h
  have hc : (z*H+w*K)^3 ≤ (z*H+w*K)^2/2 :=
    by nlinarith [mul_le_mul_of_nonneg_left hs' (sq_nonneg (z*H+w*K))]
  have hd : (z*H+w*K)^2 ≤ 8/3*r*(z*H+w*K) :=
    by rw [sq]; exact mul_le_mul_of_nonneg_right hs (add_nonneg hu hv)
  unfold cost
  linarith only [h, hc, hd, mul_le_mul_of_nonneg_left (factor_square hr ht h₂) hz,
    mul_le_mul_of_nonneg_left (factor_square hr ht h₄) hw]

variable {n : ℕ}

def allowance (A : Digraph n) (z y : Fin n → Fin n → ℝ) (r : ℝ) (i j : Fin n) :=
  cost (z i j) (y i j) r + (if locked A i j then z i j else 0)

def linear (A : Digraph n) (y : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) (i j : Fin n) :=
  (y i j + both A i j) * (u i + v j)

def logPartition (u v : Fin n → ℝ) (ρ : ℝ) (i j : Fin n) :=
  if i = j then 0 else Real.log (1 + Real.exp (u i+v j) + Real.exp (u j+v i) +
    Real.exp ρ * Real.exp (u i+v j) * Real.exp (u j+v i))

lemma fit_pair (A : Digraph n) (z y : Fin n → Fin n → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (ht : 12*r ≤ 1)
    (hz : ∀ i j, 0 ≤ z i j) (hz' : ∀ i j, z i j ≤ r)
    (hy : ∀ i j, 0 ≤ y i j) (hf : ∀ i j, locked A i j → y i j = 0)
    (hg : ∀ i j, ¬locked A i j → |y i j - z i j| ≤ 4*r*z i j)
    (u v : Fin n → ℝ) (ρ : ℝ) (i j : Fin n) :
    linear A y u v i j + linear A y u v j i + both A i j * ρ - logPartition u v ρ i j ≤
      allowance A z y r i j + allowance A z y r j i := by
  unfold linear allowance logPartition
  by_cases h : locked A i j
  · have h' := (locked_symm A i j).mp h
    rw [ite_eq_left h,ite_eq_left h',hf i j h,hf j i h',both_symm A j i]
    have hc (i j) : 0 ≤ cost (z i j) 0 r + z i j := by
      simp only [cost,zero_mul,mul_zero,add_zero]
      linarith [mul_nonneg hr (hz i j)]
    apply le_trans _ (add_nonneg (hc i j) (hc j i))
    split
    next he => simp [he,both,arc]
    next he =>
      rw [Or.resolve_left h he]
      simp only [zero_add,one_mul]
      rw [sub_nonpos, ← Real.log_exp ((u i+v j)+(u j+v i)+ρ)]
      apply Real.log_le_log (Real.exp_pos _)
      rw [Real.exp_add,Real.exp_add (u i + v j)]
      linarith [Real.exp_pos (u i + v j),Real.exp_pos (u j + v i)]
  · have h' := mt (locked_symm A j i).mp h
    have he : i ≠ j := fun hij => h (Or.inl hij)
    have hb : both A i j = 0 := by
      have hn : both A i j ≠ 1 := fun h₁ => h (Or.inr h₁)
      unfold both at hn ⊢
      rcases bit A i j with h₁|h₁ <;> rcases bit A j i with h₂|h₂ <;> simp [h₁,h₂] at hn ⊢
    rw [ite_eq_right h,ite_eq_right h',ite_eq_right he,both_symm A j i,hb]
    simp only [zero_mul,add_zero]
    exact singleton_fit hr ht (hz i j) (hz j i) (hy i j) (hy j i) (hz' i j) (hz' j i)
      (hg i j h) (hg j i h') _ _ _

end Margins

end ReceiverTest
