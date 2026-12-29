module

public import DyadScores.Partition

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DyadScores

variable {V : Type}

/-- The hollow centering formula gives zero row sums. See `lem:row`. -/
theorem row {V : Type} [Fintype V] (w r : V → ℝ) (x n q : ℝ)
    (hn : 2 < n) (hc : (Fintype.card V : ℝ) = n - 1)
    (hw : ∑ i, w i = x) (hr : ∑ i, r i = (n - 1) * q - x) :
    ∑ i, residual n q x (r i) (w i) = 0 := by
  have h : 0 < n-2 := by linarith
  simp only [residual,div_eq_mul_inv,sum_sub_distrib,←sum_mul,sum_add_distrib,
    sum_const,card_univ,nsmul_eq_mul,hc,hw,hr]
  field_simp
  ring

/-- Diagonal coefficient of the residual operator on edges. See `lem:leverage`. -/
theorem leverage (n : ℝ) (hn : 2 < n) :
    residual n (2/(n-1)) 1 1 1 = (n-3)/(n-1) := by
  have h : 0 < n-2 := by linarith
  have h' : 0 < n-1 := by linarith
  unfold residual
  field_simp
  ring

/-- The two extreme scores separate exactly under a block-size inequality. See `thm:scalar`. -/
theorem scalar (n q a b c : ℝ) (hn : 2 < n) :
    (∃ t, residual n q (b-1) (c-1) 0 < t ∧ t ≤ residual n q (a-1) (a-1) 1) ↔
      2*a < n-2+b+c := by
  have h : 0 < n-2 := by linarith
  constructor
  · rintro ⟨t,hl,hu⟩
    have he := hl.trans_le hu
    unfold residual at he
    field_simp at he
    linarith
  intro hg
  refine ⟨_,?_,le_rfl⟩
  unfold residual
  field_simp
  linarith

/-- Alternating sums of interactions preserve the raw contrast. See `lem:tetrad`. -/
theorem tetrad (n q a b c d x y z w : ℝ) :
    residual n q a c x - residual n q b c y -
    (residual n q a d z - residual n q b d w) = x-y-(z-w) := by
  unfold residual
  simp only [div_eq_mul_inv]
  ring

/-- Three pair sums recover a class weight. See `lem:class`. -/
theorem classValue (a b c ab ac bc : ℝ) (h₁ : ab = a+b) (h₂ : ac = a+c)
    (h₃ : bc = b+c) : a = (ab+ac-bc)/2 := by
  rw [h₁,h₂,h₃]
  ring

end DyadScores
