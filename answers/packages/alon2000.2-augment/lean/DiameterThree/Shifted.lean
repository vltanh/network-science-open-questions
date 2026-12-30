module

public import DiameterThree.Axes
public import Mathlib.Data.ZMod.Basic

@[expose] public section
open Finset Matrix
open scoped Classical
noncomputable section

namespace DiameterThree.Compress

variable {V : Type} [Fintype V]

/-- The shift gives a matrix congruent to the identity modulo two. -/
lemma shifted_abs (A : Kernel V) (h : ∀ i j, ∃ z : ℤ, A i j = z) :
    1 ≤ |(1 + (A+A)).det| := by
  choose C hc using h
  let B : Matrix V V ℤ := Matrix.of C
  have a : (Int.castRingHom ℝ).mapMatrix B = A := by
    ext i j
    rw [RingHom.mapMatrix_apply,Matrix.map_apply]
    exact (hc i j).symm
  have b : (Int.castRingHom (ZMod 2)).mapMatrix (1+(B+B)) = 1 := by
    rw [map_add,map_one,map_add]
    ext i j
    rw [Matrix.add_apply,Matrix.add_apply,← two_mul,show (2 : ZMod 2) = 0 by decide,
      zero_mul,add_zero]
  have hn : (1+(B+B)).det ≠ 0 := by
    intro he
    have u := (Int.castRingHom (ZMod 2)).map_det (1+(B+B))
    rw [he,map_zero,b,det_one] at u
    exact zero_ne_one u
  have hd := (Int.castRingHom ℝ).map_det (1+(B+B))
  rw [map_add,map_one,map_add,a] at hd
  rw [← hd]
  change 1 ≤ |((1+(B+B)).det : ℝ)|
  exact_mod_cast Int.one_le_abs hn

lemma padded_integer (G : SimpleGraph V) (D : ℕ) (i j : V) :
    ∃ z : ℤ, padded G D i j = z := by
  refine ⟨(if G.Adj i j then 1 else 0) + (if i = j then ↑(D-G.degree i : ℕ) else 0),?_⟩
  simp [padded,edge,diagonal_apply]

lemma log_det {A U : Kernel V} {x : V → ℝ} (h : Axes A U x)
    (hi : ∀ i j, ∃ z : ℤ, A i j = z) :
    (∀ i, 1+2*x i ≠ 0) ∧ 0 ≤ ∑ i, Real.log |1 + 2*x i| := by
  have eq : Uᵀ * (1+(A+A)) * U = diagonal (fun i => 1+2*x i) := by
    rw [Matrix.mul_assoc,add_mul,add_mul,Matrix.one_mul,h.eqn,mul_add,mul_add,
      ← Matrix.mul_assoc,h.cols,Matrix.one_mul]
    ext i j
    by_cases a : i = j
    · subst j; simp; ring
    · simp [a]
  have hd : (1 + (A+A)).det = ∏ i, (1+2*x i) := by
    have b := congrArg Matrix.det eq
    rw [det_mul_right_comm,h.cols,Matrix.one_mul,det_diagonal] at b
    exact b
  have bound := shifted_abs A hi
  rw [hd] at bound
  have ne : ∀ i, 1+2*x i ≠ 0 := by
    intro i h0
    rw [prod_eq_zero (mem_univ i) h0,abs_zero] at bound
    linarith
  refine ⟨ne,?_⟩
  rw [← Real.log_prod (fun i _ => abs_ne_zero.mpr (ne i)),← Finset.abs_prod]
  exact Real.log_nonneg bound

end DiameterThree.Compress
