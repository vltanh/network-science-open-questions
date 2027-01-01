module

public import ReceiverTest.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace ReceiverTest

variable {V : Type} [Fintype V]

private theorem rows (N : ℝ) (t s : V → ℝ)
    (ns : ∑ i, s i = 1) (ht : ∀ i, 0 < 1-t i-s i) (hp : 0 < 1 + diagonalCost t s)
    (i : V) : (∑ j, transport N t s i j) = N*t i := by
  let a := s i / (1-t i-s i)
  let f := fun j => t j * s j / (1-t j-s j)
  have total : (∑ j, f j) = diagonalCost t s := rfl
  let g := fun j => (1+a)*s j + f j
  have atI : g i = a := by
    have h := ht i
    unfold g a f
    field_simp
    ring
  have value : (∑ j, if i = j then 0 else g j) + g i = ∑ j, g j := by
    have h : (∑ j, if i = j then g j else 0) = g i := by simp
    conv_lhs => rhs; rw [← h]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by split <;> simp
  have rest : (∑ j, if i = j then 0 else g j) = 1 + diagonalCost t s := by
    rw [atI, show (∑ j, g j) = 1+a+diagonalCost t s by
        simp only [g, sum_add_distrib, ← mul_sum, ns, total, mul_one]] at value
    linarith
  calc
    _ = (N*t i / (1+diagonalCost t s)) * ∑ j, if i = j then 0 else g j := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      by_cases eq : i = j
      · simp [transport,eq]
      simp only [transport, redistribute, ite_eq_right eq, g, a, f]
      ring
    _ = _ := by rw [rest, div_mul_cancel₀ _ hp.ne']

private theorem cost (q : ℝ) (t s : V → ℝ) (hu : q ≤ 1/4)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ q) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ q)
    (nt : ∑ i, t i = 1) : 0 ≤ diagonalCost t s ∧ diagonalCost t s ≤ 2*q := by
  have h (i : V) : 1/2 ≤ 1 - t i - s i := by linarith [(ht i).2,(hs i).2]
  constructor
  · exact sum_nonneg fun i _ => div_nonneg (mul_nonneg (ht i).1 (hs i).1) (by linarith [h i])
  · calc
      _ ≤ ∑ i, t i*(2*q) := by
        refine sum_le_sum fun i _ => ?_
        rw [div_le_iff₀ (by linarith [h i] : 0 < 1 - t i - s i), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (ht i).1
        nlinarith [(hs i).2, mul_le_mul_of_nonneg_left (h i) ((hs i).1.trans (hs i).2)]
      _ = _ := by rw [← sum_mul, nt, one_mul]

/-- A diagonal-free correction of the product law preserves both margins and
changes the off-diagonal entries only by a small relative factor. See `lem:loopless`. -/
theorem loopless {V : Type} [Fintype V] (N q : ℝ) (t s : V → ℝ)
    (hq : 0 ≤ q) (hu : q ≤ 1/4) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ q)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ q) (nt : ∑ i, t i = 1) (ns : ∑ i, s i = 1) :
    (∀ i, transport N t s i i = 0) ∧
    (∀ i, (∑ j, transport N t s i j) = N*t i) ∧
    (∀ j, (∑ i, transport N t s i j) = N*s j) ∧
    (∀ i j, 1 - 2*q ≤ redistribute t s i j ∧ redistribute t s i j ≤ 1 + 4*q) := by
  have low (i : V) : 1/2 ≤ 1-t i-s i := by linarith [(ht i).2,(hs i).2]
  have high (i : V) : 0 < 1-t i-s i := by linarith [low i]
  have cs := cost q t s hu ht hs nt
  have cp : 0 < 1+diagonalCost t s := by linarith [cs.1]
  have symm : diagonalCost s t = diagonalCost t s := by
    exact sum_congr rfl fun i _ => by ring
  refine ⟨fun i => by simp [transport], rows N t s ns high cp, ?_, ?_⟩
  · intro j
    rw [← rows N s t nt (fun i => by linarith [low i]) (by rw [symm]; exact cp) j]
    refine sum_congr rfl fun i _ => ?_
    by_cases he : i = j
    · subst j; simp [transport]
    simp only [transport, redistribute, ite_eq_right he, ite_eq_right (Ne.symm he), symm]
    ring
  · intro i j
    have bound (i : V) (v : ℝ) (hv : 0 ≤ v ∧ v ≤ q) :
        0 ≤ v/(1-t i-s i) ∧ v/(1-t i-s i) ≤ 2*q := by
      refine ⟨div_nonneg hv.1 (high i).le, (div_le_iff₀ (high i)).mpr ?_⟩
      nlinarith [hv.2, mul_le_mul_of_nonneg_left (low i) hq]
    have hi := bound i (s i) (hs i)
    have hj := bound j (t j) (ht j)
    unfold redistribute
    rw [le_div_iff₀ cp, div_le_iff₀ cp]
    have h := mul_nonneg hq cs.1
    constructor <;> linarith [cs.1,cs.2,hi.1,hi.2,hj.1,hj.2]

end ReceiverTest
