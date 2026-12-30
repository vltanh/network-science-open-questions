module

public import SparseColours.FixedDefs
public import SparseColours.DeviationUpper

/-! Polynomially weighted bounds for sets with excess above a prescribed level. -/

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Fixed

open Occ Deviation
open Real (exp)

variable {n k m a q : ℕ} {V : Type} [Fintype V]

private def scale (t : ℕ) := (16:ℝ)^t * t.factorial

private lemma scale_pos (t : ℕ) : 0 < scale t := by unfold scale; positivity

private lemma absorb (t k : ℕ) : (k:ℝ)^t ≤ scale t * exp ((k:ℝ)/16) := by
  have h := Real.pow_div_factorial_le_exp ((k:ℝ)/16) (by positivity) t
  rw [div_pow,div_div] at h
  exact (div_le_iff₀ (scale_pos t)).mp h |>.trans_eq (mul_comm _ _)

private lemma charge (hn : 0 < n) (hk : 0 < k) (hkn : k ≤ n)
    (b d j : ℕ) (hj : k+b ≤ j) :
    (k:ℝ)^d * (n:ℝ)^b ≤ scale (d+b) * (price n 1 k * (stepSize n k)⁻¹^j) := by
  have ht := step_pos hn hk
  have h₁ : 1 ≤ (stepSize n k)⁻¹ := one_le_inv₀ ht |>.mpr (step_le hn hkn)
  have h₂ : (stepSize n k) * n ≤ k := by
    rw [stepSize,div_mul_eq_mul_div]
    field_simp
    linarith
  calc
    _ ≤ ((k:ℝ)^d * ((stepSize n k) * n)^b) * ((stepSize n k)⁻¹)^b := by
      rw [mul_assoc,← mul_pow,mul_right_comm,mul_inv_cancel₀ ht.ne',one_mul]
    _ ≤ (k:ℝ)^(d+b) * ((stepSize n k)⁻¹)^b := by rw [pow_add]; gcongr
    _ ≤ scale (d+b) * exp ((k:ℝ)/16) * ((stepSize n k)⁻¹)^b :=
      mul_le_mul_of_nonneg_right (absorb _ _) (by positivity)
    _ = scale (d+b) * (price n 1 k * ((stepSize n k)⁻¹)^(k+b)) := by
      rw [price,Nat.cast_one,one_mul,pow_add,← mul_assoc (exp _ * _),mul_assoc (exp _),
        ← mul_pow,mul_inv_cancel₀ ht.ne',one_pow,mul_one,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ hj) (price_nn _ _ _)) (scale_pos _).le

private lemma set_bound (hn : 0 < Fintype.card V) (b d : ℕ) (S : Finset V)
    (x : Graph V) (hs : 0 < S.card) (he : S.card+b ≤ (insideSet S x).card) :
    (S.card:ℝ)^d * (Fintype.card V:ℝ)^b ≤ scale (d+b) * familyWeight 1 x := by
  have had : admissible ({S} : Finset (Finset V)) := by simp [admissible,card_pos.mp hs]
  have hl := selected_family had 1 x
  rw [prod_singleton,Deviation.tilt,prod_singleton,multiplier] at hl
  exact (charge hn hs S.card_le_univ b d _ he).trans
    (mul_le_mul_of_nonneg_left hl (scale_pos _).le)

/-- A bound on the loss from marking every small witness on a graph
with core excess at least a+1. -/
def largeMarks (q a : ℕ) (x : Graph V) : ℝ :=
  let S := core q x
  if 0 < S.card ∧ S.card+(a+1) ≤ (insideSet S x).card
  then (2*(a:ℝ)+3) * (S.card:ℝ)^(6*a) else 0

private lemma mark_charge (hn : 0 < Fintype.card V) (q a : ℕ) (x : Graph V) :
    largeMarks q a x * (Fintype.card V:ℝ)^(a+1) ≤
      familyWeight 1 x * ((2*(a:ℝ)+3) * scale (6*a+(a+1))) := by
  unfold largeMarks
  dsimp only
  split
  · next h =>
    rw [mul_assoc,mul_comm (familyWeight _ _),mul_assoc]
    exact mul_le_mul_of_nonneg_left (set_bound hn (a+1) (6*a) _ x h.1 h.2) (by positivity)
  · rw [zero_mul]
    exact mul_nonneg (family_nn _ _) (mul_nonneg (by positivity) (scale_pos _).le)

/-- A fixed power of the core size can be absorbed without reducing
the order in the population size. -/
lemma large_marks (q a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n m : ℕ}, 4 ≤ n → 8*m ≤ n →
      avg (fun ω : Fresh (Fin n) m => largeMarks q a (edgeBag ω)) ≤ C/(n:ℝ)^(a+1) := by
  let K := (2*(a:ℝ)+3) * scale (6*a+(a+1))
  have hk : 0 < K := mul_pos (by positivity) (scale_pos _)
  have he : 0 < penalty 1 := Real.exp_pos _
  refine ⟨penalty 1 * exp (100*(↑(1:ℕ):ℝ)) * K,by positivity,?_⟩
  intro n m hn hm
  have hn' : 2 ≤ Fintype.card (Fin n) := by simpa using (show 2 ≤ n by omega)
  have hm' : 8*m ≤ Fintype.card (Fin n) := by simpa
  have hL : m ≤ lengthAll (Fin n) := by
    rw [lengthAll,Fintype.card_fin]
    have := many_edges (Γ:=1) (n:=n) (by omega)
    omega
  have h := fresh_avg hn' (Γ:=1) (L:=m) (by omega) hL
    (f:=fun w => familyWeight 1 (lastGraph 0 w)) (fun _ => family_nn _ _)
  rw [last_avg (familyWeight 1)] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (family_draws hn' hm' 1) he.le)
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)^(a+1)),← avg_mul]
  refine le_trans (avg_le (g:=fun ω => familyWeight 1 (edgeBag ω) * K) ?_) ?_
  · intro ω
    have hw := mark_charge (V:=Fin n) (by omega) q a (edgeBag ω)
    rw [Fintype.card_fin] at hw
    exact hw
  · rw [avg_mul]
    have heq (ω : Fresh (Fin n) m) : lastGraph 0 ω.val = edgeBag ω := by
      rw [last_list,add_zero]; rfl
    simp only [heq] at h'
    refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) h') hk.le
    congr 1
    exact Subsingleton.elim _ _

end SparseColours.Fixed
