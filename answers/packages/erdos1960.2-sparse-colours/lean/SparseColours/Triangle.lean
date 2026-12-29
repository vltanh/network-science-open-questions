module

public import SparseColours.OrderSum

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {E : Type} [Fintype E] {F G : Multiset E → ℝ}

/-- Expected sum of F at an earlier time times G at a later or equal time,
both indices in the half-open interval from zero to L. -/
def triangle (F G : Multiset E → ℝ) : ℕ → Multiset E → ℝ
  | 0, _ => 0
  | k+1, x => F x * forward G (k+1) x + avg fun e => triangle F G k (e ::ₘ x)

lemma triangle_nn (hf : ∀ x, 0 ≤ F x) (hg : ∀ x, 0 ≤ G x) (k : ℕ) (x : Multiset E) :
    0 ≤ triangle F G k x := by
  induction k generalizing x with
  | zero => exact le_rfl
  | succ k ih =>
    rw [triangle]
    exact add_nonneg (mul_nonneg (hf x) (forward_nonneg hg _ _)) (avg_nonneg fun e => ih _)

lemma triangle_le (hf : ∀ x, 0 ≤ F x) (hg : ∀ x, 0 ≤ G x) (k : ℕ) (x : Multiset E) :
    triangle F G k x ≤ triangle F G (k+1) x := by
  induction k generalizing x with
  | zero => exact triangle_nn hf hg 1 x
  | succ k ih =>
    conv_lhs => rw [triangle]
    conv_rhs => rw [triangle]
    exact add_le_add (mul_le_mul_of_nonneg_left (forward_mono hg _ (Nat.le_succ _))
      (hf _)) (avg_le fun _ => ih _)

def carry (F G : Multiset E → ℝ) (k : ℕ) (x : Multiset E) :=
  forward G k x * orderSum F x - forward G k x * F x

lemma carry_step (F G : Multiset E → ℝ) (k m : ℕ) :
    draws (carry F G k) (m+1) 0 =
    draws (fun x => (avg fun e => forward G k (e ::ₘ x)) * orderSum F x) m 0 := by
  unfold carry
  rw [draws_sub,orderSum_step,add_sub_cancel_left]

lemma decompose_triangle (F G : Multiset E → ℝ) (k m : ℕ) :
    mass (m+k) (fun x => G x * orderSum F x) =
      mass m (fun x => G x * orderSum F x) +
      draws (triangle F G k) m 0 + draws (carry F G k) m 0 := by
  induction k generalizing m with
  | zero =>
    have hc : carry F G 0 = fun _ => 0 := by funext; simp [carry,forward]
    have ht : triangle F G 0 = fun _ => 0 := by funext; simp [triangle]
    have hz : draws (fun _ : Multiset E => (0:ℝ)) m 0 = 0 := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [draws_succ]
        simpa [avg] using ih
    simp [hc,ht,hz]
  | succ k ih =>
    rw [← Nat.add_assoc,add_right_comm m k,ih,mass_succ,carry_step,draws_succ (triangle F G k)]
    have h (x : Multiset E) : triangle F G (k+1) x + carry F G (k+1) x =
        G x * orderSum F x + (avg fun e => triangle F G k (e ::ₘ x)) +
        (avg fun e => forward G k (e ::ₘ x)) * orderSum F x := by
      rw [triangle,carry,forward_step]
      ring
    conv_rhs => rw [add_assoc,← draws_add]
    simp only [h,draws_add]
    ring

lemma triangle_mass (F G : Multiset E → ℝ) (hf : F 0 = 0) (k : ℕ) :
    triangle F G k 0 = mass k (fun x => G x * orderSum F x) := by
  simpa [mass,draws,carry,hf] using (decompose_triangle F G k 0).symm

end SparseColours.Occ
