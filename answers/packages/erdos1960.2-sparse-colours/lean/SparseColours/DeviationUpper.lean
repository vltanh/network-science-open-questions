module

public import SparseColours.DeviationFamily
public import SparseColours.TransferMean

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Deviation

open SparseColours.Occ
open Real (exp)

variable {V : Type} [Fintype V] {n m u q k d : ℕ}

variable [NeZero q]

def HasSurplus (q : ℕ) [NeZero q] : Prop :=
  ∀ {V : Type} [Fintype V] (x : Graph V), (x.map key).Nodup →
    ∃ F : Finset (Finset V), (∀ S ∈ F, S.Nonempty) ∧
      (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
      opt q x = ∑ S ∈ F, opt q (insideSet S x) ∧
      ∀ S ∈ F, 1 ≤ opt q (insideSet S x) ∧
        S.card + q * opt q (insideSet S x) ≤ (insideSet S x).card + slack q

private lemma finite_upper (hq : 3 ≤ q) (hs : HasSurplus q) (hu : 0 < u)
    (hn : 2 ≤ Fintype.card V) (hm : 8*m ≤ Fintype.card V) (hL : m ≤ lengthAll V) :
    failureProb V q (u-1) m * gain q (Fintype.card V) u ^ u ≤ penalty 1 * exp (100*u) := by
  have := Fintype.card_pos_iff.mp (fresh_pos hL)
  rw [failure_formula q _ hL, survivesAt, ← avg_const (A:=Fresh V m) 1, ← avg_sub,← avg_mul]
  have h := fresh_avg hn (Γ:=1) (L:=m) (by omega) hL
    (f:=fun w => familyWeight u (lastGraph 0 w)) (fun _ => family_nn _ _)
  refine le_trans (le_trans (avg_le ?_) h) ?_
  · intro w
    let x := lastGraph 0 w.val
    change (1-feasible q (u-1) x) * _ ≤ familyWeight u x
    unfold feasible
    split
    · rw [sub_self,zero_mul]
      exact family_nn _ _
    · next ha =>
        rw [sub_zero,one_mul]
        obtain ⟨F,h₁,h₂,ht,he⟩ := hs x ((last_distinct _).mpr w.property)
        exact family_large hn hq hu x ⟨h₁,h₂⟩ (ht ▸ (show u ≤ opt q x by omega)) he
  · rw [last_avg (familyWeight u)]
    exact mul_le_mul_of_nonneg_left (family_draws hn hm _) (Real.exp_pos _).le

private lemma absorb (hu : 0 < u) : penalty 1 * exp (100*u) ≤ exp 108 ^ u := by
  rw [penalty, ← Real.exp_add,← Real.exp_natCast_mul,Real.exp_le_exp]
  push_cast
  linarith only [show (1:ℝ) ≤ u by exact_mod_cast hu]

lemma upper (q : ℕ) [NeZero q] (hq : 3 ≤ q) (hs : HasSurplus q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ u m : ℕ, 1 ≤ u → u ≤ n → 8*m ≤ n →
      failureProb (Fin n) q (u-1) m ≤ (C * earlyRate q n u)^u := by
  refine ⟨exp 108 * (4*(q:ℝ))^q, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 4] with n hn
  intro u m hu _ hm
  have hl : m ≤ lengthAll (Fin n) := by
    rw [lengthAll,Fintype.card_fin]
    have := many_edges (Γ:=1) (n:=n) (by omega)
    omega
  have h := finite_upper hq hs hu (by simp;omega) (by simpa) hl
  rw [Fintype.card_fin] at h
  have hp := rate_pos q (by omega : 0 < n) hu
  rw [gain,one_div,inv_pow,← div_eq_mul_inv] at h
  rw [mul_assoc,mul_pow]
  exact (div_le_iff₀ (by positivity)).mp (h.trans (absorb hu))

end SparseColours.Deviation
