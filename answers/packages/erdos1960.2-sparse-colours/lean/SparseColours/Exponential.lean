module

public import SparseColours.Uniform

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ



open SparseColours.Occ.Frame

theorem exponential_occupation (Γ : ℕ) :
    ∃ t : ℝ, 0 < t ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r L : ℕ, L ≤ Γ * Fintype.card V →
      avg (fun ω : Fin L → Pair V => Real.exp (t * total (activity q r) 0 ω)) ≤ 2 := by
  let A := 2*(Γ:ℝ)+1
  have ha : 1 ≤ A := by unfold A; simp
  have ht := parameter_pos (zero_le_one.trans ha)
  refine ⟨parameter A,ht,?_⟩
  intro V _ hn q _ hq r L hL
  have hn' : (2:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hp : (0:ℝ) < Fintype.card V := by linarith
  have h : ((L+1:ℕ):ℝ) * (2 / Fintype.card V) ≤ A := by
    have hl : (L:ℝ) ≤ Γ * (Fintype.card V:ℝ) := by exact_mod_cast hL
    rw [Nat.cast_succ,← mul_div_assoc, div_le_iff₀ hp]
    unfold A
    linarith only [hn',hl]
  let p : Frame V := ⟨hn,q,hq,L+1,A,parameter A,ha,h,ht.le⟩
  exact (p.exponential r (Nat.lt_succ_self L)).trans (p.Q_le rfl)

lemma second {I : Type} [Fintype I] {t : ℝ} (ht : 0 < t) {f : I → ℝ}
    (hf : ∀ ω, 0 ≤ f ω) (hm : avg (fun ω => Real.exp (t * f ω)) ≤ 2) :
    avg (fun ω => f ω ^ 2) ≤ 4/t^2 := by
  have h (ω : I) : t^2 * f ω ^ 2 ≤ 2 * Real.exp (t * f ω) := by
    have h' := Real.pow_div_factorial_le_exp _ (mul_nonneg ht.le (hf ω)) 2
    norm_num [Nat.factorial,mul_pow] at h'
    linarith only [h']
  have hh := avg_le h
  rw [mul_avg,mul_avg] at hh
  rw [le_div_iff₀ (by positivity)]
  linarith only [hh,hm]

theorem capped_variance (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r L : ℕ, L ≤ Γ * Fintype.card V →
      variance (fun ω : Fin L → Pair V => total (feasible q r) 0 ω) ≤ C * L := by
  obtain ⟨t,ht,he⟩ := exponential_occupation Γ
  refine ⟨4/t^2,by positivity,?_⟩
  intro V _ hn q _ hq r L hL
  cases L with
  | zero => simp [variance,total,history]
  | succ L =>
    have hh := second ht (f:=fun ω : Fin L → Pair V => total (activity q r) 0 ω)
      (fun _ => sum_nonneg fun _ _ => activity_nonneg _ _ _) (he hn q hq r L (by omega))
    rw [Nat.cast_succ,mul_comm _ ((L:ℝ)+1)]
    exact (hit_variance q hn r L 0).trans (mul_le_mul_of_nonneg_left hh (by positivity))

end SparseColours.Occ
