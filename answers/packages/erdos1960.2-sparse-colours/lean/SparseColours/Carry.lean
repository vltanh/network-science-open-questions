module

public import SparseColours.MarkedWindow

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V] {q : ℕ} [NeZero q] {r m Γ : ℕ}
open Real (sqrt exp)
variable {h k m : ℕ} {β t T : ℝ}

open Filter Topology

lemma mass_nn (V : Type) [Fintype V] (q : ℕ) [NeZero q] (r : ℕ) (β : ℝ) (m : ℕ) (t : ℝ) :
    0 ≤ massNear V q r β m t := draws_nonneg (fun _ => near_nn _) m 0

lemma carry_edge {u a b : ℝ} (hβ : 0 < β) (ht : t ≤ T) (hu : u ≤ T)
    (hp : 0 ≤ T) (hs : 2*T ≤ β) (hb : 0 ≤ b) (h : (β-t)*a ≤ (β+u)*b) :
    a ≤ exp (4*T/β) * b := by
  have h₀ : 0 ≤ 4*T/β := by positivity
  have h₁ : β+u ≤ (β-t) * exp (4*T/β) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith))
    have h₂ := mul_le_mul_of_nonneg_right (show β/2 ≤ β-t by linarith) h₀
    rw [show β/2 * (4*T/β) = 2*T by field_simp; ring] at h₂
    linarith only [h₂,ht,hu]
  apply le_of_mul_le_mul_left _ (show 0 < β-t by linarith)
  rw [← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right h₁ hb)

lemma carry_move (hq : 3 ≤ q) (r : ℕ) (hn : 2 ≤ Fintype.card V)
    (hβ : 0 < β) (hp : 0 ≤ T) (hs : 2*T ≤ β)
    (hh : h ≤ Γ*Fintype.card V) (hm : m ≤ Γ*Fintype.card V)
    (hd : h+1=m ∨ m+1=h) (ht : t+lip Γ ≤ T) :
    massNear V q r β h t ≤ exp (4*T/β)*massNear V q r β m (t+lip Γ) := by
  refine carry_edge hβ ((le_add_of_nonneg_right (lip_pos Γ).le).trans ht) ht hp hs
    (mass_nn _ _ _ _ _ _) ?_
  rcases hd with rfl|rfl
  · exact (flux_step hq r hn le_rfl hh).1
  · exact (flux_step hq r hn le_rfl hm).2

lemma carry_walk (hq : 3 ≤ q) (r : ℕ) (hn : 2 ≤ Fintype.card V)
    (hβ : 0 < β) (hp : 0 ≤ T) (hs : 2*T ≤ β)
    (hh : h ≤ Γ*Fintype.card V) (hm : m ≤ Γ*Fintype.card V)
    (hd : h+k=m ∨ m+k=h) (ht : t+lip Γ*k ≤ T) :
    massNear V q r β h t ≤ exp (k*(4*T/β))*massNear V q r β m (t+lip Γ*k) := by
  induction k generalizing h t with
  | zero =>
    have he : h=m := by omega
    simp [he]
  | succ k ih =>
    obtain ⟨i,h₀,h₁,h₂⟩ : ∃ i, i ≤ Γ*Fintype.card V ∧
        (h+1=i ∨ i+1=h) ∧ (i+k=m ∨ m+k=i) := by
      rcases hd with he|he
      · exact ⟨h+1,by omega,by omega,by omega⟩
      · exact ⟨h-1,by omega,by omega,by omega⟩
    have ht' : t+lip Γ+lip Γ*k ≤ T := by rw [Nat.cast_succ] at ht; linarith only [ht]
    have ht'' := (le_add_of_nonneg_right
      (mul_nonneg (lip_pos Γ).le (Nat.cast_nonneg k))).trans ht'
    refine (carry_move hq r hn hβ hp hs hh h₀ h₁ ht'').trans ?_
    refine (mul_le_mul_of_nonneg_left (ih h₀ h₂ ht') (Real.exp_pos _).le).trans_eq ?_
    rw [← mul_assoc,← Real.exp_add,Nat.cast_succ]
    congr 2 <;> ring


lemma carry_atom (hq : 3 ≤ q) (r : ℕ) (hn : 2 ≤ Fintype.card V)
    (hβ : 0 < β) (hp : 0 ≤ T) (hs : 2*T ≤ β)
    (hh : h ≤ Γ*Fintype.card V) (hm : m < Γ*Fintype.card V)
    (hl : m < lengthAll V) (ht : t+lip Γ*|(m:ℝ)-h| ≤ T) :
    exp (-(|(m:ℝ)-h| * (4*T/β))) * massNear V q r β h t ≤ atom V q r m := by
  obtain ⟨k,hk,he⟩ : ∃ k : ℕ, (h+k=m ∨ m+k=h) ∧ |(m:ℝ)-h| = k := by
    rcases le_total h m with h'|h'
    · refine ⟨m-h,by omega,?_⟩
      rw [Nat.cast_sub h',abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h'))]
    · refine ⟨h-m,by omega,?_⟩
      rw [Nat.cast_sub h',abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h'))]
  rw [he] at ht ⊢
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  exact (carry_walk hq r hn hβ hp hs hh hm.le hk ht).trans
    (mul_le_mul_of_nonneg_left
      ((draws_le (fun x => near_le x) _ _).trans (risk_bounds q r hn hm hl).2)
      (Real.exp_pos _).le)

end SparseColours.Occ
