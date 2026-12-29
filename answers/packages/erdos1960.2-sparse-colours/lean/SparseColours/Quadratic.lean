module

public import SparseColours.NearCritical

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {n m r R q Γ : ℕ} [NeZero q] {s c C y : ℝ}
open Real (sqrt exp)

open Filter Topology

lemma mean_budget (q : ℕ) [NeZero q] (n : ℕ) {j : ℕ} (h : r ≤ j) :
    meanAt q n r ≤ meanAt q n j := by
  apply avg_le
  intro ω
  refine sum_le_sum fun i _ => ?_
  unfold feasible
  split_ifs <;> first | omega | norm_num

lemma small_increase (hq : 3 ≤ q) :
    ∃ b : ℝ, 0 < b ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      b*δ^2 ≤ 1 ∧ threshold q (b*δ^2) ≤ threshold q 0 + δ/2 := by
  obtain ⟨D,hD,hd⟩ := budget_curve q hq 1
  let t := 1/(2*D+1)
  have ht : 0 < t := by unfold t; positivity
  have he : (2*D+1)*t = 1 := by unfold t; field_simp
  have hl : t ≤ 1 := by nlinarith
  refine ⟨t^2,by positivity,?_⟩
  intro δ hδ hδ'
  rw [← mul_pow]
  have hp : (t*δ)^2 ≤ 1 := pow_le_one₀ (by positivity) ((mul_le_of_le_one_left hδ hl).trans hδ')
  have hh := (hd 0 ((t*δ)^2) le_rfl (sq_nonneg _) (by simpa using hp)).2
  rw [Real.sqrt_sq (by positivity),Real.sqrt_zero,sub_zero] at hh
  exact ⟨hp,by linarith only [hh,congrArg (fun z : ℝ => z*δ) he,mul_nonneg ht.le hδ]⟩

lemma beyond_mean (hq : 3 ≤ q) :
    ∃ b D : ℝ, 0 < b ∧ 1 ≤ D ∧ ∀ n m r : ℕ, ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      (threshold q 0 + δ)*n ≤ m → (r:ℝ) ≤ b*δ^2*n → D ≤ δ*sqrt n →
      2 ≤ n ∧ r ≤ n ∧ meanAt q n r + δ*n/4 ≤ m := by
  obtain ⟨b,hb,h⟩ := small_increase hq
  obtain ⟨D,hD,hd⟩ := uniform_upper hq 1
  refine ⟨b,4*(D+1),hb,by linarith,?_⟩
  intro n m r δ hδ hδ' hm hr hl
  obtain ⟨hs,ht⟩ := h δ hδ hδ'
  have hn : 2 ≤ n := by
    by_contra! hn
    have hh : sqrt n ≤ 1 := Real.sqrt_le_iff.mpr
      ⟨zero_le_one,by rw [one_pow]; exact_mod_cast (show n ≤ 1 by omega)⟩
    linarith only [hD,hl,(mul_le_of_le_one_left (Real.sqrt_nonneg n) hδ').trans hh]
  have hv : r ≤ n := by exact_mod_cast hr.trans (mul_le_of_le_one_left (by positivity) hs)
  refine ⟨hn,hv,?_⟩
  have h₁ : r ≤ budget (b*δ^2) n := Nat.le_floor hr
  have h₂ := (mean_budget q n h₁).trans (hd _ (by positivity) (by simpa) n)
  have h₃ := mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg n)
  rw [mul_assoc δ,← sq,Real.sq_sqrt (by positivity)] at h₃
  linarith only [h₂,h₃,hm,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg n),
    sqrtn_one (show 1 ≤ n by omega)]

lemma late_crossing (hq : 3 ≤ q) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n m r : ℕ, 2 ≤ n → r ≤ n → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      meanAt q n r + δ*n/4 ≤ m →
      1 - failureProb (Fin n) q r m ≤ C * exp (-c*δ^2*n) := by
  obtain ⟨D,d,hD,hd,h⟩ := late_simple q hq 1 1
  refine ⟨D,d/16,hD,by positivity,?_⟩
  have hg {V : Type} [Fintype V] {r : ℕ} (hn : 2 ≤ Fintype.card V)
      (hr : r ≤ Fintype.card V) (m : ℕ) {z : ℝ} (hz : 0 ≤ z)
      (hz' : z ≤ Fintype.card V) (hm : simpleMean V q r (lengthAll V) + z ≤ m) :
      1 - failureProb V q r m ≤ D * exp (-d * z^2 / Fintype.card V) := by
    have := Fintype.card_pos_iff.mp (fresh_pos (V:=V) le_rfl)
    refine le_trans ?_ (h hn r (by simpa) z hz (by simpa))
    unfold failureProb
    rw [← avg_const (A:=Fresh V (lengthAll V)) 1,← avg_sub]
    unfold simpleMean at hm
    apply avg_le
    intro ω
    simp only [avg_const]
    split_ifs <;> linarith
  intro n m r hn hr δ hδ hδ' hm
  rw [mean_full] at hm
  have hg' := hg (V:=Fin n) (by simpa) (r:=r) (by simpa) m
    (z:=δ*n/4) (by positivity) (by
      rw [Fintype.card_fin]
      linarith only [mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) n) hδ',Nat.cast_nonneg (α:=ℝ) n]) hm
  rw [Fintype.card_fin] at hg'
  refine hg'.trans_eq ?_
  have hp : 0 < (n:ℝ) := by positivity
  congr 2
  field_simp
  ring


theorem quadratic_onset (q : ℕ) [NeZero q] (hq : 3 ≤ q) :
    ∃ b C c : ℝ, 0 < b ∧ 0 < C ∧ 0 < c ∧
      ∀ n m r : ℕ, ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      (threshold q 0 + δ) * n ≤ m → (r:ℝ) ≤ b*δ^2*n →
      1 - failureProb (Fin n) q r m ≤ C * Real.exp (-c*δ^2*n) := by
  obtain ⟨b,D,hb,hD,h⟩ := beyond_mean hq
  obtain ⟨C,c,hC,hc,h'⟩ := late_crossing hq
  refine ⟨b,max C (exp (c*D^2)),c,hb,lt_max_of_lt_left hC,hc,?_⟩
  intro n m r δ hδ hδ' hm hr
  rcases le_total D (δ*sqrt n) with he|he
  · obtain ⟨hn,h₁,h₂⟩ := h n m r δ hδ hδ' hm hr he
    exact (h' n m r hn h₁ δ hδ hδ' h₂).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  refine (sub_le_self 1 (failure_bounds (Fin n) q r m).1).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.one_le_exp_iff]
  have hh := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at hh
  linarith only [mul_le_mul_of_nonneg_left hh hc.le]

end SparseColours.Occ
