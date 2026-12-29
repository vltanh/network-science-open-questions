module

public import FiberBound.Twists

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Layer

open Incidence
open scoped BigOperators

variable {Q : Type}

variable [Fintype Q]

def chance (J L : Finset Q) (i : Q) : ℝ :=
  𝔼 σ ∈ eligible J L, oneIf (i ∈ chosen J σ \ L)

lemma chance_equal {J L : Finset Q} {i j : Q} (hi : i ∉ L) (hj : j ∉ L) :
    chance J L i = chance J L j := by
  let a : Equiv.Perm Q := Equiv.swap i j
  have he : chosen L a = L := by
    ext k
    rw [mem_chosen]
    by_cases h : k = i
    · simp [a,h,hi,hj]
    by_cases h' : k = j
    · simp [a,h',hi,hj]
    simp [a,Equiv.swap_apply_of_ne_of_ne h h']
  refine expect_equiv (Equiv.mulLeft a) (fun σ => ?_) fun σ _ => ?_
  · simpa only [he,Equiv.coe_mulLeft] using (eligible_move J L a σ).symm
  · have heq : j ∈ chosen J (a*σ) ↔ i ∈ chosen J σ := by
      simpa only [show a i = j by simp [a]] using chosen_mul J a σ i
    simp only [Equiv.coe_mulLeft,mem_sdiff,heq,hi,hj]

lemma chance_sum {J L : Finset Q} (hl : L.card ≤ J.card) :
    ∑ i ∈ univ \ L, chance J L i ≤ J.card := by
  unfold chance
  rw [← expect_sum_comm]
  refine expect_le (eligible_nonempty hl) fun σ _ => ?_
  rw [sum_oneIf]
  have hs : ((univ \ L).filter fun i => i ∈ chosen J σ \ L) ⊆ chosen J σ :=
    fun i hi => (mem_sdiff.mp (mem_filter.mp hi).2).1
  exact_mod_cast (card_le_card hs).trans_eq (card_chosen J σ)

lemma chance_bound {J L : Finset Q} (hl : L.card ≤ J.card)
    (hq : J.card < Fintype.card Q) (i : Q) :
    chance J L i ≤ J.card / (Fintype.card Q - (J.card:ℝ)) := by
  have hp : 0 < Fintype.card Q - (J.card:ℝ) :=
    sub_pos.mpr (by exact_mod_cast hq)
  by_cases hi : i ∈ L
  · have hz : chance J L i = 0 := expect_eq_zero fun _ _ => no (by simp [hi])
    rw [hz]; positivity
  have he := chance_sum hl
  rw [sum_congr (g := fun _ => chance J L i) rfl
    (fun j hj => chance_equal (mem_sdiff.mp hj).2 hi),sum_const,nsmul_eq_mul,card_univ_sdiff,
    Nat.cast_sub (hl.trans hq.le)] at he
  have hnn : 0 ≤ chance J L i := expect_nonneg fun _ _ => oneIf_nonneg _
  rw [le_div_iff₀ hp,mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left (Nat.cast_le.mpr hl) _) hnn) he

def extra (J L Z : Finset Q) (σ : Equiv.Perm Q) : ℝ :=
  (Z ∩ (chosen J σ \ L)).card

omit [Fintype Q] in
lemma extra_nonneg (J L Z : Finset Q) (σ : Equiv.Perm Q) : 0 ≤ extra J L Z σ := by
  unfold extra; positivity

omit [Fintype Q] in
lemma extra_large {J L Z : Finset Q} {σ : Equiv.Perm Q}
    (h : ¬ Z ∩ chosen J σ ⊆ L) : 1 ≤ extra J L Z σ := by
  unfold extra
  rw [← inter_sdiff_assoc]
  exact_mod_cast card_pos.mpr (sdiff_nonempty.mpr h)

def error (J : Finset Q) := (J.card:ℝ)^2 / (Fintype.card Q - (J.card:ℝ))

lemma extra_mean {J L Z : Finset Q} (hl : L.card ≤ J.card) (hz : Z.card ≤ J.card)
    (hq : J.card < Fintype.card Q) :
    (𝔼 σ ∈ eligible J L, extra J L Z σ) ≤ error J := by
  have he (σ : Equiv.Perm Q) : extra J L Z σ = ∑ i ∈ Z, oneIf (i ∈ chosen J σ \ L) := by
    rw [sum_oneIf]
    unfold extra
    congr 2
  simp_rw [he]
  rw [expect_sum_comm]
  refine (sum_le_sum fun i _ => chance_bound hl hq i).trans ?_
  rw [sum_const,nsmul_eq_mul,error,sq,mul_div_assoc]
  have hp : 0 < Fintype.card Q - (J.card:ℝ) :=
    sub_pos.mpr (by exact_mod_cast hq)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hz) (by positivity)

lemma extra_trials {J L : Finset Q} (hl : L.card ≤ J.card)
    (Z : Equiv.Perm Q → Finset Q) (hz : ∀ σ, (Z σ).card ≤ J.card)
    (hq : J.card < Fintype.card Q) :
    trials J L (fun σ τ => extra J L (Z σ) τ) ≤ error J :=
  expect_le (eligible_nonempty hl) fun σ _ => extra_mean hl (hz σ) hq

lemma extra_reverse {J L : Finset Q} (hl : L.card ≤ J.card)
    (Z : Equiv.Perm Q → Finset Q) (hz : ∀ σ, (Z σ).card ≤ J.card)
    (hq : J.card < Fintype.card Q) :
    trials J L (fun σ τ => extra J L (Z τ) σ) ≤ error J := by
  unfold trials
  rw [expect_comm]
  exact extra_trials hl Z hz hq

end Layer

end FiberBound
