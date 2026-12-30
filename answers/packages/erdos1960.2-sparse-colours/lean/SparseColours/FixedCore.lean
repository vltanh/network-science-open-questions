module

public import SparseColours.FixedCoreMarks

/-! Deterministic comparison of the failure indicator with the witness count. -/

@[expose] public section
open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Fixed

variable {q u a n m : ℕ} [NeZero q]

/-- A failed sample contains a witness on its core. -/
theorem extract_witness (hq : 3 ≤ q) (hu : 1 ≤ u) (ω : Fresh (Fin n) m) (hx : u ≤ opt q (edgeBag ω)) :
    ∃ a k : ℕ, k ≤ 2*a ∧ ∃ w : Fresh (Fin n) (k+a), witness q u k (edgeBag w) := by
  let S := core q (edgeBag ω)
  let t := (insideSet S (edgeBag ω)).card
  have hp : 0 < S.card := core_nonempty hu hx
  have hd : 3*S.card ≤ 2*t := core_dense hq _
  have hl : S.card < t := by omega
  have he : t = S.card+(t-S.card) := (Nat.add_sub_of_le hl.le).symm
  obtain ⟨w,hw⟩ := core_word ω he
  refine ⟨t-S.card,S.card,by omega,w,?_⟩
  rw [hw]
  exact core_witness hq hx

private lemma count_error {c b : ℝ} (hc : 0 ≤ c) (hb : 1 ≤ b)
    (hu : c ≤ (2*(a:ℝ)+1)*b) : |c - 1| + 1 ≤ (2*(a:ℝ)+3)*b := by
  have h := abs_sub c (1:ℝ)
  rw [abs_of_nonneg hc,abs_one] at h
  linarith

/-- At minimum excess the entire core is the unique mark. For larger excess
the number of marks is bounded by a polynomial in the core size. -/
theorem deterministic (hq : 3 ≤ q) (hu : 1 ≤ u)
    (hmin : ∀ (t k : ℕ) (w : Fresh (Fin n) t), witness q u k (edgeBag w) → k+a ≤ t)
    (ω : Fresh (Fin n) m) :
    let x := edgeBag ω
    let S := core q x
    |copies q u a ω - (1 - feasible q (u-1) x)| + exceptional q u a x ≤
      if 0 < S.card ∧ S.card + (a+1) ≤ (insideSet S x).card
      then (2*(a:ℝ)+3) * (S.card:ℝ)^(6*a) else 0 := by
  intro x S
  by_cases hf : u ≤ opt q x
  · have hp : 0 < S.card := core_nonempty hu hf
    have h₀ : ¬ opt q x ≤ u-1 := by omega
    obtain ⟨w,hw⟩ := core_word (q:=q) ω rfl
    have h := core_witness hq hf
    have h₁ : S.card+a ≤ (insideSet S x).card :=
      hmin _ _ w (by rw [hw]; exact h)
    rcases h₁.eq_or_lt with he|he
    · have ha : coreExcess q x = a := by
        change (insideSet S x).card-S.card = a
        omega
      have hl : ¬ S.card+(a+1) ≤ (insideSet S x).card := by omega
      simp [copies_one hq hf he.symm,feasible,h₀,exceptional,ha,hl]
    · have ha : coreExcess q x ≠ a := by
        change (insideSet S x).card-S.card ≠ a
        omega
      have hl : S.card+(a+1) ≤ (insideSet S x).card := by omega
      rw [feasible,ite_eq_right h₀,sub_zero,exceptional,ite_eq_left ⟨hf,ha⟩,
        ite_eq_left ⟨hp,hl⟩]
      obtain ⟨h₁,h₂⟩ := copies_bounds u a hp
      exact count_error h₁ (one_le_pow₀ (by exact_mod_cast hp)) h₂
  · have hl : opt q x ≤ u-1 := by omega
    rw [copies_zero a (lt_of_not_ge hf),feasible,ite_eq_left hl,exceptional,
      ite_eq_right (fun h => hf h.1)]
    split <;> simp only [sub_self,abs_zero,add_zero] <;> positivity

end SparseColours.Fixed
