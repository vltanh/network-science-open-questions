module

public import NetAccuracy.Likelihood
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The full exploration samples independent destinations. The ticket rule
has the same law on every observed occupied_prefix of counts. -/

public section

namespace NetAccuracy

open Finset
open scoped BigOperators

variable {n m j : ℕ}

private lemma seed_mem (u : Fin m → Fin (n+1)) (j : ℕ) : (0 : Fin (n+1)) ∈ occupied u j := by
  induction j with
  | zero => simp [occupied]
  | succ j ih => rw [occupied]; split <;> simp [ih]

lemma occupied_card (u : Fin m → Fin (n+1)) (j : ℕ) :
    (occupied u j).card = discoveries u j + 1 := by
  have h := card_pos.mpr ⟨_, seed_mem u j⟩
  unfold discoveries
  omega

private lemma occupied_prefix (u : Fin m → Fin (n+1)) (i : Fin m) (v : Fin (n+1))
    (k : ℕ) (hk : k ≤ i.val) :
    occupied (Function.update u i v) k = occupied u k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hm : k < m := by omega
    have hne : (⟨k, hm⟩ : Fin m) ≠ i := ne_of_lt (show k < i.val from hk)
    rw [occupied, occupied, dite_eq_left hm, dite_eq_left hm, ih (by omega),
      Function.update_of_ne hne]

private lemma one_word (u : Fin m → Fin (n+1)) (hj : j < m)
    {H : (ℕ → ℕ) → ℝ} (hH : LocalAt (j+1) H) (v : Fin (n+1)) :
    H (discoveries (Function.update u ⟨j,hj⟩ v)) =
    H (Function.update (discoveries u) (j+1)
      (if v ∈ occupied u j then discoveries u j else discoveries u j + 1)) := by
  apply hH
  intro k hk
  by_cases he : k = j+1
  · subst k
    rw [Function.update_self, discoveries, occupied, dite_eq_left hj, occupied_prefix _ _ _ _ le_rfl,
      Function.update_self]
    split
    · rename_i h
      rw [insert_eq_of_mem h]
      rfl
    · rename_i h
      rw [card_insert_of_notMem h, occupied_card]
      omega
  rw [Function.update_of_ne he]
  unfold discoveries
  rw [occupied_prefix _ _ _ _ (show k ≤ j by omega)]

variable [NeZero n]

private lemma next_law (S : Finset (Fin (n+1))) (k : ℕ) (hk : S.card = k+1)
    (H : ℕ → ℝ) :
    (𝔼 z : Fin (n*(n+1)), H (step (large n) k z.val)) =
    𝔼 v, H (if v ∈ S then k else k+1) := by
  have hb := card_le_univ S
  rw [Fintype.card_fin, hk] at hb
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hp : (n : ℝ) + 1 ≠ 0 := by linarith
  have hg : large n k ≤ n*(n+1) := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.le_succ _)
  have hc : (univ.filter fun v => v ∉ S).card = n-k := by
    rw [show (univ.filter fun v => v ∉ S) = Sᶜ by ext i; simp]
    rw [card_compl, Fintype.card_fin, hk]
    omega
  rw [Fintype.expect_eq_sum_div_card, step_sum _ _ hg,
    Fintype.expect_eq_sum_div_card]
  have he : (univ.filter fun v => v ∈ S) = S := by ext i; simp
  simp only [apply_ite H, sum_ite, sum_const, he, hc, hk, nsmul_eq_mul, large,
    Nat.cast_mul, Nat.cast_sub (show k ≤ n by omega), Nat.cast_add, Nat.cast_one,
    Fintype.card_fin]
  field_simp
  ring

private lemma expose_word (hj : j < m) {H : (ℕ → ℕ) → ℝ} (hH : LocalAt (j+1) H) :
    (𝔼 u : Fin m → Fin (n+1), H (discoveries u)) =
    𝔼 u : Fin m → Fin (n+1), 𝔼 z : Fin (n*(n+1)), H (next (large n) (discoveries u) j z) := by
  rw [resample ⟨j,hj⟩ (fun u : Fin m → Fin (n+1) => H (discoveries u))]
  apply expect_congr rfl
  intro u _
  simp_rw [one_word u hj hH]
  rw [← next_law _ _ (occupied_card u j)
    (fun k => H (Function.update (discoveries u) (j+1) k))]
  rfl

lemma word_prefix (hj : j ≤ m) (H : (ℕ → ℕ) → ℝ) (hH : LocalAt j H) :
    (𝔼 w : Tape n m, H (visits (large n) w)) =
    𝔼 u : Fin m → Fin (n+1), H (discoveries u) := by
  induction j generalizing H with
  | zero =>
    have hz (x : ℕ → ℕ) (hx : x 0 = 0) : H x = H (fun _ => 0) :=
      hH x _ (by intro i hi; rw [show i = 0 by omega, hx])
    simp_rw [hz (visits (large n) _) rfl,
      hz (discoveries _) (by simp [discoveries, occupied]), Fintype.expect_const]
  | succ j ih =>
    rw [one_ticket (large n) hj hH, expose_word hj hH]
    apply ih (by omega) (fun x => 𝔼 z : Fin (n*(n+1)), H (next (large n) x j z))
    intro x y he
    apply expect_congr rfl
    intro u _
    apply hH
    intro k hk
    unfold next
    by_cases h : k = j+1
    · subst k
      rw [Function.update_self, Function.update_self, he j le_rfl]
    rw [Function.update_of_ne h, Function.update_of_ne h, he k (by omega)]

/-- Uniform target words and the coupled tickets give the same exploration mean. -/
theorem word_bridge (d : Fin (n+1) → ℕ) (t : ℕ) :
    mean d t = 𝔼 σ : Equiv.Perm (Fin (n+1)), 𝔼 u : Fin (∑ i, d i) → Fin (n+1),
      (reached (d ∘ σ) (discoveries u) t : ℝ) := by
  apply expect_congr rfl
  intro σ _
  apply word_prefix le_rfl (fun x => (reached (d ∘ σ) x t : ℝ))
  intro x y he
  simp only [Nat.cast_inj]
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [reached, reached, ih, he _ ((budget_le (d ∘ σ) _).trans_eq (Equiv.sum_comp σ d))]

end NetAccuracy
