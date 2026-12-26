module

public import BalancedNets.Meaning
public import BalancedNets.Transition
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-! Count new destinations when each line has an independent uniform target. -/

public section

namespace BalancedNets

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma partition_increment (S : Finset V) (R : ℕ → Finset V) (n k : ℕ)
    (g : Net V) :
    bit (Observed g S R n ∧ (reached g S (n + 1)).card = (R n).card + k) =
      ∑ J ∈ powersetCard k (R n)ᶜ, bit (Observed g S R n ∧
        reached g S (n + 1) \ reached g S n = J) := by
  by_cases ho : Observed g S R n
  · let L := reached g S (n + 1) \ reached g S n
    have he (J : Finset V) : bit (L = J) = if L = J then (1 : ℝ) else 0 := by
      by_cases h : L = J <;> simp [h]
    have hs : L ⊆ (R n)ᶜ := by
      rw [← ho n le_rfl, subset_compl_iff_disjoint_right]
      exact sdiff_disjoint
    have hc : L.card = k ↔ (reached g S (n + 1)).card = (R n).card + k := by
      have h := reached_mono g S (Nat.le_succ n)
      have h' := card_le_card h
      unfold L
      rw [card_sdiff_of_subset h, ← ho n le_rfl]
      rw [Nat.sub_eq_iff_eq_add h', Nat.add_comm k]
    change bit _ = ∑ J ∈ powersetCard k (R n)ᶜ, bit (Observed g S R n ∧ L = J)
    simp only [ho, true_and, he, sum_ite_eq, mem_powersetCard, hs, hc]
    split <;> simp_all
  · simp [ho]

variable [Nonempty V]

private lemma count_kernel (R J : Finset V) (hJ : J ⊆ Rᶜ) (m : ℕ) :
    (∑ K ∈ J.powerset, (-1 : ℝ) ^ K.card * cap (uniform V) (R ∪ (J \ K)) ^ m) =
      ∑ i ∈ range (J.card + 1), (J.card.choose i : ℝ) *
        ((-1 : ℝ) ^ i * (((R.card + (J.card - i) : ℕ) : ℝ) / Fintype.card V) ^ m) := by
  let f (i : ℕ) := (-1 : ℝ) ^ i *
    (((R.card + (J.card - i) : ℕ) : ℝ) / Fintype.card V) ^ m
  have he := sum_powerset_apply_card f (x := J)
  simp only [nsmul_eq_mul] at he
  apply Eq.trans _ he
  apply sum_congr rfl
  intro K hK
  have hd : Disjoint R (J \ K) :=
    (subset_compl_iff_disjoint_left.mp hJ).mono_right sdiff_subset
  rw [uniform_cap, card_union_of_disjoint hd, card_sdiff_of_subset (mem_powerset.mp hK)]

/-- Solomonoff's count transition, with the total number of frontier draws given by
the individual degrees. The equality is joint in the history and the next count. -/
theorem uniform_transition (d : V → ℕ) (S : Finset V) (R : ℕ → Finset V) (n k : ℕ) :
    (∑ g, mass (uniform V) d g *
      bit (Observed g S R n ∧ (reached g S (n + 1)).card = (R n).card + k)) =
      (∑ g, mass (uniform V) d g * bit (Observed g S R n)) *
        ((Fintype.card V - (R n).card).choose k : ℝ) *
        ∑ i ∈ range (k + 1), (k.choose i : ℝ) *
          ((-1 : ℝ) ^ i * ((((R n).card + (k - i) : ℕ) : ℝ) / Fintype.card V) ^
            (∑ x ∈ frontier R n, d x)) := by
  let H := ∑ g, mass (uniform V) d g * bit (Observed g S R n)
  let C := ∑ i ∈ range (k + 1), (k.choose i : ℝ) *
    ((-1 : ℝ) ^ i * ((((R n).card + (k - i) : ℕ) : ℝ) / Fintype.card V) ^
      (∑ x ∈ frontier R n, d x))
  conv => lhs; simp only [partition_increment, mul_sum]
  rw [sum_comm]
  apply Eq.trans (b := ∑ _ ∈ powersetCard k (R n)ᶜ, H * C)
  · apply sum_congr rfl
    intro J hJ
    obtain ⟨hJ, hj⟩ := mem_powersetCard.mp hJ
    rw [frontier_law, count_kernel (R n) J hJ, hj]
  · rw [sum_const, card_powersetCard, card_compl, nsmul_eq_mul]
    unfold H C
    ring

/-- For a common degree, the expectation is the sum of the finite count law against
the reached fraction. -/
theorem constant_fraction (r : ℕ) (S : Finset V) (n : ℕ) :
    fraction (uniform V) S n (fun _ => r) =
      (∑ k ∈ range (Fintype.card V + 1), (k : ℝ) *
        ∑ g, mass (uniform V) (fun _ => r) g * bit ((reached g S n).card = k)) /
      Fintype.card V := by
  have hP : 0 < (Fintype.card (Equiv.Perm V) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have he (σ : Equiv.Perm V) : assign σ (fun _ => r) = fun _ => r := rfl
  rw [fraction_eq]
  simp_rw [he]
  rw [sum_const, card_univ, nsmul_eq_mul, div_mul_eq_div_div, mul_div_cancel_left₀ _ hP.ne']
  congr 1
  simp only [mul_sum]
  rw [sum_comm (s := range _)]
  apply sum_congr rfl
  intro g _
  have hk : (reached g S n).card ∈ range (Fintype.card V + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))
  rw [sum_eq_single_of_mem _ hk]
  · simp [mul_comm]
  · intro i _ hi
    simp [Ne.symm hi]

end BalancedNets
