module

public import OrderedFlags.Uniform

@[expose] public section

namespace OrderedFlags

open Finset

theorem ratio_bound {D t n : ℕ} (hD : 2 ≤ D) (ht : 0 < t)
    (hn : 2 ^ (8 * D) * n * (32 * D * (max 1 (Nat.log 2 (t / D))) ^ 2) ^ (D - 1) ≤
      t ^ D) :
    Counterexample (D + 1) t n := by
  let L := max 1 (Nat.log 2 (t / D))
  let B := 16 * L^2 * D
  have hL : 1 ≤ L := le_max_left _ _
  have hd : 0 < D := by omega
  have hb : D ≤ B := Nat.le_mul_of_pos_left _ (by positivity)
  have hp : 0 < B := hd.trans_le hb
  have transfer {q : ℕ} (hq : t ≤ q * (2 * B)) : 2 ^ (8*D) * n ≤ t * q ^ (D-1) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := D-1) (show 0 < 2*B by omega))
    have he : 32*D*L^2 = 2*B := by unfold B; ring
    change 2 ^ (8*D)*n*(32*D*L^2)^(D-1) ≤ _ at hn
    rw [he,show t ^ D = t * t^(D-1) by
      rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ D)]] at hn
    refine hn.trans ?_
    rw [mul_assoc t,← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _)
  by_cases h : t < 2*B
  · have h' := transfer (q := 1) (by omega)
    rw [one_pow,mul_one] at h'
    have h₁ : 2 ≤ 2^(8*D) := Nat.le_self_pow (by omega) _
    have hn' : n < t := by have := Nat.mul_le_mul_right n h₁; omega
    refine ⟨(⊥ : SimpleGraph (Fin n))ᶜ,?_,SimpleGraph.cliqueFree_of_card_lt (by simpa)⟩
    rw [SimpleGraph.indepSetFree_compl]
    exact SimpleGraph.cliqueFree_bot (by omega)
  let m := Nat.log 2 (t / B)
  have hx : 2 ≤ t / B := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hm : 0 < m := Nat.log_pos (by decide) hx
  have hml : m ≤ L := le_trans (Nat.log_mono_right (Nat.div_le_div_left hb hd)) (le_max_right _ _)
  have h₁ : 2 ^ m * B ≤ t :=
    (Nat.le_div_iff_mul_le hp).mp (Nat.pow_log_le_self 2 (by omega))
  have h₂ : t < 2 ^ m * (2 * B) := by
    have he := (Nat.div_lt_iff_lt_mul hp).mp
      (Nat.lt_pow_succ_log_self (b := 2) (by decide) (t/B))
    rw [pow_succ,mul_assoc] at he
    exact he
  apply uniform_bound hD hm _ (transfer h₂.le)
  calc
    _ ≤ 16 * 2 ^ m * L ^ 2 * D :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hml _))
    _ = 2^m * B := by unfold B; ring
    _ ≤ t := h₁

end OrderedFlags
