module

public import StoppingBasis.Defs

@[expose] public section
open Finset Function Matrix
open scoped Classical
noncomputable section

namespace StoppingBasis


/-- Finite stopping sum with both endpoint terms. See `lem:telescope`. -/
theorem telescope (n N : ℕ) (hn : 0 < n) (s : ℕ → ℚ) :
    ∑ j ∈ range N, weight n (j+1) * ((n:ℚ)^2 * s j - 2 * (j+1:ℚ) * s (j+1)) =
      s 0 - 2^N * (N.factorial : ℚ) / (n:ℚ)^(2*N) * s N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, weight, Nat.succ_sub_one, Nat.factorial_succ,
      Nat.mul_succ, pow_add, pow_succ (2:ℚ)]
    push_cast
    field_simp
    ring

lemma prime_conv {K : Type} [CommRing K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (f g : ℕ → K) :
    conv f g p = f p * g 0 + f 0 * g p := by
  have hp : p.Prime := Fact.out
  rw [conv, sum_range_succ]
  have he : ∑ i ∈ range p, (p.choose i : K) * f i * g (p-i) = f 0 * g p := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr hp.pos)]
    · simp
    intro i hi he
    have h : (p.choose i : K) = 0 :=
      (CharP.cast_eq_zero_iff K p _).mpr (hp.dvd_choose_self he (mem_range.mp hi))
    rw [h, zero_mul, zero_mul]
  rw [he]
  simp [add_comm]

lemma conv_succ {K : Type} [CommRing K] (n : ℕ) (f g : ℕ → K) :
    conv f g (n+1) = conv (fun i => f (i+1)) g n + conv f (fun i => g (i+1)) n := by
  unfold conv
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul,
    Nat.add_sub_add_right, sum_add_distrib, Nat.choose_zero_right, Nat.cast_one,
    one_mul, Nat.sub_zero]
  rw [add_assoc]
  congr 1
  rw [sum_range_succ (fun i => (n.choose (i+1) : K) * f (i+1) * g (n-i)),
    Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul, add_zero, sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [show n-(i+1)+1 = n-i by have := mem_range.mp hi; omega]

/-- The product rule at the prime and the following index. See `lem:probe`. -/
theorem productProbe {K : Type} [CommRing K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (f g : ℕ → K) :
    conv f g p = f p * g 0 + f 0 * g p ∧
    conv f g (p+1) =
      f (p+1) * g 0 + f p * g 1 + f 1 * g p + f 0 * g (p+1) := by
  refine ⟨prime_conv p f g, ?_⟩
  rw [conv_succ, prime_conv p, prime_conv p]
  ring

/-- Prime derivative of the forest factor times a test series. See `lem:forest`. -/
theorem forestProbe {K : Type} [CommRing K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (E U F : ℕ → K) (w : K) (h0 : E 0 = 1) (h1 : E 1 = 1) (he : E p = 1)
    (hu : U 1 = 1) (hv : U (p+1) = w^p)
    (hd : E (p+1) = conv E (fun j => U (j+1)) p)
    (hf : F p = 0) (hg : F (p+1) = w^p * F 1) :
    conv E F (p+1) = (1 + w^p) * (F 0 + F 1) := by
  rw [(productProbe p E F).2, hd, (productProbe p E _).1]
  simp [he, hu, hv, h1, h0, hf, hg]
  ring

/-- Wilson contribution of the low constant at the prime shift. See `lem:jump`. -/
theorem primeJump (p M : ℕ) [Fact p.Prime] (hp : 2 < p) (hm : p ≤ M)
    (a b : ℕ → ZMod p)
    (hb : ∀ m, b m = a m + if p ≤ m then a (m-p) else 0) :
    primeSum p M b = primeSum p M a - a 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2:ℕ) : ZMod p) ≠ 0
    exact fun h => (Nat.not_dvd_of_pos_of_lt (by decide) hp)
      ((ZMod.natCast_eq_zero_iff _ _).mp h)
  unfold primeSum
  simp_rw [hb, mul_add, sum_add_distrib]
  rw [sub_eq_add_neg]
  congr 1
  rw [sum_eq_single_of_mem p (mem_Icc.mpr ⟨by omega,hm⟩)]
  · rw [show (if p ≤ p then a (p-p) else 0) = a 0 by simp, ZMod.wilsons_lemma,
      ZMod.pow_card_sub_one_eq_one h2]
    ring
  intro j _ hj
  by_cases h : p ≤ j
  · have hz : ((j-1).factorial : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_factorial (by omega) (by omega))
    rw [hz, mul_zero, zero_mul]
  · simp [h]

end StoppingBasis
