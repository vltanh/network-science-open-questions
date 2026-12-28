module

public import CycleExpansion.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CycleExpansion

private theorem geom (x : ℝ) (b : ℕ) (hp : 0 < x) (ht : x < 1) :
    Summable (fun j : ℕ => (j+1:ℝ)^b * x^j) := by
  have hn : ‖x‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hp]
  have hS : Summable (fun j : ℕ => ((j+1:ℕ):ℝ)^b * x^(j+1)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^b * x^n) 1).mpr
      (summable_pow_mul_geometric_of_norm_lt_one b hn)
  refine (hS.mul_right x⁻¹).congr ?_
  intro j
  change ((j+1:ℕ):ℝ)^b * x^(j+1) * x⁻¹ = (j+1:ℝ)^b * x^j
  rw [Nat.cast_add, Nat.cast_one, pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]

private theorem majorize (q s C : ℝ) (b : ℕ) (f : ℕ → ℝ)
    (hs : 0 < s) (hq : 0 < q) (hc : 0 ≤ C)
    (hf : ∀ k : ℕ, |f k| ≤ C*(k+1:ℝ)^b*s^k) (k j : ℕ) :
    ‖f (k+j)/q^(j+1)‖ ≤ ((C/q)*(k+1:ℝ)^b*s^k) * ((j+1:ℝ)^b*(s/q)^j) := by
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hq _)]
  refine le_trans (div_le_div_of_nonneg_right (hf _) (pow_nonneg hq.le _)) ?_
  have hu : (↑(k+j:ℕ)+1:ℝ) ≤ (k+1:ℝ)*(j+1:ℝ) := by
    rw [Nat.cast_add]
    nlinarith [show (0:ℝ) ≤ k*j from by positivity]
  calc
    _ ≤ C*((k+1:ℝ)*(j+1:ℝ))^b*s^(k+j)/q^(j+1) := by gcongr
    _ = _ := by
      rw [mul_pow, pow_add, div_pow, pow_succ]
      ring

/-- Recover a single exponential term by summing the normalized tail. See `thm:first`. -/
theorem firstOrder (q s : ℝ) (b : ℕ) (f : ℕ → ℝ)
    (hs : 0 < s) (hq : s < q) (hf : small s b (step q f)) :
    ∃ c : ℝ, small s b (fun k => f k - q^k*c) := by
  obtain ⟨C,hc,hf⟩ := hf
  have hp : 0 < q := hs.trans hq
  let g (j : ℕ) := (j+1:ℝ)^b * (s/q)^j
  let h (k j : ℕ) := step q f (k+j)/q^(j+1)
  let T (k : ℕ) := ∑' j, h k j
  have hg : Summable g :=
    geom _ _ (div_pos hs hp) (by rwa [div_lt_one hp])
  have hm (k : ℕ) : Summable (fun j => ‖h k j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (majorize q s C b (step q f) hs hp hc hf k)
      (hg.mul_left ((C/q)*(k+1:ℝ)^b*s^k))
  have ht (k : ℕ) : q*T k = step q f k + T (k+1) := by
    change q*(∑' j, h k j) = step q f k + (∑' j, h (k+1) j)
    rw [(hm k).of_norm.tsum_eq_zero_add, mul_add, ← tsum_mul_left]
    congr 1
    · simp [h]
      field_simp
    · refine tsum_congr fun j => ?_
      unfold h
      rw [show k+(j+1) = k+1+j by omega, pow_succ _ (j+1)]
      field_simp
  have hh (k : ℕ) : f k + T k = q^k*(f 0 + T 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ← ih]
      have he := ht k
      unfold step at he
      linarith
  refine ⟨f 0 + T 0, (C/q)*(∑' j, g j), ?_, ?_⟩
  · exact mul_nonneg (by positivity) (tsum_nonneg fun j => by unfold g; positivity)
  intro k
  dsimp only
  rw [← hh k, sub_add_cancel_left, abs_neg, ← Real.norm_eq_abs]
  refine le_trans (norm_tsum_le_tsum_norm (hm k)) ?_
  refine le_trans ((hm k).tsum_le_tsum
    (majorize q s C b (step q f) hs hp hc hf k)
    (hg.mul_left ((C/q)*(k+1:ℝ)^b*s^k))) ?_
  rw [tsum_mul_left]
  exact le_of_eq (by ring)

/-- Compute a discrete primitive in the binomial basis. See `lem:primitive`. -/
theorem primitive (c : ℕ → ℝ) (q u : ℝ) (p k : ℕ) :
    newton (fun i => if i = 0 then u else c (i-1)/q) (p+1) (k+1) -
      newton (fun i => if i = 0 then u else c (i-1)/q) (p+1) k = newton c p k / q := by
  unfold newton
  rw [sum_range_succ', sum_range_succ', div_eq_mul_inv (∑ i ∈ range p, c i * k.choose i), sum_mul]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.choose_zero_right,
    Nat.cast_one, mul_one, add_sub_add_right_eq_sub, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.choose_succ_succ', Nat.cast_add]
  ring

/-- Recover the principal polynomial with the same error scale. See `thm:principal`. -/
theorem principal (q s : ℝ) (b p : ℕ) (f : ℕ → ℝ)
    (hs : 0 < s) (hq : s < q) (hf : small s b ((step q)^[p] f)) :
    ∃ c : ℕ → ℝ, small s b (fun k => f k - q^k*newton c p k) := by
  induction p generalizing f with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    simpa [newton] using hf
  | succ p ih =>
    rw [Function.iterate_succ_apply] at hf
    obtain ⟨c,hc⟩ := ih (step q f) hf
    let a (u : ℝ) (i : ℕ) := if i = 0 then u else c (i-1)/q
    let G (k : ℕ) := f k - q^k * newton (a 0) (p+1) k
    have hp : q ≠ 0 := (hs.trans hq).ne'
    have he : step q G = fun k => step q f k - q^k * newton c p k := by
      funext k
      have h := primitive c q 0 p k
      change newton (a 0) _ _ - newton (a 0) _ _ = _ at h
      unfold step G
      rw [pow_succ, show newton (a 0) (p+1) (k+1) =
        newton c p k/q + newton (a 0) (p+1) k from sub_eq_iff_eq_add.mp h]
      field_simp
      ring
    have hs' : small s b (step q G) := he.symm ▸ hc
    obtain ⟨u,hu⟩ := firstOrder q s b G hs hq hs'
    refine ⟨a u, ?_⟩
    have hx : (fun k => f k - q^k * newton (a u) (p+1) k) =
        (fun k => G k - q^k*u) := by
      funext k
      unfold G newton
      rw [sum_range_succ', sum_range_succ']
      simp [a]
      ring
    rw [hx]
    exact hu

end CycleExpansion
