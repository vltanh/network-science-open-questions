module

public import CliqueSubdivisions.Sampling

@[expose] public section

noncomputable section

namespace CliqueSubdivisions

open Finset
open scoped BigOperators Classical

variable {n : ℕ}

namespace Slice

private abbrev Order (n : ℕ) := Equiv.Perm (Fin n)

/-- Permutations of the unrevealed positions. -/
private def fixers (n k : ℕ) : Finset (Order n) :=
  univ.filter fun σ => ∀ x : Fin n, x.val < k → σ x = x

private theorem mem_fixers {σ : Order n} {k : ℕ} :
    σ ∈ fixers n k ↔ ∀ x : Fin n, x.val < k → σ x = x := by
  simp [fixers]

private theorem fixers_nonempty (n k : ℕ) : (fixers n k).Nonempty :=
  ⟨1, mem_fixers.mpr (fun _ _ => rfl)⟩

/-- Conditional mean given the first k entries of π. -/
private def smooth (k : ℕ) (f : Order n → ℝ) (π : Order n) :=
  𝔼 σ ∈ fixers n k, f (π * σ)

private theorem smooth_mul (f : Order n → ℝ) (π : Order n) {k : ℕ} {σ : Order n}
    (hσ : σ ∈ fixers n k) : smooth k f (π * σ) = smooth k f π := by
  apply expect_equiv (Equiv.mulLeft σ)
  · intro ρ
    rw [mem_fixers, mem_fixers]
    congr! 2 with x hx
    change ρ x = x ↔ σ (ρ x) = x
    exact ⟨fun e => by rw [e, mem_fixers.mp hσ x hx],
      fun e => σ.injective (e.trans (mem_fixers.mp hσ x hx).symm)⟩
  · exact fun ρ _ => congrArg f (mul_assoc π σ ρ)

private theorem smooth_nested (f : Order n → ℝ) (π : Order n) {k l : ℕ} (hkl : k ≤ l) :
    smooth k (smooth l f) π = smooth k f π := by
  unfold smooth
  rw [expect_comm]
  refine Eq.trans ?_ (expect_const (fixers_nonempty n l) _)
  refine expect_congr rfl fun ρ hρ => ?_
  apply expect_equiv (Equiv.mulRight ρ)
  · intro σ
    simp only [mem_fixers]
    congr! 2 with x hx
    change σ x = x ↔ σ (ρ x) = x
    rw [mem_fixers.mp hρ x (hx.trans_le hkl)]
  · exact fun σ _ => congrArg f (mul_assoc π σ ρ)

private theorem smooth_swap (f : Order n → ℝ) (π : Order n) (i : Fin n) {σ : Order n}
    (hσ : σ ∈ fixers n i.val) :
    smooth (i.val+1) f (π * σ) = smooth (i.val+1) f (π * Equiv.swap i (σ i)) := by
  have h : Equiv.swap i (σ i) * σ ∈ fixers n (i.val+1) := by
    refine mem_fixers.mpr fun x hx => ?_
    rw [Equiv.Perm.mul_apply]
    by_cases e : x = i
    · rw [e, Equiv.swap_apply_right]
    · have e' := mem_fixers.mp hσ x (by omega)
      rw [e', Equiv.swap_apply_of_ne_of_ne e ((e'.symm ▸ (σ.injective.ne e)) : x ≠ σ i)]
  rw [← smooth_mul f (π * Equiv.swap i (σ i)) h, ← mul_assoc, mul_assoc π _ (Equiv.swap _ _),
    Equiv.swap_mul_self, mul_one]

private theorem smooth_lip (f : Order n → ℝ) (i : Fin n)
    (h : ∀ π j, f π - f (π * Equiv.swap i j) ≤ 1) (π : Order n) (j : Fin n) :
    smooth (i.val+1) f π - smooth (i.val+1) f (π * Equiv.swap i j) ≤ 1 := by
  unfold smooth
  rw [← expect_sub_distrib]
  refine expect_le (fixers_nonempty _ _) fun ρ hρ => ?_
  have hfix : ρ⁻¹ i = i := by
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, mem_fixers.mp hρ i (Nat.lt_succ_self _)]
  rw [mul_assoc π, Equiv.swap_mul_eq_mul_swap, hfix, ← mul_assoc]
  exact h _ _

private theorem mean_mul (f : Order n → ℝ) (τ : Order n) :
    (𝔼 π, f (π * τ)) = 𝔼 π, f π :=
  Fintype.expect_equiv (Equiv.mulRight τ) _ _ (fun _ => rfl)

/-- Pair an order with the order obtained by a transposition. -/
private theorem exchange (f g d : Order n → ℝ) (τ : Order n) (hτ : τ * τ = 1)
    (hd : ∀ π, 0 ≤ d π) (hf : ∀ π, f π - f (π * τ) ≤ d π)
    (hg : ∀ π, g π - g (π * τ) ≤ 1) :
    (𝔼 π, f π * (g π - g (π * τ))) ≤ 𝔼 π, d π := by
  let h (π : Order n) := f π * (g π - g (π * τ))
  have hp : (𝔼 π, (h π + h (π * τ))) ≤ 𝔼 π, (d π + d (π * τ)) := by
    refine expect_le_expect fun π _ => ?_
    have hf' := hf (π * τ)
    have hg' := hg (π * τ)
    unfold h
    rw [mul_assoc, hτ, mul_one] at hf' hg' ⊢
    rcases le_total (f (π * τ)) (f π) with hs|hs
    · have hprod := mul_le_mul_of_nonneg_left (hg π) (sub_nonneg.mpr hs)
      linarith [hf π, hd (π * τ)]
    · have hprod := mul_le_mul_of_nonneg_left hg' (sub_nonneg.mpr hs)
      linarith [hd π]
  rw [expect_add_distrib, expect_add_distrib, mean_mul h τ, mean_mul d τ] at hp
  change (𝔼 π, h π) ≤ 𝔼 π, d π
  linarith

/-- Correlation with the conditional mean at time k. -/
private def energy (f : Order n → ℝ) (k : ℕ) := 𝔼 π, f π * smooth k f π

private theorem energy_step (f d : Order n → ℝ) (i : Fin n)
    (hd : ∀ π, 0 ≤ d π ∧ d π ≤ 1)
    (hf : ∀ π j, f π - f (π * Equiv.swap i j) ≤ d π) :
    energy f (i.val+1) - energy f i.val ≤ 𝔼 π, d π := by
  let g := smooth (i.val+1) f
  have eq : energy f (i.val+1) - energy f i.val =
      𝔼 π, 𝔼 σ ∈ fixers n i.val, f π * (g π - g (π * σ)) := by
    unfold energy
    rw [← expect_sub_distrib]
    refine expect_congr rfl fun π _ => ?_
    rw [← mul_expect, expect_sub_distrib, expect_const (fixers_nonempty _ _), mul_sub]
    change _ = f π * g π - f π * smooth i.val g π
    rw [smooth_nested f π (Nat.le_succ i.val)]
  rw [eq, expect_comm]
  refine expect_le (fixers_nonempty _ _) fun σ hσ => ?_
  have swap (π : Order n) : g (π * σ) = g (π * Equiv.swap i (σ i)) := smooth_swap f π i hσ
  simp_rw [swap]
  exact exchange f g d _ (Equiv.swap_mul_self i (σ i)) (fun π => (hd π).1)
    (fun π => hf π _) (fun π => smooth_lip f i (fun ρ j => (hf ρ j).trans (hd ρ).2) π _)

private theorem energy_zero (f : Order n → ℝ) : energy f 0 = (𝔼 π, f π)^2 := by
  have h (π : Order n) : smooth 0 f π = 𝔼 σ, f σ := by
    unfold smooth
    have hz : fixers n 0 = univ := by ext; simp [mem_fixers]
    rw [hz]
    exact Fintype.expect_equiv (Equiv.mulLeft π) _ _ (fun _ => rfl)
  unfold energy
  simp_rw [h]
  rw [← expect_mul, sq]

private theorem energy_final (F : Finset (Fin n) → ℝ) (m : ℕ) :
    energy (fun π => F (reveal π m)) m = 𝔼 π, F (reveal π m)^2 := by
  refine expect_congr rfl fun π _ => ?_
  rw [sq]
  apply congrArg (F (reveal π m) * ·)
  refine Eq.trans ?_ (expect_const (fixers_nonempty n m) _)
  refine expect_congr rfl fun σ hσ => congrArg F ?_
  exact image_congr (fun x hx => by
    rw [Equiv.Perm.mul_apply, mem_fixers.mp hσ x (mem_filter.mp hx).2])

private theorem mem_reveal (π : Order n) (m : ℕ) (x : Fin n) :
    π x ∈ reveal π m ↔ x.val < m := by
  simp [reveal]

/-- A transposition preserves every revealed value except possibly the
one at position i, since the value at j can move to i. -/
private theorem erase_subset {m : ℕ} {i : Fin n} (hi : i.val < m) (π : Order n) (j : Fin n) :
    (reveal π m).erase (π i) ⊆ reveal (π * Equiv.swap i j) m := by
  intro y hy
  obtain ⟨hneq, hmem⟩ := mem_erase.mp hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hmem
  refine mem_image.mpr ⟨Equiv.swap i j x, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
  by_cases e : x = j
  · rwa [e, Equiv.swap_apply_right]
  · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hneq (congrArg π h)) e]
    exact (mem_filter.mp hx).2

private theorem erase_last {m : ℕ} {i : Fin n} (hi : i.val < m)
    (k : Fin n) (hk : k.val = m-1) (π : Order n) :
    (reveal π m).erase (π i) = reveal (π * Equiv.swap i k) (m-1) := by
  ext y
  obtain ⟨x,rfl⟩ := π.surjective y
  rw [mem_erase, mem_reveal, Ne, π.injective.eq_iff]
  have he : π x = (π * Equiv.swap i k) (Equiv.swap i k x) := by simp
  conv_rhs => rw [he, mem_reveal]
  rw [Equiv.swap_apply_def]
  split_ifs <;> omega

private theorem mean_uniform (f : Order n → ℝ) :
    (∑ π, uniformOrder π * f π) = 𝔼 π, f π := by
  simp only [uniformOrder, ← mul_sum, expect_eq_sum_div_card, card_univ, div_eq_inv_mul]

private theorem bound_step (F : Finset (Fin n) → ℝ) (m : ℕ)
    (hn : m ≤ n) (hF : Monotone F) (h1 : ∀ S e, F (insert e S) ≤ F S + 1)
    (last : Fin n) (hlast : last.val = m-1) (k : ℕ) (hk : k < m) :
    energy (fun π => F (reveal π m)) (k+1) - energy (fun π => F (reveal π m)) k ≤
      𝔼 π, (F (reveal π m) - F (reveal π (m-1))) := by
  let i : Fin n := ⟨k, hk.trans_le hn⟩
  let d (π : Order n) := F (reveal π m) - F ((reveal π m).erase (π i))
  have hd (π : Order n) : 0 ≤ d π ∧ d π ≤ 1 := by
    refine ⟨sub_nonneg.mpr (hF (Finset.erase_subset _ _)), ?_⟩
    have h := h1 ((reveal π m).erase (π i)) (π i)
    rw [insert_erase ((mem_reveal π m i).mpr hk)] at h
    exact sub_le_iff_le_add'.mpr h
  have hf (π : Order n) (j : Fin n) :
      F (reveal π m) - F (reveal (π * Equiv.swap i j) m) ≤ d π :=
    sub_le_sub_left (hF (erase_subset (i := i) hk π j)) _
  refine (energy_step (fun π => F (reveal π m)) d i hd hf).trans_eq ?_
  have he (π : Order n) := erase_last (i := i) hk last hlast π
  unfold d
  simp_rw [he]
  rw [expect_sub_distrib, expect_sub_distrib,
    mean_mul (fun π => F (reveal π (m-1))) (Equiv.swap i last)]

end Slice

open Slice in
/-- A bound for the variance at step m in terms of the expected increase at that step.
See `lem:slice`. -/
theorem slice_variance (F : Finset (Fin n) → ℝ) (m : ℕ) (hm : 1 ≤ m) (hn : m ≤ n)
    (hF : Monotone F) (h1 : ∀ S e, F (insert e S) ≤ F S + 1) :
    (∑ π : Equiv.Perm (Fin n), uniformOrder π * F (reveal π m) ^ 2) -
      (∑ π : Equiv.Perm (Fin n), uniformOrder π * F (reveal π m)) ^ 2 ≤
    (m : ℝ) * ∑ π : Equiv.Perm (Fin n), uniformOrder π *
      (F (reveal π m) - F (reveal π (m-1))) := by
  let last : Fin n := ⟨m-1, (Nat.sub_lt hm Nat.one_pos).trans_le hn⟩
  rw [mean_uniform, mean_uniform, mean_uniform, ← energy_final F m,
    ← energy_zero (fun π => F (reveal π m)), ← sum_range_sub]
  refine (sum_le_sum (s := range m) (fun k hk =>
    bound_step F m hn hF h1 last rfl k (mem_range.mp hk))).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]

end CliqueSubdivisions
