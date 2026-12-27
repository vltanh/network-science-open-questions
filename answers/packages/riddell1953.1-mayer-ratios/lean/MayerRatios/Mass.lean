module

public import MayerRatios.Edge

/-! Finite lower bounds for the cumulative susceptibility. -/

@[expose] public section

namespace MayerRatios

open Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {f g : ℕ → ℝ} {x : ℝ} {N m : ℕ}

private theorem nonneg_convolution (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    ∀ n, 0 ≤ convolution f g n := by
  intro n
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (hf _) (hg _)

private theorem nonneg_sum (hf : ∀ i, 0 ≤ f i) (hx : 0 ≤ x) :
    0 ≤ sectionSum f x m :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (hf _) (pow_nonneg hx _)

private theorem mono_sum (hf : ∀ i, 0 ≤ f i) (hx : 0 ≤ x) (h : m ≤ N) :
    sectionSum f x m ≤ sectionSum f x N :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right h _))
    (fun _ _ _ => mul_nonneg (hf _) (pow_nonneg hx _))

private theorem section_product (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hx : 0 ≤ x) (m : ℕ) :
    sectionSum (convolution f g) x m ≤ sectionSum f x m * sectionSum g x m := by
  let A : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range (m + 1)).sigma fun n => Finset.range (n + 1)
  let B := Finset.range (m + 1) ×ˢ Finset.range (m + 1)
  let p : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun i => (i.2, i.1 - i.2)
  let V : ℕ × ℕ → ℝ := fun i => f i.1 * x ^ i.1 * (g i.2 * x ^ i.2)
  have hsub : A.image p ⊆ B := by
    intro i hi
    obtain ⟨⟨j, k⟩, h, rfl⟩ := Finset.mem_image.mp hi
    simp only [A, Finset.mem_sigma, Finset.mem_range] at h
    simp only [B, Finset.mem_product, Finset.mem_range, p]
    omega
  have hinj : Set.InjOn p A := by
    rintro ⟨i, j⟩ h₁ ⟨l, r⟩ h₂ hp
    simp only [A, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at h₁ h₂
    simp only [p, Prod.mk.injEq] at hp
    obtain ⟨rfl, h⟩ := hp
    congr 1
    omega
  have hp : ∑ i ∈ A.image p, V i ≤ ∑ i ∈ B, V i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
      mul_nonneg (mul_nonneg (hf _) (pow_nonneg hx _)) (mul_nonneg (hg _) (pow_nonneg hx _)))
  rw [Finset.sum_image hinj, show B = _ ×ˢ _ from rfl, Finset.sum_product] at hp
  unfold sectionSum
  rw [Finset.sum_mul_sum]
  refine le_trans (le_of_eq ?_) hp
  unfold A
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [convolution, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hle : j ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simp only [V, p]
  rw [show x ^ i = x ^ j * x ^ (i - j) by rw [← pow_add, Nat.add_sub_of_le hle]]
  ring

private theorem forward_sum (hf : ∀ i, 0 ≤ f i) (hx : 0 ≤ x) (m : ℕ) :
    sectionSum (forward f) x m ≤ x * sectionSum f x m := by
  unfold sectionSum
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [forward, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, zero_mul, add_zero]
  have h : ∑ i ∈ Finset.range m, f i * x ^ (i + 1) ≤
      ∑ i ∈ Finset.range (m + 1), f i * x ^ (i + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ => mul_nonneg (hf _) (pow_nonneg hx _))
  exact h.trans (le_of_eq (Finset.sum_congr rfl (fun i _ => by rw [pow_succ]; ring)))

private theorem derivative_prefix (hf : ∀ i, 0 ≤ f i) (hx : 0 ≤ x) (hm : N ≤ m) :
    (N + 1 : ℝ) * (sectionSum f x (m + 1) - sectionSum f x N)
      ≤ x * ∑ j ∈ Finset.range (m + 1), (j + 1 : ℝ) * f (j + 1) * x ^ j := by
  unfold sectionSum
  rw [← Finset.sum_Ico_eq_sub _ (show N + 1 ≤ m + 1 + 1 by omega), Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ Finset.Ico (N + 1) (m + 1 + 1), (i : ℝ) * (f i * x ^ i) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := (Finset.mem_Ico.mp hi).1
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (mul_nonneg (hf i) (pow_nonneg hx i))
    _ ≤ ∑ i ∈ Finset.range (m + 1 + 1), (i : ℝ) * (f i * x ^ i) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun _ hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
      · intro i _ _
        exact mul_nonneg (by positivity) (mul_nonneg (hf i) (pow_nonneg hx i))
    _ = _ := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
      exact Finset.sum_congr rfl (fun i _ => by rw [pow_succ]; ring)

private theorem mass_step {a b H : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ i, 0 ≤ f i) (hx : 0 ≤ x) (hm : N ≤ m)
    (branch : ∀ j : ℕ, (j + 1 : ℝ) * f (j + 1) ≤ a * convolution f f j +
      b * forward (convolution (convolution f f) f) j)
    (bound : sectionSum f x m ≤ H) :
    (N + 1 : ℝ) * (sectionSum f x (m + 1) - sectionSum f x N)
      ≤ a * x * H ^ 2 + b * x ^ 2 * H ^ 3 := by
  have h₁ := nonneg_convolution hf hf
  have h₂ := nonneg_convolution h₁ hf
  have h₃ := section_product hf hf hx m
  have h₄ := (forward_sum h₂ hx m).trans
    (mul_le_mul_of_nonneg_left (section_product h₁ hf hx m) hx)
  have hp : 0 ≤ sectionSum f x m := nonneg_sum hf hx
  have hq := hp.trans bound
  have h₅ : sectionSum (convolution f f) x m ≤ H ^ 2 :=
    h₃.trans (by rw [sq]; gcongr)
  have h₆ : sectionSum (forward (convolution (convolution f f) f)) x m ≤ x * (H ^ 2 * H) :=
    h₄.trans (by gcongr)
  refine (derivative_prefix hf hx hm).trans ?_
  calc
    _ ≤ x * (a * sectionSum (convolution f f) x m +
        b * sectionSum (forward (convolution (convolution f f) f)) x m) := by
      apply mul_le_mul_of_nonneg_left _ hx
      unfold sectionSum
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum ?_
      intro j _
      exact (mul_le_mul_of_nonneg_right (branch j) (pow_nonneg hx j)).trans (le_of_eq (by ring))
    _ ≤ x * (a * H ^ 2 + b * (x * (H ^ 2 * H))) := by gcongr
    _ = _ := by ring

/-- A finite susceptibility budget below this threshold would bound
all the partial sums at an argument beyond the radius. -/
theorem critical_mass {a b H : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hH : 0 ≤ H)
    (hf : ∀ i, 0 ≤ f i)
    (critical : ∀ z : ℝ, 1 < z → ¬ Summable (fun j => f j * z ^ j))
    (branch : ∀ j : ℕ, (j + 1 : ℝ) * f (j + 1) ≤ a * convolution f f j +
      b * forward (convolution (convolution f f) f) j) (N : ℕ) :
    H - (a * H ^ 2 + b * H ^ 3) / (N + 1 : ℝ) ≤ ∑ i ∈ Finset.range (N + 1), f i := by
  let R (z : ℝ) := sectionSum f z N + (a * z * H ^ 2 + b * z ^ 2 * H ^ 3) / (N + 1 : ℝ)
  have hR : Continuous R := by unfold R sectionSum; fun_prop
  by_contra! h
  have h₁ : R 1 < H := by
    rw [lt_sub_iff_add_lt] at h
    simpa [R, sectionSum] using h
  have h₂ : ∀ᶠ z in 𝓝[>] (1 : ℝ), R z < H :=
    (hR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds h₁)
  obtain ⟨x, hx, h₃⟩ := (h₂.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  change 1 < x at h₃
  have hx₀ : 0 ≤ x := by linarith
  have h₄ : sectionSum f x N ≤ R x := by unfold R; exact le_add_of_nonneg_right (by positivity)
  have hs : ∀ m, sectionSum f x m ≤ H := by
    intro m
    induction m with
    | zero => exact (mono_sum hf hx₀ (Nat.zero_le N)).trans (h₄.trans hx.le)
    | succ m ih =>
      rcases lt_or_ge m N with hlt | hge
      · exact (mono_sum hf hx₀ hlt).trans (h₄.trans hx.le)
      · have hs := mass_step ha hb hf hx₀ hge branch ih
        refine le_trans ?_ hx.le
        unfold R
        rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity), mul_comm]
        exact hs
  apply critical x h₃
  refine summable_of_sum_range_le (c := H) (fun i => mul_nonneg (hf i) (pow_nonneg hx₀ i)) ?_
  intro n
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
    (fun i _ _ => mul_nonneg (hf i) (pow_nonneg hx₀ i))).trans (hs n)

end

end MayerRatios
