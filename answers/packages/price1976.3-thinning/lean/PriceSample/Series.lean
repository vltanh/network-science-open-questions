module

public import PriceSample.Defs

@[expose] public section
open Set Function Topology Filter
open scoped Classical
noncomputable section

namespace PriceSample


variable {q p c : ℝ} {x : ℕ → ℝ} {d : ℕ}

lemma weight_pos (hq : 0 < q) (s i : ℕ) : 0 < weight q s i := by
  exact mul_pos (by exact_mod_cast Nat.choose_pos (Nat.le_add_left i s)) (pow_pos hq i)

lemma weight_sum (hp : 0 < p) (hp' : p < 1) (s : ℕ) : Summable (weight (1-p) s) := by
  have h : ‖1-p‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hp')]; linarith
  apply (summable_choose_mul_geometric_of_norm_lt_one s h).congr
  intro i
  rw [weight, Nat.add_comm s i, Nat.choose_symm_add]

lemma step (q : ℝ) (s i : ℕ) :
    ((i:ℝ)+1) * weight q s (i+1) = q * (s+i+1) * weight q s i := by
  have h : (((s+i+1).choose (i+1) : ℕ):ℝ) * (i+1) =
      (s+i+1) * ((s+i).choose i : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq (s+i) i).symm
  simp only [weight, ← Nat.add_assoc, pow_succ]
  linear_combination q^i * q * h

lemma weight_next (q : ℝ) (s i : ℕ) :
    ((i:ℝ)+1) * weight q s (i+1) = q * (s+1) * weight q (s+1) i := by
  have h : (((s+i+1).choose (i+1) : ℕ):ℝ) * (i+1) =
      ((s+i+1).choose i : ℝ) * (s+1) := by
    have z := Nat.choose_succ_right_eq (s+i+1) i
    rw [show s+i+1-i = s+1 by omega] at z
    exact_mod_cast z
  rw [weight, weight, show s+1+i = s+i+1 by omega, ← Nat.add_assoc, pow_succ]
  linear_combination q^i * q * h

lemma weight_diff (q : ℝ) (s i : ℕ) :
    weight q (s+1) (i+1) - weight q s (i+1) = q * weight q (s+1) i := by
  simp only [weight, ← Nat.add_assoc, show s+i+1 = s+1+i by omega]
  rw [Nat.choose_succ_succ', Nat.cast_add, pow_succ]
  ring

lemma moment_sum (hp : 0 < p) (hp' : p < 1) (s : ℕ) :
    Summable (fun i : ℕ => (i:ℝ) * weight (1-p) s i) := by
  apply (summable_nat_add_iff 1).mp
  apply ((weight_sum hp hp' (s+1)).mul_left ((1-p)*(s+1))).congr
  intro i
  rw [Nat.cast_add, Nat.cast_one, weight_next]

lemma bounded_product {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (hs : Summable u)
    (hx : ∃ C : ℝ, ∀ n, x n ∈ Icc 0 C) (j : ℕ) :
    Summable (fun i => u i * x (j+i)) := by
  obtain ⟨C,hC⟩ := hx
  exact (hs.mul_right C).of_nonneg_of_le (fun i => mul_nonneg (hu i) (hC _).1)
    (fun i => mul_le_mul_of_nonneg_left (hC _).2 (hu i))

lemma scaled_sum (hp : 0 < p) (hp' : p < 1) (hx : ∃ C : ℝ, ∀ n, x n ∈ Icc 0 C)
    (s j : ℕ) : Summable (fun i => weight (1-p) s i * x (j+i)) :=
  bounded_product (fun i => (weight_pos (sub_pos.mpr hp') s i).le) (weight_sum hp hp' s) hx j

lemma Profile.bound (hc : 0 < c) (hx : Profile c x) : ∃ C : ℝ, ∀ n, x n ∈ Icc 0 C := by
  refine ⟨x 0, fun n => ⟨(hx n).1.le, ?_⟩⟩
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    apply le_trans _ ih
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n+1 by positivity)
    linarith only [(hx n).2, mul_pos hc (hx (n+1)).1]

lemma cut_bound (hx : ∃ C : ℝ, ∀ n, x n ∈ Icc 0 C) (M : ℕ) :
    ∃ C : ℝ, ∀ n, cut M x n ∈ Icc 0 C := by
  obtain ⟨C,hC⟩ := hx
  refine ⟨C, fun n => ?_⟩
  unfold cut
  split
  · exact hC _
  · exact ⟨le_rfl, (hC 0).1.trans (hC 0).2⟩

lemma raw_pos (hp : 0 < p) (hp' : p < 1) (hx : ∃ C : ℝ, ∀ n, x n ∈ Icc 0 C)
    {j : ℕ} (hj : 0 < x j) (d : ℕ) : 0 < raw d p x j := by
  apply (scaled_sum hp hp' hx (j+d) j).tsum_pos _ 0
  · exact mul_pos (weight_pos (sub_pos.mpr hp') _ _) hj
  · obtain ⟨C,hC⟩ := hx
    exact fun i => mul_nonneg (weight_pos (sub_pos.mpr hp') _ _).le (hC _).1

lemma positive_sum {f : ℕ → ℝ} {a : ℝ} (h : HasSum f a) (h0 : ∀ i, 0 ≤ f i)
    (i : ℕ) (h1 : 0 < f i) : 0 < a :=
  h.tsum_eq ▸ h.summable.tsum_pos h0 i h1

end PriceSample
