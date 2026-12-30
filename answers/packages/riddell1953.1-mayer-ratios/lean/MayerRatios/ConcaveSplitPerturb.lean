module

public import MayerRatios.ConcaveSplitShape

@[expose] public section

namespace MayerRatios.Concave.Split

open Filter Topology Finset
open scoped Classical
noncomputable section

def factor (k : ℕ) (p : Fin 3 → ℝ) (a : ℝ) (i : ℕ) : ℝ :=
  1 + a * shape k p i

def perturb (w : ℕ → ℝ) (k : ℕ) (p : Fin 3 → ℝ) (a : ℝ) (i : ℕ) : ℝ :=
  w i * factor k p a i

variable {n i j k : ℕ} {w : ℕ → ℝ}

private lemma affine (A B x y : ℝ) (h : x ≤ y) :
    (A+B*x)*(A+B*(y+1)) ≤ (A+B*(x+1))*(A+B*y) := by
  linarith only [mul_nonneg (sq_nonneg B) (sub_nonneg.mpr h)]

private lemma factor_left (p : Fin 3 → ℝ) (a : ℝ) (hi : i ≤ k+1) :
    factor k p a i = (1+a*p 0) + (a*p 1)*(i:ℝ) := by
  unfold factor shape
  rw [Nat.sub_eq_zero_of_le hi,Nat.cast_zero]
  ring

private lemma factor_right (p : Fin 3 → ℝ) (a : ℝ) (hi : k+1 ≤ i) :
    factor k p a i = (1+a*(p 0-p 2*((k:ℝ)+1))) + (a*(p 1+p 2))*(i:ℝ) := by
  unfold factor shape
  rw [Nat.cast_sub hi,Nat.cast_succ]
  ring

private lemma same_side (p : Fin 3 → ℝ) (a : ℝ) (hij : i ≤ j) (h : j ≤ k ∨ k+1 ≤ i) :
    factor k p a i * factor k p a (j+1) ≤ factor k p a (i+1) * factor k p a j := by
  rcases h with h | h
  · rw [factor_left p a (show i ≤ k+1 by omega),factor_left p a (show j+1 ≤ k+1 by omega),
        factor_left p a (show i+1 ≤ k+1 by omega),factor_left p a (show j ≤ k+1 by omega),
        Nat.cast_succ,Nat.cast_succ]
    exact affine _ _ _ _ (by exact_mod_cast hij)
  rw [factor_right p a h,factor_right p a (show k+1 ≤ j+1 by omega),
      factor_right p a (show k+1 ≤ i+1 by omega),factor_right p a (show k+1 ≤ j by omega),
      Nat.cast_succ,Nat.cast_succ]
  exact affine _ _ _ _ (by exact_mod_cast hij)

/-- At equality either both products vanish or the multipliers are affine on the indices. -/
lemma tight (hw : Weights n w) (hk : Turn w k) (p : Fin 3 → ℝ) (a : ℝ)
    (hij : i ≤ j) (he : w i * w (j+1) = w (i+1) * w j) :
    perturb w k p a i * perturb w k p a (j+1) ≤
      perturb w k p a (i+1) * perturb w k p a j := by
  calc
    _ = w i * w (j+1) * (factor k p a i * factor k p a (j+1)) := by unfold perturb; ring
    _ ≤ w i * w (j+1) * (factor k p a (i+1) * factor k p a j) := by
      rcases (mul_nonneg (hw.pos i) (hw.pos (j+1))).eq_or_lt with hz | hp
      · rw [← hz,zero_mul,zero_mul]
      have hi := pos_of_mul_pos_left hp (hw.pos (j+1))
      have hj := pos_of_mul_pos_right hp (hw.pos i)
      apply mul_le_mul_of_nonneg_left _ hp.le
      apply same_side p a hij
      by_contra h
      exact he.not_lt (crosses hw hk hi hj (by omega) (by omega))
    _ = _ := by rw [he]; unfold perturb; ring

lemma pair_near (hw : Weights n w) (hk : Turn w k) (p : Fin 3 → ℝ) (hij : i ≤ j) :
    ∀ᶠ a in 𝓝 (0:ℝ), perturb w k p a i * perturb w k p a (j+1) ≤
      perturb w k p a (i+1) * perturb w k p a j := by
  rcases (hw.pair i j hij).eq_or_lt with he | hs
  · exact Eventually.of_forall fun a => tight hw hk p a hij he
  have hc (i j : ℕ) : ContinuousAt
      (fun a => perturb w k p a i * perturb w k p a j) (0:ℝ) := by
    unfold perturb factor
    fun_prop
  exact ((hc i (j+1)).eventually_lt (hc (i+1) j)
    (by simpa [perturb,factor] using hs)).mono fun _ h => h.le

/-- A sufficiently small perturbation preserves every pair inequality. -/
lemma nearby (hw : Weights n w) (hk : Turn w k) (p : Fin 3 → ℝ) :
    ∀ᶠ a in 𝓝 (0:ℝ), Weights n (perturb w k p a) := by
  have hpos : ∀ᶠ a in 𝓝 (0:ℝ), ∀ i ∈ range n, 0 ≤ perturb w k p a i := by
    apply (Finset.eventually_all (range n)).mpr
    intro i _
    have hc : ContinuousAt (fun a => factor k p a i) (0:ℝ) := by unfold factor; fun_prop
    have h := continuousAt_const.eventually_lt hc (show (0:ℝ) < factor k p 0 i by simp [factor])
    exact h.mono fun _ hi => mul_nonneg (hw.pos i) hi.le
  have hpair : ∀ᶠ a in 𝓝 (0:ℝ), ∀ i ∈ range n, ∀ j ∈ range n, i ≤ j →
      perturb w k p a i * perturb w k p a (j+1) ≤
        perturb w k p a (i+1) * perturb w k p a j := by
    apply (Finset.eventually_all (range n)).mpr
    intro i _
    apply (Finset.eventually_all (range n)).mpr
    intro j _
    by_cases h : i ≤ j
    · exact (pair_near hw hk p h).mono fun _ hi _ => hi
    exact Eventually.of_forall fun _ hi => (h hi).elim
  filter_upwards [hpos,hpair] with a ha hb
  have ht (i : ℕ) (hi : n ≤ i) : perturb w k p a i = 0 := by simp [perturb,hw.tail i hi]
  refine ⟨fun i => ?_,ht,fun i j hij => ?_⟩
  · rcases lt_or_ge i n with hi | hi
    · exact ha i (mem_range.mpr hi)
    exact le_of_eq (ht i hi).symm
  rcases lt_or_ge j n with hj | hj
  · exact hb i (mem_range.mpr (hij.trans_lt hj)) j (mem_range.mpr hj) hij
  rw [ht _ hj,ht _ (hj.trans j.le_succ),mul_zero,mul_zero]

end
end MayerRatios.Concave.Split
