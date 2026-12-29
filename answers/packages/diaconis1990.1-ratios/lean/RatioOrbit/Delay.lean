module

public import RatioOrbit.Four

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RatioOrbit



/-- The delayed failure kernel is positive, symmetric, stochastic and strictly lazy. See `lem:delaychain`. -/
theorem delayChain :
    symmetricChain Q ∧ ∀ i, 1/2 < Q i i := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Q, v, w]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Q, v, w]
  · intro i
    fin_cases i <;> norm_num [Q, v, w, Fin.sum_univ_four]
  · intro i
    fin_cases i <;> norm_num [Q, v, w]

lemma Upos (n : ℕ) : 0 < U (n+1) :=
  sub_pos.mpr (pow_lt_pow_left₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero _))

lemma Tpos (n : ℕ) : 0 < T (n+1) :=
  sub_pos.mpr (pow_lt_pow_left₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero _))

/-- The ratio of the increasing contrast to the other contrast is strictly increasing. See `lem:ratio`. -/
theorem ratioGrowth : StrictMono R := by
  let D := fun n => T (n+1) * U n - T n * U (n+1)
  have h (n : ℕ) : 0 < D (n+1) := by
    have hstep (k : ℕ) : D (k+1) = (3/5)*(31/50)*D k +
        (3/250)*(1/2)^k*((31/50)^(k+1) - (3/5)^(k+1)) := by
      unfold D T U
      simp only [pow_succ]
      ring
    have hp (k : ℕ) : (0:ℝ) < (31/50)^(k+1) - (3/5)^(k+1) :=
      sub_pos.mpr (pow_lt_pow_left₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero _))
    induction n with
    | zero => norm_num [D, T, U]
    | succ n ih =>
      rw [hstep]
      exact add_pos (mul_pos (by norm_num) ih) (mul_pos (by positivity) (hp _))
  apply strictMono_nat_of_lt_succ
  intro n
  unfold R
  rw [div_lt_div_iff₀ (Upos _) (Upos _)]
  exact sub_pos.mp (h n)

lemma delayMoments (s : ℝ) (n : ℕ) :
    V (evolve Q (start s) n) = (3/5)^n*(3-2*s) ∧
    W (evolve Q (start s) n) = (31/50)^n*s := by
  induction n with
  | zero => norm_num [evolve, V, W, start]; ring
  | succ n ih =>
    have h (p : Fin 4 → ℝ) : V (applyTo Q p) = (3/5)*V p ∧ W (applyTo Q p) = (31/50)*W p := by
      constructor <;> norm_num [V, W, applyTo, Q, v, w, Fin.sum_univ_four] <;> ring
    rw [evolve, (h _).1, (h _).2, ih.1, ih.2, pow_succ, pow_succ]
    constructor <;> ring

/-- Explicit time evolution of all adjacent gaps. See `lem:formula`. -/
theorem gapFormula (s : ℝ) (n : ℕ) :
    let p := evolve Q (start s) n
    p 0 - p 1 = (1/2)^n*(1-2*s)+(3-2*s)/10*U n - s/6*T n ∧
    p 1 - p 2 = (1/2)^n*s+(3-2*s)/10*U n + s/2*T n ∧
    p 2 - p 3 = (3-2*s)/10*U n - s/2*T n := by
  induction n with
  | zero => norm_num [evolve, start, T, U]; ring
  | succ n ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih
    obtain ⟨h₄,h₅⟩ := delayMoments s n
    unfold T U at h₁ h₂ h₃
    unfold V at h₄
    unfold W at h₅
    rw [evolve]
    dsimp only
    norm_num [applyTo, Fin.sum_univ_four, Q, v, w, T, U, pow_succ]
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Strict initial success can last for any prescribed horizon before a reversal. See `thm:delay`. -/
theorem delay (N : ℕ) (hN : 0 < N) :
    ∃ q : Fin 4 → ℝ, law q ∧ sortedFour q ∧
      (∀ n < N, strictFour (evolve Q q (n+1))) ∧
      evolve Q q (N+1) 2 < evolve Q q (N+1) 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let θ := (R k + R (k+1))/2
  have h₁ : R k < R (k+1) := ratioGrowth (Nat.lt_succ_self _)
  have h₂ : R k < θ := by unfold θ; linarith
  have h₃ : θ < R (k+1) := by unfold θ; linarith
  have h₀ : 1 ≤ R k := by
    apply le_trans _ (ratioGrowth.monotone (Nat.zero_le k))
    norm_num [R,T,U]
  let s := 3 / (2+5*θ)
  have hθ : 1 < θ := h₀.trans_lt h₂
  have hd : 0 < 2+5*θ := by linarith
  have hs : 0 < s := div_pos (by norm_num) hd
  have hu : s < 1/2 := by
    unfold s
    rw [div_lt_iff₀ hd]
    linarith
  have hlast (n : ℕ) : evolve Q (start s) (n+1) 2 - evolve Q (start s) (n+1) 3 =
      s/2 * ((θ - R n) * U (n+1)) := by
    rw [(gapFormula s (n+1)).2.2]
    have he : (3-2*s)/10 = s/2*θ := by unfold s; field_simp; ring
    rw [he, sub_mul, show R n * U (n+1) = T (n+1) from div_mul_cancel₀ _ (Upos n).ne']
    ring
  refine ⟨start s, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [start] <;> linarith
  · norm_num [start, Fin.sum_univ_four]
  · norm_num [start, sortedFour]
    exact ⟨by linarith, hs.le⟩
  · intro n hn
    have hr := (ratioGrowth.monotone (Nat.lt_succ_iff.mp hn)).trans_lt h₂
    have h₄ := mul_pos (by positivity : 0 < s/2) (mul_pos (sub_pos.mpr hr) (Upos n))
    rw [← hlast] at h₄
    obtain ⟨ha,hb,hc⟩ := gapFormula s (n+1)
    have h₅ := mul_pos (by positivity : (0:ℝ) < (1/2)^(n+1)) (by linarith : 0 < 1-2*s)
    have h₆ := mul_pos (by positivity : (0:ℝ) < (1/2)^(n+1)) hs
    have h₇ := mul_pos hs (Tpos n)
    exact ⟨by linarith, by linarith, sub_pos.mp h₄⟩
  · apply sub_neg.mp
    rw [hlast]
    exact mul_neg_of_pos_of_neg (by positivity)
      (mul_neg_of_neg_of_pos (sub_neg.mpr h₃) (Upos _))

end RatioOrbit
