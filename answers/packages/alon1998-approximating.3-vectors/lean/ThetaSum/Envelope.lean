module

public import ThetaSum.Bound

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ThetaSum



private lemma small {x e : ℝ} (h : Fits x e) : e ≤ (x-1)^2 / 4 := by
  simpa using h 1 (by decide)

private lemma large {x e : ℝ} (hx : 1 ≤ x) (h : Fits x e) : e ≤ 1/16 := by
  let j := ⌊x+1/2⌋₊
  have hu : (j : ℝ) ≤ x+1/2 := Nat.floor_le (by linarith)
  have hl : x+1/2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hj : 0 < j := by exact_mod_cast (show (0:ℝ) < j by linarith)
  have hh := (le_div_iff₀ (show (0:ℝ) < 4 * j by positivity)).mp (h j hj)
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < j by positivity)).mp
  nlinarith

private lemma mixed {x y e f : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) (hu : y ≤ 1)
    (he : Fits x e) (hf : Fits y f) : Fits (x+y) (e+f-1/4) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    norm_num
    nlinarith [small he,small hf]
  | succ j hj ih =>
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
    push_cast
    by_cases hl : (j : ℝ)+1 ≤ x+(x+y)
    · have hh := he (j+1) (by omega)
      push_cast at hh
      have hp : 0 < 4*((j:ℝ)+1) := by positivity
      have he' := (le_div_iff₀ hp).mp hh
      have hf' : f ≤ 1/4-y/4 := by nlinarith [small hf]
      apply (le_div_iff₀ hp).mpr
      linarith [mul_le_mul_of_nonneg_right hf' hp.le,
        mul_le_mul_of_nonneg_left hl hy]
    · refine ih.trans ?_
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [show (x+y)^2 ≤ (j:ℝ)^2 by nlinarith]

/-- Combining excess bounds incurs at most one quarter. See `lem:combine`. -/
theorem combine (x y e f : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : Fits x e) (hf : Fits y f) :
    Fits (x+y) (e+f-1/4) := by
  rcases le_total x 1 with hx'|hx'
  · rcases le_total y 1 with hy'|hy'
    · intro j hj
      have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
      have he' := small he
      have hf' := small hf
      by_cases h : x+y ≤ 1
      · apply (le_div_iff₀ (by positivity)).mpr
        have hh : e+f-1/4 ≤ (x+y-1)^2/4 := by nlinarith
        have hz : (x+y)^2 ≤ 1 := by nlinarith
        linarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) j),
          mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hj'),sq_nonneg ((j:ℝ)-1)]
      · exact le_trans (show e+f-1/4 ≤ 0 by nlinarith) (by positivity)
    · rw [add_comm x, add_comm e]
      exact mixed hy' hx hx' hf he
  · rcases le_total y 1 with hy'|hy'
    · exact mixed hx' hy hy' he hf
    · intro j _
      exact le_trans (show e+f-1/4 ≤ 0 by linarith [large hx' he,large hy' hf]) (by positivity)

private lemma accumulate {n : ℕ} (x c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i, Fits (c i) ((x i)^2-c i)) (s : Finset (Fin n)) (hs : s.Nonempty) :
    Fits (∑ i ∈ s, c i) ((∑ i ∈ s, (x i)^2) - (∑ i ∈ s, c i) - ((s.card : ℝ) - 1)/4) := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    rcases s.eq_empty_or_nonempty with rfl|hu
    · simpa using h i
    · rw [sum_insert hi,sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      convert combine _ _ _ _ (hc i) (sum_nonneg fun j _ => hc j) (h i) (ih hu) using 1
      ring

/-- A single quadratic envelope controls the normalized energy of a score list. See `thm:envelope`. -/
theorem envelope {n : ℕ} (p : Fin n → ℝ) (t : Fin n → ℕ) (l : ℝ)
    (hn : 0 < n) (hp : ∀ i, 0 ≤ p i) (ht : Supports p t l) :
    ∃ c : ℝ, 0 ≤ c ∧ value p t = l * (((∑ i, t i : ℕ) : ℝ) + c) ∧
      Fits c ((∑ i, (p i / (2*l))^2) - c - ((n : ℝ) - 1) / 4) := by
  let x (i : Fin n) := p i / (2*l)
  let c (i : Fin n) := 2 * x i * √(t i:ℝ) - t i
  have hl := ht.1
  have hs (i : Fin n) (j : ℕ) : 2 * x i * √(j:ℝ) - j ≤ c i := by
    unfold c x
    field_simp
    linarith [ht.2 i j]
  have hc (i : Fin n) : 0 ≤ c i := by simpa using hs i 0
  have h (i : Fin n) : Fits (c i) ((x i)^2 - c i) := by
    intro j hj
    have ha : 0 ≤ 2 * x i * √(j:ℝ) := by unfold x; specialize hp i; positivity
    have hh : (2 * x i * √(j:ℝ))^2 ≤ (c i + j)^2 := by
      apply pow_le_pow_left₀ ha (by linarith [hs i j])
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hh
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  refine ⟨∑ i, c i, sum_nonneg (fun i _ => hc i),?_,?_⟩
  · unfold value
    rw [Nat.cast_sum,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    unfold c x
    field_simp
    ring
  · simpa [x] using accumulate x c hc h univ ⟨⟨0,hn⟩,mem_univ _⟩

end ThetaSum
