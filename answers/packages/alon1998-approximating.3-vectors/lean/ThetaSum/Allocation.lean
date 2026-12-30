module

public import ThetaSum.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ThetaSum



private def gain (x : ℝ) (a : ℕ) := x * (√((a:ℝ)+1) - √(a:ℝ))

private lemma gain_down (x : ℝ) (hx : 0 ≤ x) : Antitone (gain x) := by
  intro a b hab
  unfold gain
  apply mul_le_mul_of_nonneg_left _ hx
  have h (k : ℕ) : (√((k:ℝ)+1)-√(k:ℝ)) * (√((k:ℝ)+1)+√(k:ℝ)) = 1 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (k:ℝ)+1 by positivity),
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)]
  have h' : √((a:ℝ)+1)+√(a:ℝ) ≤ √((b:ℝ)+1)+√(b:ℝ) := by gcongr
  have hb : 0 ≤ √((b:ℝ)+1)-√(b:ℝ) := sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  apply (mul_le_mul_iff_left₀ (show 0 < √((a:ℝ)+1)+√(a:ℝ) by positivity)).mp
  exact (mul_le_mul_of_nonneg_left h' hb).trans (by rw [h, h])

private lemma support_one (x l : ℝ) (hx : 0 ≤ x) (t : ℕ)
    (low : ∀ a, a < t → l ≤ gain x a) (high : gain x t ≤ l) (a : ℕ) :
    x * √(a : ℝ) - l * a ≤ x * √(t : ℝ) - l * t := by
  rcases le_total a t with h|h
  · clear high
    induction t, h using Nat.le_induction with
    | base => exact le_rfl
    | succ t h ih =>
      have hi := low t (Nat.lt_succ_self _)
      unfold gain at hi
      push_cast
      have aux (b : ℕ) (hb : b < t) := low b (by omega)
      linarith [ih aux]
  · induction a, h using Nat.le_induction with
    | base => exact le_rfl
    | succ a h ih =>
      have hi := (gain_down x hx h).trans high
      unfold gain at hi
      push_cast
      linarith

private lemma greedy_step {n : ℕ} (p : Fin n → ℝ) (m : ℕ)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∃ i, 0 < p i) :
    ∃ (t : Fin n → ℕ) (l : ℝ), ∑ i, t i = m ∧ 0 < l ∧
      (∀ i a, a < t i → l ≤ gain (p i) a) ∧ (∀ i, gain (p i) (t i) ≤ l) := by
  obtain ⟨z,hz⟩ := hp'
  have best (t : Fin n → ℕ) :
      ∃ i, 0 < gain (p i) (t i) ∧ ∀ j, gain (p j) (t j) ≤ gain (p i) (t i) := by
    obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => gain (p j) (t j)) ⟨z,mem_univ _⟩
    refine ⟨i,lt_of_lt_of_le ?_ (hi z (mem_univ _)), fun j => hi j (mem_univ _)⟩
    exact mul_pos hz (sub_pos.mpr (Real.sqrt_lt_sqrt (by positivity) (by linarith)))
  induction m with
  | zero =>
    obtain ⟨i,h,hh⟩ := best (fun _ => 0)
    exact ⟨fun _ => 0,_,by simp,h,by simp,hh⟩
  | succ m ih =>
    obtain ⟨t,l,ht,_,lo,hi⟩ := ih
    obtain ⟨i,h,hh⟩ := best t
    refine ⟨(fun j => t j + if i = j then 1 else 0),_,?_,h,?_,?_⟩
    · simp [sum_add_distrib,ht]
    · intro j a ha
      by_cases eq : i = j
      · subst j
        simp at ha
        rcases Nat.lt_or_eq_of_le ha with h'|h'
        · exact (hi i).trans (lo i a h')
        · exact le_of_eq (by rw [h'])
      · simp [eq] at ha
        exact (hi i).trans (lo j a ha)
    · intro j
      exact (gain_down (p j) (hp j) (Nat.le_add_right _ _)).trans (hh j)

/-- A common price supports an allocation at every prescribed total. See `lem:greedy`. -/
theorem greedy {n : ℕ} (p : Fin n → ℝ) (m : ℕ)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∃ i, 0 < p i) :
    ∃ (t : Fin n → ℕ) (l : ℝ), ∑ i, t i = m ∧ Supports p t l := by
  obtain ⟨t,l,ht,hl,lo,hi⟩ := greedy_step p m hp hp'
  exact ⟨t,l,ht,hl,fun i => support_one _ _ (hp i) _ (lo i) (hi i)⟩

/-- A supported allocation maximizes the projection. See `lem:opt`. -/
theorem atPrice {n : ℕ} (p : Fin n → ℝ) (t s : Fin n → ℕ) (l : ℝ)
    (ht : Supports p t l) (hs : ∑ i, s i = ∑ i, t i) :
    value p s ≤ value p t := by
  have h := sum_le_sum (s := univ) (fun i _ => ht.2 i (s i))
  simp only [sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, hs] at h
  unfold value
  linarith

end ThetaSum
