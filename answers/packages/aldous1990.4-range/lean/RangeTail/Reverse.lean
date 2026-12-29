module

public import RangeTail.Forecast

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace RangeTail

namespace Forecast

variable {V Ω : Type} [Fintype V] (s : Forecast V Ω)

/-- A discarded mark after the initial double lag window. -/
def heavy (m K i : ℕ) (ω : Ω) : ℝ :=
  if 2*s.u ≤ i then discarded s.X s.keep m K i ω else 0

/-- The reverse score at observation i. -/
def backward (m K i : ℕ) (ω : Ω) : ℝ :=
  s.β * s.heavy m K i ω - charge s.X m K s.u i ω

lemma discard_bound (m K : ℕ) (ω : Ω) :
    ∑ i ∈ range m, (discarded s.X s.keep m K i ω : ℝ) ≤
      (↑(2*s.u) : ℝ) + ∑ i ∈ range m, s.heavy m K i ω := by
  have h (i : ℕ) : (discarded s.X s.keep m K i ω : ℝ) ≤
      (if i < 2*s.u then (1:ℝ) else 0) + s.heavy m K i ω := by
    by_cases hi : 2*s.u ≤ i
    · simp [heavy,hi,not_lt.mpr hi]
    · simp [heavy,hi,not_le.mp hi,discarded_le]
  apply (sum_le_sum (s := range m) (fun i _ => h i)).trans
  rw [sum_add_distrib, sum_boole]
  gcongr
  apply le_trans (b := (range (2*s.u)).card)
  · exact card_le_card fun i hi => mem_range.mpr (mem_filter.mp hi).2
  · simp

lemma backward_bound (hb : 0 ≤ s.β) (hb1 : s.β ≤ 1) (m K i : ℕ) (ω : Ω) :
    |s.backward m K i ω| ≤ 2 := by
  have hc : (charge s.X m K s.u i ω : ℝ) ≤ 1 := by exact_mod_cast charge_le s.X m K s.u i ω
  have hm : s.heavy m K i ω ≤ 1 := by
    unfold heavy
    split
    · exact_mod_cast discarded_le s.X s.keep m K i ω
    · norm_num
  have hn : 0 ≤ s.heavy m K i ω := by unfold heavy; split <;> positivity
  unfold backward
  rw [abs_le]
  constructor <;> linarith [mul_nonneg hb hn, mul_le_of_le_one_right hb hm,
    Nat.cast_nonneg (α := ℝ) (charge s.X m K s.u i ω)]

lemma backward_future {m : ℕ} (K : ℕ) {i : ℕ} (hi : i < m) :
    Future s.X m (i-2*s.u) (s.backward m K i) := by
  intro ω η he
  have hm : mark s.X m K i ω = mark s.X m K i η :=
    mark_future s.X hi fun t ht ht' => he t (by omega) ht'
  have h0 := he i (by omega) hi
  have h1 := he (i-s.u) (by omega) (by omega)
  have h2 := he (i-2*s.u) le_rfl (by omega)
  have hk : s.keep i ω (s.X i ω) ↔ s.keep i η (s.X i η) := by
    simp only [keep, raw, h0, h1]
  have hd : discarded s.X s.keep m K i ω = discarded s.X s.keep m K i η := by
    simp [discarded, hk, hm]
  simp only [backward,heavy,hd,charge,h0,h2,hm]

variable [Fintype Ω] {μ : Ω → ℝ} {m : ℕ}

lemma backward_mean (h : Walk μ s.X m s.π s.P s.R) (K : ℕ) {i : ℕ} (hi : i < m)
    (f : Ω → ℝ) (hn : ∀ ω, 0 ≤ f ω) (hf : Future s.X m i f) :
    ∑ ω, μ ω * f ω * s.backward m K i ω ≤ 0 := by
  by_cases hl : 2*s.u ≤ i
  · let g (ω : Ω) := f ω * (mark s.X m K i ω : ℝ)
    have hg : Future s.X m i g := by
      intro ω η he
      simp only [g, hf ω η he, mark_future s.X hi he]
    have hm := (s.reverse_identity h hi hl g hg).symm
    rw [← sub_eq_zero, ← sum_sub_distrib] at hm
    apply le_trans _ hm.le
    apply sum_le_sum
    intro ω _
    have h1 : s.β * s.heavy m K i ω ≤
        (mark s.X m K i ω : ℝ) * s.raw i ω (s.X i ω) := by
      by_cases hq : s.raw i ω (s.X i ω) ≤ s.β
      · simp [heavy, hl, discarded, keep, hq]
        exact mul_nonneg (Nat.cast_nonneg _) ((s.raw_law h i ω).nonneg _)
      · simp [heavy, hl, discarded, keep, hq]
        rw [mul_comm s.β]
        exact mul_le_mul_of_nonneg_left (le_of_not_ge hq) (Nat.cast_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (h.nonneg ω) (hn ω))
    simp only [g, backward, charge, hl, ite_true, Nat.cast_mul]
    linarith
  · simp [backward, heavy, charge, hl]

lemma backward_delayed (h : Walk μ s.X m s.π s.P s.R) (K : ℕ) :
    Delayed μ (fun j => s.backward m K (m-1-j)) m (2*s.u) := by
  intro j hj f hn hf
  apply s.backward_mean h K (by omega) f hn
  intro ω η he
  apply hf
  intro t ht
  exact (s.backward_future K (i := m-1-t) (by omega)).mono
    (show m-1-j ≤ m-1-t-2*s.u by omega) ω η he

/-- A reverse score that exceeds the available allowance. -/
def highBackward (m K : ℕ) (L : ℝ) (ω : Ω) : Prop :=
  L < ∑ i ∈ range m, s.backward m K i ω

lemma backward_tail (h : Walk μ s.X m s.π s.P s.R) {A n ρ : ℝ} (K : ℕ)
    (hu : 0 < s.u) (hb : 0 ≤ s.β) (hb1 : s.β ≤ 1) (hA : 1 ≤ A)
    (hm : (m : ℝ) ≤ A*n) (hr : 0 < ρ) (hr1 : ρ ≤ 1) :
    prob μ (s.highBackward m K (ρ*n)) ≤ exp (-rate A ρ s.u * n) := by
  have h1 := delayed_tail h.toLaw hu hA hm hr hr1
    (fun i _ ω => s.backward_bound hb hb1 m K (m-1-i) ω) (s.backward_delayed h K)
  have he (ω : Ω) : (∑ i ∈ range m, s.backward m K (m-1-i) ω) =
      ∑ i ∈ range m, s.backward m K i ω := sum_range_reflect (fun i => s.backward m K i ω) m
  simp only [he] at h1
  exact h1

omit [Fintype Ω] in
lemma backward_good (m K : ℕ) (L : ℝ) (ω : Ω) (hf : ¬ s.highBackward m K L ω) :
    s.β * (∑ i ∈ range m, s.heavy m K i ω) ≤
      L + ∑ i ∈ range m, (charge s.X m K s.u i ω : ℝ) := by
  unfold highBackward backward at hf
  rw [sum_sub_distrib, ← mul_sum, not_lt] at hf
  linarith

end Forecast

end RangeTail
