module

public import CliqueSubdivisions.ArrivalLawTight

@[expose] public section

namespace CliqueSubdivisions.Arrival

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {m : ℕ} {D : Fin (m+1) → ℕ} {a : Fin (m+1) → ℝ} {j : Fin (m+1)}
    {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]
    {w : ∀ n, Ω n → ℝ} {X : ∀ n, Ω n → Fin (m+1) → ℕ}

def before (D : Fin (m+1) → ℕ) (d : ℕ) (z : Fin (m+1) → ℕ) (i : Fin (m+1)) :=
  if D i < d then z i else 0

lemma before_zero (D : Fin (m+1) → ℕ) (z : Fin (m+1) → ℕ) : before D 0 z = 0 := by
  ext i
  simp [before]

lemma before_succ (D : Fin (m+1) → ℕ) (d : ℕ) :
    before D (d+1) = truncate D d := by
  funext z i
  simp [before,truncate]

lemma before_truncate (D : Fin (m+1) → ℕ) (j : Fin (m+1)) (z : Fin (m+1) → ℕ) :
    before D (D j) (truncate D (D j) z) = before D (D j) z := by
  funext i
  by_cases hi : D i < D j
  · simp [before,truncate,hi,hi.le]
  simp [before,hi]

lemma before_jump {i : Fin (m+1)} (hi : i ∈ group D j) (z : Fin (m+1) → ℕ) :
    before D (D j) (truncate D (D j) z + jumpAt D i) = before D (D j) z := by
  funext k
  by_cases hk : D k < D j
  · have hd : D i ≠ D k := fun hh => hk.ne (hh.symm.trans (mem_group.mp hi))
    simp [before,truncate,hk,hk.le,jumpAt,hd]
  simp [before,hk]

lemma before_no_group {d : ℕ} (hd : ¬ ∃ i, D i = d) :
    truncate D d = before D d := by
  funext z i
  have hh : D i ≠ d := fun he => hd ⟨i,he⟩
  simp [before,truncate,lt_iff_le_and_ne,hh]

lemma before_last (hD : Monotone D) :
    before D (D (Fin.last m)+1) = id := by
  funext z i
  have h : D i < D (Fin.last m)+1 := Nat.lt_succ_of_le (hD (Fin.le_last i))
  simp [before,h]

lemma truncate_empty {z : Fin (m+1) → ℕ} (hj : Last D j)
    (hm : ∀ i j, i ≤ j → D i = D j → z i ≤ z j) (hz : z j = 0) :
    truncate D (D j) z = before D (D j) z := by
  funext i
  by_cases hi : D i = D j
  · have hi' : z i = 0 := Nat.eq_zero_of_le_zero ((hm i j (hj i hi) hi).trans_eq hz)
    simp [before,truncate,hi']
  simp [before,truncate,lt_iff_le_and_ne,hi]

lemma last_exists {d : ℕ} (hd : ∃ i, D i = d) : ∃ j, D j = d ∧ Last D j := by
  let F := univ.filter fun i => D i = d
  have hf : F.Nonempty := by
    obtain ⟨i,hi⟩ := hd
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hj : D (F.max' hf) = d := (mem_filter.mp (F.max'_mem hf)).2
  exact ⟨_,hj,fun i hi => le_max' F i (mem_filter.mpr ⟨mem_univ _,hi.trans hj⟩)⟩

lemma error_empty (hj : Last D j)
    (hm : ∀ n x i j, i ≤ j → D i = D j → X n x i ≤ X n x j)
    (a : Fin (m+1) → ℝ) (w : ∀ n, Ω n → ℝ) (E : (Fin (m+1) → ℕ) → Prop) :
    errorAt D a w X (atCount j 0 (fun z => E (truncate D (D j) z))) =
    errorAt D a w X (atCount j 0 (fun z => E (before D (D j) z))) := by
  have h {z : Fin (m+1) → ℕ} (hz : ∀ i j, i ≤ j → D i = D j → z i ≤ z j) :
      atCount j 0 (fun z => E (truncate D (D j) z)) z ↔
        atCount j 0 (fun z => E (before D (D j) z)) z := by
    by_cases hn : z j = 0
    · simp only [atCount,truncate_empty hj hz hn]
    simp [atCount,hn]
  funext n
  unfold errorAt
  congr 1
  · unfold observed
    congr 1
    funext x
    exact propext (h (hm n x))
  exact law_congr fun z => h (fun _ _ hij he => cumulative_mono z hij he)

lemma recurrence_error (ha : ∀ i, 0 ≤ a i)
    (hr : Recurrence D a w X) (hj : Last D j) (b : ℕ)
    (E : (Fin (m+1) → ℕ) → Prop) :
    Tendsto (fun n =>
      (b+1:ℝ) * errorAt D a w X (atCount j (b+1) (fun y => E (truncate D (D j) y))) n -
      ∑ i ∈ group D j, a i * errorAt D a w X
        (atCount j b (fun y => E (truncate D (D j) y + jumpAt D i))) n)
      atTop (𝓝 0) := by
  apply (hr j hj b E).congr
  intro n
  simp only [errorAt,mul_sub,sum_sub_distrib,law_step ha hj E b]
  simp only [observed,atCount]
  ring

lemma earlier_error (ha : ∀ i, 0 ≤ a i)
    (hr : Recurrence D a w X) (hj : Last D j) (b : ℕ)
    (E : (Fin (m+1) → ℕ) → Prop) :
    Tendsto (fun n =>
      (b+1:ℝ) * errorAt D a w X (atCount j (b+1) (fun y => E (before D (D j) y))) n -
      (∑ i ∈ group D j, a i) * errorAt D a w X
        (atCount j b (fun y => E (before D (D j) y))) n)
      atTop (𝓝 0) := by
  apply (recurrence_error ha hr hj b (fun z => E (before D (D j) z))).congr
  intro n
  rw [sum_mul]
  simp only [before_truncate]
  congr 1
  apply sum_congr rfl
  intro i hi
  simp only [before_jump hi]

end

end CliqueSubdivisions.Arrival
