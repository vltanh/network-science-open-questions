module

public import DimerLimit.Mean
public import DimerLimit.Paths

public section

open Finset

namespace DimerLimit

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {S : Finset V} {b : Finset V → ℝ}
    {u v z : V} {e : Finset V}

variable {P : V → Edges V → Prop}

section
omit [DecidableEq V]

theorem mean_defects (G : Edges V) (b : Finset V → ℝ) (S : Finset V)
    (P : V → Edges V → Prop) :
    mean G b (fun M => (#(count S P M) : ℝ)) = ∑ u ∈ S, prob G b (P u) :=
  mean_card S P _ (fun _ _ _ => mem_count)

theorem pair_defects (G : Edges V) (b : Finset V → ℝ) (S : Finset V)
    (P : V → Edges V → Prop) :
    mean G b (fun M => (#(count S P M).offDiag : ℝ)) =
      ∑ p ∈ S.offDiag, prob G b (fun M => P p.1 M ∧ P p.2 M) := by
  apply mean_card S.offDiag (fun p M => P p.1 M ∧ P p.2 M)
  intro M hm i
  simp only [mem_offDiag,mem_count]
  tauto

theorem small_pairs {A : ℝ}
    (pairs : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → A * prob G b (fun M => P u M ∧ P v M) ≤ 1) :
    A * mean G b (fun M => (#(count S P M).offDiag : ℝ)) ≤ (#S : ℝ)^2 := by
  rw [pair_defects,mul_sum]
  calc
    _ ≤ ∑ _ ∈ S.offDiag, (1 : ℝ) := by
      refine sum_le_sum ?_
      intro w hw
      obtain ⟨hu,hv,ne⟩ := mem_offDiag.mp hw
      exact pairs _ hu _ hv ne
    _ = (#S.offDiag : ℝ) := by simp
    _ ≤ _ := by
      exact_mod_cast (show #S.offDiag ≤ #S ^ 2 by
        rw [offDiag_card,sq]
        exact Nat.sub_le _ _)

theorem defects_le (hb : ∀ e ∈ G, 0 ≤ b e) {A : ℝ} (p : 0 ≤ A)
    (pairs : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → A * prob G b (fun M => P u M ∧ P v M) ≤ 1)
    {j : ℕ} (one : ∀ M ∈ ensemble G, #(count S P M) = 1 → 1 ≤ j) :
    A * mean G b (fun M => (#(count S P M) : ℝ)) ≤ A * j + (#S : ℝ)^2 := by
  have cmp : mean G b (fun M => (#(count S P M) : ℝ)) ≤
      mean G b (fun M => j + (#(count S P M).offDiag : ℝ)) := by
    refine mean_mono hb ?_
    intro M hm
    have le : #(count S P M) ≤ j + #(count S P M).offDiag := by
      have h := one M hm
      rw [offDiag_card]
      generalize #(count S P M) = n at *
      by_cases r : 2 ≤ n
      · have a := Nat.mul_le_mul_right n r
        omega
      · omega
    exact_mod_cast le
  rw [mean_add,mean_const hb] at cmp
  refine (mul_le_mul_of_nonneg_left cmp p).trans ?_
  rw [mul_add]
  exact add_le_add_right (small_pairs pairs) _

theorem many_defects {T : ℝ} (mon : ∀ v : V, 1 ≤ (T : ℝ) * vacancy G b v) (S : Finset V) :
    (#S : ℝ) ≤ T * mean G b (fun M => (#(count S (fun u M => free M u) M) : ℝ)) := by
  rw [mean_defects,mul_sum]
  simpa [vacancy] using sum_le_sum (s := S) (fun v _ => mon v)
end

theorem internal_count (M : Edges V) (S : Finset V) :
    count S (fun u M => free (inside M S) u) M = S \ covered (inside M S) := by
  ext v
  rw [mem_count,mem_sdiff,free_iff]

theorem internal_formula (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e) (S : Finset V) :
    mean G b (fun M => (#(count S (fun u M => free (inside M S) u) M) : ℝ)) +
      2 * (∑ e ∈ inside G S, marginal G b e) = #S := by
  rw [← mean_inside,← mean_mul,← mean_add]
  refine Eq.trans ?_ (mean_const hb _)
  unfold mean
  refine congrArg (· / part G b) (sum_congr rfl ?_)
  intro M hm
  obtain ⟨a,c⟩ := mem_ensemble.mp hm
  have sum := card_sdiff_add_card_eq_card (covered_inside (M := M) (S := S))
  rw [twice_inside c (g.subset a)] at sum
  simp only [internal_count]
  congr 1
  exact_mod_cast sum

section
omit [DecidableEq V]

theorem few_defects (hb : ∀ e ∈ G, 0 ≤ b e) {T A : ℝ} (hT : 0 ≤ T)
    (err : T * (#S : ℝ)^2 < A)
    (pairs : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → A * prob G b (fun M => P u M ∧ P v M) ≤ 1)
    {j : ℕ} (one : ∀ M ∈ ensemble G, #(count S P M) = 1 → 1 ≤ j) :
    T * mean G b (fun M => (#(count S P M) : ℝ)) < T * j + 1 := by
  have ha : 0 ≤ A := le_of_lt (lt_of_le_of_lt (by positivity) err)
  have h := defects_le hb ha pairs one
  apply lt_of_mul_lt_mul_left _ ha
  rw [mul_left_comm, mul_add A,mul_one]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left h hT
    _ < _ := by rw [mul_add,mul_left_comm T A]; exact add_lt_add_right err _

theorem large_set_pair (hb : ∀ e ∈ G, 0 ≤ b e) {T A : ℝ} (hT : 1 ≤ T)
    (mon : ∀ u, 1 ≤ T * vacancy G b u) (size : 2*T ≤ (#S : ℝ))
    (err : T * (#S : ℝ)^2 < A)
    (pairs : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → A * joint G b u v ≤ 1) : False := by
  have h := few_defects (P := fun v M => free M v) (j := 1) hb
    (show 0 ≤ T by linarith) err pairs (by simp)
  have lose := lt_of_le_of_lt (many_defects mon S) h
  rw [Nat.cast_one,mul_one] at lose
  linarith

end

theorem closed_set_pair (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e)
    {T A : ℝ} (hT : 1 ≤ T) (mon : ∀ u, 1 ≤ T * vacancy G b u)
    (size : 2 ≤ #S) (err : T * (#S : ℝ)^2 < A)
    (odd : #S % 2 = 1 →
      T + 1 ≤ T * ((#S : ℝ) - 2 * (∑ e ∈ inside G S, marginal G b e)))
    (pairs : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      A * prob G b (fun M => free (inside M S) u ∧ free (inside M S) v) ≤ 1) : False := by
  let P (u : V) (M : Edges V) := free (inside M S) u
  have p : 0 ≤ T := by linarith
  by_cases mod : #S % 2 = 1
  · have h := few_defects (P := P) (j := 1) hb p err pairs (by simp)
    have eq : mean G b (fun M => (#(count S P M) : ℝ)) =
        (#S : ℝ) - 2 * (∑ e ∈ inside G S, marginal G b e) :=
      eq_sub_of_add_eq (internal_formula g hb S)
    rw [eq, Nat.cast_one,mul_one] at h
    exact h.not_ge (odd mod)
  · have exc : ∀ M ∈ ensemble G, #(count S P M) = 1 → 1 ≤ (0 : ℕ) := by
      intro M hm h
      obtain ⟨a,c⟩ := mem_ensemble.mp hm
      have s := card_sdiff_add_card_eq_card (covered_inside (M := M) (S := S))
      rw [twice_inside c (g.subset a),← internal_count] at s
      unfold P at h
      omega
    have h := few_defects (P := P) hb p err pairs exc
    have cmp : mean G b (fun M => (#(count S (fun v M => free M v) M) : ℝ)) ≤
        mean G b (fun M => (#(count S P M) : ℝ)) := by
      refine mean_mono hb fun M _ => ?_
      norm_cast
      refine card_le_card fun u h => ?_
      obtain ⟨a,c⟩ := mem_count.mp h
      exact mem_count.mpr ⟨a,free_subset c inside_subset⟩
    have lt := (many_defects mon S).trans_lt ((mul_le_mul_of_nonneg_left cmp p).trans_lt h)
    have two : (2:ℝ) ≤ #S := by exact_mod_cast size
    simp only [Nat.cast_zero,mul_zero,zero_add] at lt
    linarith

end DimerLimit
