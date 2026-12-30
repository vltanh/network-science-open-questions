module

public import MayerRatios.GhostBranchCount

@[expose] public section

namespace MayerRatios.Ghost

open Finset
open scoped Classical
noncomputable section

namespace Branch

variable {N L : ℕ} {p q : ℕ → ℝ}

/-- A nonnegative combination of the permitted binomial blocks. -/
def Expanded (N L : ℕ) (p : ℕ → ℝ) : Prop :=
  ∃ A : ℕ × ℕ → ℝ, (∀ b, 0 ≤ A b) ∧
    (∀ b, ¬valid N L b → A b = 0) ∧
    ∀ n, p n = ∑ b ∈ box N, A b * block b n

lemma Expanded.zero : Expanded N L 0 :=
  ⟨fun _ => 0,fun _ => le_rfl,fun _ _ => rfl,fun _ => by simp⟩

lemma Expanded.add (hp : Expanded N L p) (hq : Expanded N L q) :
    Expanded N L (p+q) := by
  obtain ⟨A,hA,hA',he⟩ := hp
  obtain ⟨B,hB,hB',hf⟩ := hq
  refine ⟨fun b => A b + B b,fun b => add_nonneg (hA b) (hB b),?_,?_⟩
  · intro b hb
    simp only [hA' b hb,hB' b hb,add_zero]
  intro n
  simp only [Pi.add_apply,he,hf,add_mul,sum_add_distrib]

lemma Expanded.single {b : ℕ × ℕ} (h : valid N L b) : Expanded N L (block b) := by
  have hb : b ∈ box N := by
    have := h.1
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  refine ⟨fun c => if c = b then 1 else 0,?_,?_,?_⟩
  · intro c
    by_cases hc : c = b <;> simp [hc]
  · intro c hc
    exact ite_eq_right (fun e : c = b => hc (e.symm ▸ h))
  intro n
  rw [sum_eq_single_of_mem b hb]
  · simp
  intro c _ hc
  simp [hc]

variable {ι : Type} [Fintype ι] {E : Finset (ι × ι)} {K F : Finset ι}

/-- Each forced inclusion at a conflict costs an omission. Once F is clean,
splitting excess free labels keeps at least as many free as forced labels. -/
lemma expand (E : Finset (ι × ι)) (K F : Finset ι)
    (h : L + #K + #F ≤ 2 * Fintype.card ι ∨ clean E F ∧ #K ≤ #F-#K) :
    Expanded (Fintype.card ι) L (tally E K F) := by
  induction hm : #F-#K using Nat.strong_induction_on generalizing K F with
  | ind m ih =>
    by_cases hk : K ⊆ F ∧ clean E K
    swap
    · rw [empty_tally hk]
      exact Expanded.zero
    have h₁ := card_le_card hk.1
    have h₂ := card_le_univ F
    by_cases hc : clean E F
    · by_cases ht : #F - #K ≤ #K + 1
      · rw [terminal hk.1 hc]
        apply Expanded.single
        simp only [valid]
        omega
      obtain ⟨i,hi,hi'⟩ := not_subset.mp (show ¬ F ⊆ K from fun h => by
        have := card_le_card h
        omega)
      have ha := card_erase_of_mem hi
      have hb := card_insert_of_notMem hi'
      rw [split E K F i]
      apply Expanded.add
      · exact ih _ (by omega) K (F.erase i)
          (.inr ⟨restrict_clean hc (erase_subset _ _),by omega⟩) rfl
      exact ih _ (by omega) (insert i K) F (.inr ⟨hc,by omega⟩) rfl
    have h₃ := h.resolve_right (fun a => hc a.1)
    obtain ⟨i,hi,hi',j,hj,hij⟩ := find_conflict hk.2 hc
    have hlt : #K < #F := card_lt_card ⟨hk.1,fun a => hi' (a hi)⟩
    have ha := card_erase_of_mem hi
    have hb := card_insert_of_notMem hi'
    have hd := card_erase_of_mem hj
    have he := force_out (K := insert i K)
      (fun S hS hs => hij S hS (hs (mem_insert_self i K))) F
    rw [split E K F i,he]
    apply Expanded.add
    · exact ih _ (by omega) K (F.erase i) (.inl (by omega)) rfl
    exact ih _ (by omega) (insert i K) (F.erase j) (.inl (by omega)) rfl

end Branch

/-- Binomial expansion for the size counts from a single conflict pattern. -/
theorem branch {ι : Type} [Fintype ι] (t : Tree ι) (E : Finset (ι × ι)) :
    ∃ A : ℕ × ℕ → ℝ, (∀ b, 0 ≤ A b) ∧
      (∀ b, ¬valid (Fintype.card ι) #t.leaves b → A b = 0) ∧
      ∀ n, Ghost.count t E n = ∑ b ∈ box (Fintype.card ι), A b * block b n := by
  rw [Branch.initial]
  apply Branch.expand
  left
  rw [card_compl,card_univ]
  have := card_le_univ t.leaves
  omega

end
end MayerRatios.Ghost
