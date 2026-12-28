module

public import WalkTypes.Defs

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace WalkTypes

/-- Conservation forces every touched vertex to have full degree. See `lem:balance`. -/
theorem balance {V : Type} [Fintype V] (a c : V → ℕ) (D : ℕ) (hD : 3 ≤ D)
    (h : ∀ v, a v ≤ D)
    (hs : ∑ v, a v = ∑ v, c v)
    (h1 : ∀ v, a v = 1 → D-1 ≤ c v)
    (h2 : ∀ v, 2 ≤ a v → D ≤ c v) :
    ∀ v, a v ≠ 0 → a v = D := by
  have hd : ∀ v, a v ≤ c v := by
    intro v
    have := h v
    specialize h1 v
    specialize h2 v
    omega
  intro v hv
  by_contra hn
  have strict : a v < c v := by
    have := h v
    specialize h1 v
    specialize h2 v
    omega
  exact (lt_irrefl _) ((sum_lt_sum (fun w _ => hd w)
    ⟨v, mem_univ _, strict⟩).trans_eq hs.symm)

private theorem block {I : Type} [Fintype I] (B : I → I → ℝ)
    (hp : ∀ x y, 0 ≤ B x y) {b : ℕ} {ρ : ℝ} (h : ∀ x, survive B b x ≤ ρ) :
    ∀ t x, survive B (t+b) x ≤ survive B t x * ρ := by
  intro t
  induction t with
  | zero =>
    intro x
    simpa [survive] using h x
  | succ t ih =>
    intro x
    rw [Nat.succ_add, survive, survive, sum_mul]
    exact sum_le_sum fun y _ => by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih y) (hp x y)

/-- A finite transition rule with a loss in every nonempty subset has geometric decay. See `lem:escape`. -/
theorem escape {I : Type} [Fintype I] (B : I → I → ℝ)
    (hp : ∀ x y, 0 ≤ B x y) (hs : ∀ x, ∑ y, B x y ≤ 1)
    (he : ∀ S : Finset I, S.Nonempty → ∃ x ∈ S, ∑ y ∈ S, B x y < 1) :
    ∃ b : ℕ, 0 < b ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ n x, survive B (b*n) x ≤ ρ^n := by
  have hd : ∀ x, Antitone (fun t => survive B t x) := by
    intro x
    apply antitone_nat_of_succ_le
    intro t
    have h1 : ∀ y, survive B 1 y ≤ 1 := by
      intro y
      simpa [survive] using hs y
    simpa using block B hp h1 t x
  have hn : ∀ t x, 0 ≤ survive B t x := by
    intro t
    induction t with
    | zero => simp [survive]
    | succ t ih =>
      intro x
      exact sum_nonneg fun y _ => mul_nonneg (hp x y) (ih y)
  have h1 (t : ℕ) (x : I) : survive B t x ≤ 1 := hd x (Nat.zero_le t)
  let S := univ.filter fun x => ∀ t, survive B t x = 1
  have hall : ∀ x, ∃ t, survive B t x < 1 := by
    intro w
    by_contra! h
    have hw : w ∈ S := mem_filter.mpr ⟨mem_univ _, fun t => le_antisymm (h1 t w) (h t)⟩
    obtain ⟨x, hx, hl⟩ := he S ⟨w, hw⟩
    have heq := (mem_filter.mp hx).2
    have edge : ∀ y, 0 < B x y → y ∈ S := by
      intro y hy
      refine mem_filter.mpr ⟨mem_univ _, fun t => (h1 t y).eq_or_lt.resolve_right ?_⟩
      intro ht
      have hlt : ∑ z, B x z * survive B t z < ∑ z, B x z := by
        refine sum_lt_sum (fun z _ => mul_le_of_le_one_right (hp x z) (h1 t z)) ?_
        exact ⟨y, mem_univ _, mul_lt_of_lt_one_right hy ht⟩
      change survive B (t+1) x < _ at hlt
      rw [heq] at hlt
      exact (hs x).not_gt hlt
    rw [sum_subset (subset_univ S) (fun y _ hy =>
      le_antisymm (not_lt.mp (mt (edge y) hy)) (hp x y))] at hl
    have hz := heq 1
    simp [survive] at hz
    exact hl.ne hz
  choose t ht using hall
  let b := (∑ y, t y) + 1
  have hb : 0 < b := Nat.succ_pos _
  have hlt : ∀ x, survive B b x < 1 := by
    intro x
    refine (hd x ?_).trans_lt (ht x)
    exact (single_le_sum (f := t) (fun y _ => Nat.zero_le _) (mem_univ x)).trans
      (Nat.le_succ _)
  obtain ⟨ρ, hnρ, hρ, hallρ⟩ : ∃ ρ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ x, survive B b x ≤ ρ := by
    by_cases hex : (univ : Finset I).Nonempty
    · obtain ⟨w, _, hw⟩ := exists_max_image univ (survive B b) hex
      exact ⟨_, hn b w, hlt w, fun x => hw x (mem_univ _)⟩
    · exact ⟨0, le_rfl, zero_lt_one, fun x => (hex ⟨x, mem_univ _⟩).elim⟩
  refine ⟨b, hb, ρ, hnρ, hρ, ?_⟩
  intro n x
  induction n with
  | zero => simp [survive]
  | succ n ih =>
    rw [Nat.mul_succ, pow_succ]
    exact (block B hp hallρ _ x).trans (mul_le_mul_of_nonneg_right ih hnρ)

end WalkTypes
