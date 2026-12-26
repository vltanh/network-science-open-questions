module

public import CriticalExit.Prices

@[expose] public section

open Finset
open scoped Classical
namespace CriticalExit


/-- A set of surviving exits and the subset that can continue without returning
to the reached interior. -/
theorem last_exit_loss {V : Type*} (M : ℝ) (X : Finset V) {A B : Finset V} (hb : B ⊆ A) :
    M * #X - (if B.Nonempty then 1 else 0) =
      (M * #X - #A) + (#(A \ B) : ℝ) + ((#B : ℝ) - if B.Nonempty then 1 else 0) := by
  rw [card_sdiff_of_subset hb, Nat.cast_sub (card_le_card hb)]
  ring

/-- When a distinguished set is always represented among survivors as soon
as any dependent survivor occurs, its complements give additive losses. -/
theorem collision_count {V : Type*} {Y Z : Finset V} (dep : ∀ y ∈ Y, y ∉ Z →
    ∃ z ∈ Y, z ∈ Z) :
    (#(Y \ Z) : ℝ) + (if Y.Nonempty then 1 else 0) ≤ #Y := by
  by_cases e : Y.Nonempty
  · rw [ite_eq_left e]
    obtain ⟨y,hy⟩ := e
    have h : ∃ z ∈ Y, z ∈ Z := by
      by_cases hz : y ∈ Z
      · exact ⟨y,hy,hz⟩
      · exact dep y hy hz
    obtain ⟨z,hz,h⟩ := h
    have lt : #(Y \ Z) < #Y :=
      card_lt_card ⟨sdiff_subset, fun b => (mem_sdiff.mp (b hz)).2 h⟩
    exact_mod_cast lt
  · rw [ite_eq_right e, add_zero]
    exact_mod_cast card_le_card (show Y \ Z ⊆ Y from sdiff_subset)

theorem influence_gap {M f p q t a b : ℝ} (hm : 0 < M) (hp : 0 ≤ p)
    (loss : t + p * a ≤ M) (fromC : q * M ≤ a)
    (budget : M ≤ t * f) (hf : 0 ≤ f) (frac : b ≤ p*q) :
    1 ≤ (1-b)*f := by
  have paid : b*M ≤ p*a :=
    calc
      _ ≤ p*q*M := mul_le_mul_of_nonneg_right frac hm.le
      _ = p*(q*M) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left fromC hp
  have h : t ≤ M * (1-b) := by linarith
  apply le_of_mul_le_mul_left _ hm
  rw [mul_one, ← mul_assoc]
  exact budget.trans (mul_le_mul_of_nonneg_right h hf)

/-- A maximal collection of disjoint descendant sets absorbs every omitted
member by an intersecting representative. -/
theorem separate {V W : Type*} (s : Finset V) (F : V → Finset W) :
    ∃ t ⊆ s, (∀ u ∈ t, ∀ v ∈ t, u ≠ v → Disjoint (F u) (F v)) ∧
      (∀ x ∈ s, x ∉ t → ∃ y ∈ t, ¬ Disjoint (F x) (F y)) := by
  let ok := fun t : Finset V => ∀ u ∈ t, ∀ v ∈ t, u ≠ v → Disjoint (F u) (F v)
  let P := s.powerset.filter ok
  have nonempty : P.Nonempty := ⟨∅, mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _), by simp [ok]⟩⟩
  obtain ⟨t,ht,hmax⟩ := P.exists_max_image card nonempty
  obtain ⟨hs,ho⟩ := mem_filter.mp ht
  refine ⟨t, mem_powerset.mp hs, ho, fun x hx hxt => ?_⟩
  by_contra! dis
  have more : insert x t ∈ P := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx (mem_powerset.mp hs)), ?_⟩
    intro u hu v hv ne
    rcases mem_insert.mp hu with rfl | hut <;> rcases mem_insert.mp hv with rfl | hvt
    · exact False.elim (ne rfl)
    · exact dis v hvt
    · exact (dis u hut).symm
    · exact ho u hut v hvt ne
  have h := hmax _ more
  rw [card_insert_of_notMem hxt] at h
  omega

/-- Disjoint representatives give distinct charged endpoints. -/
theorem distinct {V W : Type*} (s : Finset V) (F : V → Finset W)
    (hs : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → Disjoint (F u) (F v)) {f : V → W}
    (hf : ∀ u ∈ s, f u ∈ F u) : Set.InjOn f ↑s := by
  intro u hu v hv e
  by_contra h
  exact disjoint_left.mp (hs u hu v hv h) (hf u hu) (e.symm ▸ hf v hv)

/-- In one phase, either overlapping ancestors or disjoint forced patterns
must account for a fixed loss. -/
theorem graded_gap {M U D a b k f : ℝ} (hm : 0 < M) (ha : 0 < a)
    (hb : 0 < b) (hk : 0 < k)
    (mass : 1 ≤ k * (U+D))
    (overlap : a * U * M ≤ (f-1)*M)
    (pattern : b * D * M ≤ (f-1)*M) :
    1 + a*b/(k*(a+b)) ≤ f := by
  have hu := le_of_mul_le_mul_right overlap hm
  have hd := le_of_mul_le_mul_right pattern hm
  rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
  calc
    a*b ≤ a*b * (k*(U+D)) := le_mul_of_one_le_right (by positivity) mass
    _ = k * (b*(a*U) + a*(b*D)) := by ring
    _ ≤ k * (b*(f-1) + a*(f-1)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hu hb.le)
        (mul_le_mul_of_nonneg_left hd ha.le)) hk.le
    _ = _ := by ring

end CriticalExit
