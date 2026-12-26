module

public import PercolationEndpoint.Contraction

@[expose] public section

open Finset

namespace PercolationEndpoint

/-- A maximal selection of disjoint witness cycles with bounded overlap. -/
theorem disjoint_witnesses {I E : Type*} [DecidableEq E]
    (s : Finset I) (Z : I → Finset E) (B : ℕ)
    (hn : ∀ i ∈ s, (Z i).Nonempty)
    (hb : ∀ i ∈ s, (s.filter fun j ↦ ¬ Disjoint (Z i) (Z j)).card ≤ B) :
    ∃ t ⊆ s, s.card ≤ B*t.card ∧
      ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (Z i) (Z j) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | ⟨i, hi⟩
    · subst s
      exact ⟨∅, Subset.rfl, by simp, by simp⟩
    let d := s.filter fun j ↦ ¬ Disjoint (Z i) (Z j)
    have hid : i ∈ d := mem_filter.mpr ⟨hi, by
      obtain ⟨e, he⟩ := hn i hi
      exact fun h ↦ disjoint_left.mp h he he⟩
    have hd : d ⊆ s := filter_subset _ _
    have sub := sdiff_ssubset hd ⟨i, hid⟩
    have hsub : s \ d ⊆ s := sub.1
    have ht : ∀ j ∈ s \ d, ((s \ d).filter fun k ↦ ¬ Disjoint (Z j) (Z k)).card ≤ B := by
      intro j hj
      exact (card_le_card (filter_subset_filter _ hsub)).trans (hb _ (hsub hj))
    obtain ⟨t, st, cnt, ds⟩ := ih _ sub (fun j hj ↦ hn j (hsub hj)) ht
    have outside : ∀ j ∈ t, j ∉ d := fun j hj ↦ (mem_sdiff.mp (st hj)).2
    have sep : ∀ j ∈ t, Disjoint (Z i) (Z j) := by
      intro j hj
      by_contra hc
      exact outside j hj (mem_filter.mpr ⟨hsub (st hj), hc⟩)
    refine ⟨insert i t, insert_subset hi (st.trans hsub), ?_, ?_⟩
    · have hni : i ∉ t := fun h ↦ outside i h hid
      rw [card_insert_of_notMem hni, Nat.mul_add, Nat.mul_one,
        ← card_sdiff_add_card_eq_card hd]
      exact Nat.add_le_add cnt (hb i hi)
    · intro a ha b hb hne
      rcases mem_insert.mp ha with rfl | hta <;> rcases mem_insert.mp hb with rfl | htb
      · exact (hne rfl).elim
      · exact sep _ htb
      · exact (sep _ hta).symm
      · exact ds _ hta _ htb hne

/-- A uniform loss per selected cycle gives a discount per nonbridge. -/
theorem retention {B b j : ℕ} {γ : ℝ} (hB : 0 < B) (hc : b ≤ B*j)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    (1-γ)^j ≤ (1-γ/B)^b := by
  have hb : 1 ≤ (B : ℝ) := by exact_mod_cast hB
  have hp : 0 < (B : ℝ) := by linarith
  have hq : γ/B ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hγ.1 hp.le, (div_le_one hp).mpr (hγ.2.trans hb)⟩
  have hlo : 0 ≤ 1-γ/B := sub_nonneg.mpr hq.2
  have hhi : 1-γ/B ≤ 1 := sub_le_self _ hq.1
  have hstep : 1-γ ≤ (1-γ/B)^B := by
    have hh := one_add_mul_le_pow (show -2 ≤ -(γ/B) by linarith [hq.2]) B
    rwa [mul_neg, mul_div_cancel₀ _ hp.ne', ← sub_eq_add_neg, ← sub_eq_add_neg] at hh
  exact (pow_le_pow_left₀ (sub_nonneg.mpr hγ.2) hstep j).trans
    (by rw [← pow_mul]; exact pow_le_pow_of_le_one hlo hhi hc)

theorem interpolation {a t s u : ℝ} {k : ℕ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hk : 0 < k) (h : t^k ≤ s*u^(k-1))
    (n b : ℕ) :
    t^n * a^b ≤ s^n * (a^k)^b + u^n := by
  apply le_of_pow_le_pow_left₀ hk.ne' (by positivity)
  let X := s^n * (a^k)^b
  let Y := u^n
  have hx : 0 ≤ X := by unfold X; positivity
  have hy : 0 ≤ Y := by unfold Y; positivity
  calc
    (t^n * a^b)^k = (t^k)^n * (a^k)^b := by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n, Nat.mul_comm b, pow_mul, pow_mul]
    _ ≤ (s*u^(k-1))^n * (a^k)^b :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h n) (by positivity)
    _ = X * Y^(k-1) := by
      unfold X Y
      rw [mul_pow, ← pow_mul, Nat.mul_comm (k-1), pow_mul]
      ring
    _ ≤ (X+Y)*(X+Y)^(k-1) :=
      mul_le_mul (le_add_of_nonneg_right hy)
        (pow_le_pow_left₀ hy (le_add_of_nonneg_left hx) _) (by positivity) (by positivity)
    _ = (X+Y)^k := by rw [← pow_succ', Nat.sub_add_cancel hk]

end PercolationEndpoint
