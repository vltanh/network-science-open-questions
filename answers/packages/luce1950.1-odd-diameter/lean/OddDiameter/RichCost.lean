module

public import OddDiameter.Regular

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter.Short

variable {V : Type*} [Fintype V] {G : V → Finset V} {x b y z u v w c a : V} {k s n t i j : ℕ}
  {T : Search G x (2*k+1)}

open Search

namespace Root

variable (R : Root T s t b w)

lemma path_fee (ha : Branch G a) (hp : Walk G v a i) (hl : s+1 ≤ T.level v)
    (hh : s+t < T.level v + i) (hi : i ≤ s)
    (hc : i < s ∨ Branch G v) (hm : T.level v + i ≤ 2*k+1) :
    2 ≤ R.score v := by
  induction i generalizing v with
  | zero =>
    have hb : Branch G v := hp.zero.symm ▸ ha
    exact le_trans ((R.fee_floor (R.branch_active hb) hl).2.2 hh hb) (R.fee_le hl)
  | succ i ih =>
    by_cases hv : R.Active v
    · by_cases hu : T.unused v = 0
      · obtain ⟨z, hz, hw⟩ := hp.first
        rw [← all_children hu] at hz
        have := next_level hz
        have := ih hw (by omega) (by omega) (by omega) (.inl (by omega)) (by omega)
        have := R.child_le hl hz
        have := (R.fee_floor hv hl).1
        omega
      exact le_trans ((R.fee_floor hv hl).2.1 (by omega) (by omega)) (R.fee_le hl)
    obtain ⟨hu, he, _⟩ := R.inactive hv hl
    obtain ⟨z, hz⟩ := one_chain R.h hu
    have hs := run_distance hz ha hp
    have hn : ¬ Branch G v := fun h => hv (R.branch_active h)
    have hq : i+1 < s := hc.resolve_right hn
    unfold Active at hv
    have := R.eq
    omega

lemma rich_cost (D : Regular G k s t) (hy : Rich G s t y) (hl : s+2 ≤ T.level y)
    (hh : T.level y ≤ s+t+1) : 2 ≤ R.score y := by
  have ht := D.ht
  have hs := D.ts
  have he := D.eq
  by_cases hb : Branch G y
  · by_cases hu : s+t < T.level y
    · exact le_trans ((R.fee_floor (R.branch_active hb) (by omega)).2.2 hu hb) (R.fee_le (by omega))
    obtain ⟨z, hz⟩ := card_pos.mp (R.h.positive y)
    obtain ⟨a, hr, hf⟩ := hy _ hz
    exact R.path_fee hf.1.1 (.step hz hr.walk) (by omega) (by omega) (by omega) (.inr hb) (by omega)
  obtain ⟨hu, a, hr, hf⟩ := D.rich_chain hy hb
  exact R.path_fee hf.1.1 hr.walk (by omega) (by omega) (by omega) (.inl (by omega)) (by omega)

lemma rich_subtotal (D : Regular G k s t)
    (hl : s+1 ≤ T.level c) (hh : T.level c ≤ s+t) :
    2*(((T.children c).filter (Rich G s t)).card : ℤ) ≤ ∑ y ∈ T.children c, R.score y := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (Rich G s t) (T.children c))
    (fun _ h _ => R.child_nonneg hl h))
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨hu, he⟩ := mem_filter.mp hy
  have := next_level hu
  exact R.rich_cost D he (by omega) (by omega)

lemma rich_split (c : V) :
    richCount G s t c ≤ ((T.children c).filter (Rich G s t)).card + T.unused c := by
  let H := (G c).filter (Rich G s t)
  have hs : H ⊆ (T.children c).filter (Rich G s t) ∪ (G c \ T.children c) := by
    intro y hy
    obtain ⟨hm, hn⟩ := mem_filter.mp hy
    by_cases he : y ∈ T.children c
    · exact mem_union_left _ (mem_filter.mpr ⟨he, hn⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hm, he⟩)
  exact (card_le_card hs).trans (card_union_le _ _)

include R in
lemma rich_many_units (D : Regular G k s t) (hc : Terminal G s c) (hu : T.unused c = 0) :
    3 ≤ T.units c := by
  have hb := D.terminal_branch hc
  have hd := T.units_degree c
  by_contra! hh
  have he : (G c).card = 2 := by unfold Branch at hb; omega
  apply D.exclude c hc
  refine ⟨he, ?_⟩
  intro z hz hz'
  have hm : z ∈ T.children c := by rwa [all_children hu]
  have hpos := units_two (T.cone_self z) hz'
  have hv : ((T.children c).erase z).card ≤ ∑ y ∈ (T.children c).erase z, T.units y := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun _ _ => T.units_pos _
  rw [card_erase_of_mem hm, all_children hu, he] at hv
  rw [units_recur R.h, ← add_sum_erase _ _ hm, all_children hu] at hh
  omega

lemma early_compare (D : Regular G k s t) (hc : Terminal G s c) (hn : c ≠ w)
    (hl : s+1 ≤ T.level c) (hh : T.level c ≤ s+t) :
    2*(richCount G s t c : ℤ) ≤ R.score c ∧
      (R.score c ≤ 2*(richCount G s t c : ℤ) → T.level c = s+1 ∧ b ∉ G c) := by
  have hb := D.terminal_branch hc
  have hd := units_two (T.cone_self _) hb
  have hr := R.rich_subtotal D hl hh
  have hu := rich_split (T := T) (s := s) (t := t) c
  have he := R.fee_sum c
  have ha : 4*(T.unused c : ℤ) ≤ R.fee c ∧
      (T.unused c = 0 → R.fee c ≤ 0 → T.level c = s+1) := by
    by_cases ht : T.level c = s+1
    · exact ⟨R.head_floor ht, fun _ _ => ht⟩
    have hf := R.mid_base (by omega) hh
    rw [discount, ite_eq_right hn] at hf
    have hs : 2 ≤ (s : ℤ) := by have := D.hs₂; omega
    constructor
    · have : 0 ≤ (T.unused c : ℤ) := by omega
      nlinarith
    intro h₁ h₂
    have := R.rich_many_units D hc h₁
    rw [h₁, Nat.cast_zero] at hf
    omega
  refine ⟨by omega, fun h => ⟨ha.2 (by omega) (by omega), ?_⟩⟩
  intro het
  have h₀ : T.unused c = 0 := by omega
  have hb' : b ∈ T.children c := by rwa [all_children h₀]
  have := next_level hb'
  have := R.depth
  omega

end Root

end OddDiameter.Short
