module

public import SparseColours.FixedCorePositions

/-! Counting the position sets marked by minimum-excess witnesses. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Fixed

variable {V : Type} [Fintype V] {m q u a k : ℕ} [NeZero q] {ω : Fresh V m}

private def marks (q : ℕ) [NeZero q] (u a k : ℕ) (ω : Fresh V m) :=
  (univ.powersetCard (k+a)).filter fun I => witness q u k (I.val.map ω.val)

private lemma copies_eq (q : ℕ) [NeZero q] (u a : ℕ) (ω : Fresh V m) :
    copies q u a ω = ∑ k ∈ range (2*a+1), ((marks q u a k ω).card:ℝ) := by
  simp only [copies,sum_boole,marks]

private lemma mem_marks {I : Finset (Fin m)} :
    I ∈ marks q u a k ω ↔ I.card = k+a ∧ witness q u k (I.val.map ω.val) := by
  simp [marks,mem_powersetCard]

lemma copies_zero (a : ℕ) (hf : opt q (edgeBag ω) < u) : copies q u a ω = 0 := by
  rw [copies_eq]
  refine sum_eq_zero fun k _ => ?_
  have he : marks q u a k ω = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun I hI => ?_
    exact hf.not_ge (le_trans (mem_marks.mp hI).2.2.2 (opt_mono q (part_le ω I)))
  simp [he]

private lemma saturated (hq : 3 ≤ q)
    (he : (insideSet (core q (edgeBag ω)) (edgeBag ω)).card = (core q (edgeBag ω)).card+a)
    {I : Finset (Fin m)} (hI : I ∈ marks q u a k ω) :
    k = (core q (edgeBag ω)).card ∧ I = positions ω (core q (edgeBag ω)) := by
  obtain ⟨hc,hw⟩ := mem_marks.mp hI
  have hk : k ≤ (core q (edgeBag ω)).card :=
    hw.1 ▸ card_le_card (witness_core (part_le ω I) hw)
  have h := core_spread hq (part_le ω I) hw
  rw [Multiset.card_map,Finset.card_val,hc,he] at h
  have ke : k = (core q (edgeBag ω)).card := by omega
  refine ⟨ke,eq_of_subset_of_card_le (witness_positions hw) ?_⟩
  rw [count_positions,he,hc,ke]

lemma copies_one (hq : 3 ≤ q) (hf : u ≤ opt q (edgeBag ω))
    (he : (insideSet (core q (edgeBag ω)) (edgeBag ω)).card = (core q (edgeBag ω)).card+a) :
    copies q u a ω = 1 := by
  have hd := core_dense hq (edgeBag ω)
  let S := core q (edgeBag ω)
  have hk : S.card ∈ range (2*a+1) := mem_range.mpr (by unfold S; omega)
  rw [copies_eq,sum_eq_single_of_mem _ hk]
  · have h : marks q u a S.card ω = {positions ω S} := by
      refine eq_singleton_iff_unique_mem.mpr ⟨mem_marks.mpr ?_,
        fun _ hI => (saturated hq he hI).2⟩
      rw [count_positions,map_positions]
      exact ⟨he,core_witness hq hf⟩
    simp [h]
  · intro k _ hn
    have hz : marks q u a k ω = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun _ hI => hn (saturated hq he hI).1)
    simp [hz]

private lemma marks_bound (u : ℕ) (hp : 0 < (core q (edgeBag ω)).card) (hk : k ∈ range (2*a+1)) :
    (marks q u a k ω).card ≤ (core q (edgeBag ω)).card^(6*a) := by
  have hs : marks q u a k ω ⊆ (positions ω (core q (edgeBag ω))).powersetCard (k+a) := by
    intro I hI
    obtain ⟨hc,hw⟩ := mem_marks.mp hI
    exact mem_powersetCard.mpr ⟨witness_positions hw,hc⟩
  have hc := card_le_card hs
  rw [card_powersetCard] at hc
  refine (hc.trans (Nat.choose_le_pow _ _)).trans
    ((Nat.pow_le_pow_left (bound_positions ω _) _).trans ?_)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hp (by have := mem_range.mp hk; omega)

lemma copies_bounds (u a : ℕ) (hp : 0 < (core q (edgeBag ω)).card) :
    0 ≤ copies q u a ω ∧ copies q u a ω ≤ (2*(a:ℝ)+1) * ((core q (edgeBag ω)).card:ℝ)^(6*a) := by
  rw [copies_eq]
  refine ⟨sum_nonneg (fun _ _ => Nat.cast_nonneg _),?_⟩
  have hb := sum_le_sum (s:=range (2*a+1)) (fun _ hk =>
    Nat.cast_le (α:=ℝ) |>.mpr (marks_bound u hp hk))
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_one,Nat.cast_pow] using hb

end SparseColours.Fixed
