module

public import CliqueSubdivisions.Defs

@[expose] public section

namespace CliqueSubdivisions.Arms

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {Ω I : Type} [DecidableEq I]
variable {H : Finset Ω} {R : Finset I} {M : Ω → I → I}

def mass (H : Finset Ω) (E : Ω → Prop) : ℝ := (H.filter E).card

lemma mass_le (H : Finset Ω) (E : Ω → Prop) : mass H E ≤ H.card := by
  unfold mass
  exact_mod_cast card_le_card (filter_subset E H)

lemma mass_nonneg (H : Finset Ω) (E : Ω → Prop) : 0 ≤ mass H E := by unfold mass; positivity

lemma mass_mono {E F : Ω → Prop} (h : ∀ ω ∈ H, E ω → F ω) : mass H E ≤ mass H F := by
  unfold mass
  apply Nat.cast_le.mpr
  apply card_le_card
  intro ω hω
  obtain ⟨hω,hE⟩ := mem_filter.mp hω
  exact mem_filter.mpr ⟨hω,h _ hω hE⟩

lemma mass_zero {E : Ω → Prop} (h : ∀ ω ∈ H, ¬ E ω) : mass H E = 0 := by
  unfold mass
  rw [eq_empty_iff_forall_notMem.mpr (fun ω he =>
    h _ (mem_filter.mp he).1 (mem_filter.mp he).2),card_empty,Nat.cast_zero]

lemma mass_union {α : Type} [Fintype α] (H : Finset Ω) (E : α → Ω → Prop) :
    mass H (fun ω => ∃ a, E a ω) ≤ ∑ a, mass H (E a) := by
  unfold mass
  rw [← Nat.cast_sum]
  apply Nat.cast_le.mpr
  classical
  refine (card_le_card (t := univ.biUnion fun a => H.filter (E a)) ?_).trans
    card_biUnion_le
  intro ω hω
  obtain ⟨hω,a,ha⟩ := (@mem_filter Ω _ (fun _ => Classical.propDecidable _) _ _).mp hω
  exact mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨hω,ha⟩⟩

/-- Residual uniformity is expressed by conjugacy under every transposition. -/
structure Law (M : Ω → I → I) (H : Finset Ω) (R : Finset I) : Prop where
  inside : ∀ ω ∈ H, ∀ i ∈ R, M ω i ∈ R
  different : ∀ ω ∈ H, ∀ i ∈ R, M ω i ≠ i
  exchange : ∀ x ∈ R, ∀ y ∈ R, ∃ g : Equiv.Perm Ω,
    (∀ ω, g ω ∈ H ↔ ω ∈ H) ∧ ∀ ω, ∀ i ∈ R,
      M (g ω) (Equiv.swap x y i) = Equiv.swap x y (M ω i)
  back : ∀ ω ∈ H, ∀ i ∈ R, M ω (M ω i) = i

def child (M : Ω → I → I) (H : Finset Ω) (i j : I) := H.filter fun ω => M ω i = j

def rest (R : Finset I) (i j : I) := (R.erase i).erase j

lemma rest_iff {i j x : I} : x ∈ rest R i j ↔ x ≠ j ∧ x ≠ i ∧ x ∈ R := by
  simp [rest]

lemma child_iff {i j : I} {ω : Ω} : ω ∈ child M H i j ↔ ω ∈ H ∧ M ω i = j := mem_filter

lemma rest_card {i j : I} (hi : i ∈ R) (hj : j ∈ R.erase i) :
    (rest R i j).card + 2 = R.card := by
  have h := card_pos.mpr ⟨j,hj⟩
  rw [card_erase_of_mem hi] at h
  unfold rest
  rw [card_erase_of_mem hj,card_erase_of_mem hi]
  omega

lemma Law.child_law (h : Law M H R) {i j : I} (hi : i ∈ R) (_hj : j ∈ R.erase i) :
    Law M (child M H i j) (rest R i j) := by
  constructor
  · intro ω hω k hk
    obtain ⟨hω,he⟩ := child_iff.mp hω
    obtain ⟨hkj,hki,hk⟩ := rest_iff.mp hk
    refine rest_iff.mpr ⟨?_,?_,h.inside _ hω _ hk⟩
    · intro he'
      exact hki (by rw [← h.back _ hω _ hk,he',← he,h.back _ hω _ hi])
    intro he'
    exact hkj (by rw [← h.back _ hω _ hk, he',he])
  · exact fun ω hω k hk => h.different _ (child_iff.mp hω).1 _ (rest_iff.mp hk).2.2
  · intro x hx y hy
    obtain ⟨hxj,hxi,hx⟩ := rest_iff.mp hx
    obtain ⟨hyj,hyi,hy⟩ := rest_iff.mp hy
    obtain ⟨g,hg,hM⟩ := h.exchange x hx y hy
    refine ⟨g,?_,fun ω k hk => hM ω k (rest_iff.mp hk).2.2⟩
    intro ω
    have hs := hM ω i hi
    rw [Equiv.swap_apply_of_ne_of_ne hxi.symm hyi.symm] at hs
    rw [child_iff,child_iff,hg,hs]
    have he : Equiv.swap x y (M ω i) = j ↔ M ω i = j := by
      conv_lhs => rhs; rw [← Equiv.swap_apply_of_ne_of_ne hxj.symm hyj.symm]
      exact (Equiv.swap x y).injective.eq_iff
    rw [he]
  · exact fun ω hω k hk => h.back _ (child_iff.mp hω).1 _ (rest_iff.mp hk).2.2

lemma Law.equal_children (h : Law M H R) {i j k : I}
    (hi : i ∈ R) (hj : j ∈ R.erase i) (hk : k ∈ R.erase i) :
    (child M H i j).card = (child M H i k).card := by
  obtain ⟨hji,hj⟩ := mem_erase.mp hj
  obtain ⟨hki,hk⟩ := mem_erase.mp hk
  obtain ⟨g,hg,hM⟩ := h.exchange j hj k hk
  have he (ω : Ω) : g ω ∈ child M H i k ↔ ω ∈ child M H i j := by
    have hs := hM ω i hi
    rw [Equiv.swap_apply_of_ne_of_ne hji.symm hki.symm] at hs
    rw [child_iff,child_iff,hg,hs]
    have h' : Equiv.swap j k (M ω i) = k ↔ M ω i = j := by
      rw [← Equiv.eq_symm_apply,Equiv.symm_swap,Equiv.swap_apply_right]
    rw [h']
  apply card_bij (fun ω _ => g ω)
  · exact fun _ hω => (he _).mpr hω
  · exact fun _ _ _ _ he => g.injective he
  intro ω hω
  exact ⟨g.symm ω,(he _).mp (by simpa using hω),g.apply_symm_apply _⟩

lemma Law.total (h : Law M H R) {i : I} (hi : i ∈ R) :
    (H.card : ℝ) = ∑ j ∈ R.erase i, ((child M H i j).card : ℝ) := by
  rw [← Nat.cast_sum]
  exact congrArg Nat.cast (card_eq_sum_card_fiberwise
    (f := fun ω => M ω i) fun _ hω => mem_erase.mpr
      ⟨h.different _ hω _ hi,h.inside _ hω _ hi⟩)

lemma Law.mass_split (h : Law M H R) {i : I} (hi : i ∈ R) (E : Ω → Prop) :
    mass H E = ∑ j ∈ R.erase i, mass (child M H i j) E := by
  unfold mass
  rw [← Nat.cast_sum]
  apply congrArg Nat.cast
  rw [card_eq_sum_card_fiberwise (s := H.filter E) (t := R.erase i) (f := fun ω => M ω i)
    (fun _ hω => mem_erase.mpr ⟨h.different _ (mem_filter.mp hω).1 _ hi,
      h.inside _ (mem_filter.mp hω).1 _ hi⟩)]
  exact sum_congr rfl fun j _ => by rw [child,filter_filter,filter_filter]; simp [and_comm]

lemma Law.child_card (h : Law M H R) {i j : I} (hi : i ∈ R) (hj : j ∈ R.erase i) :
    ((child M H i j).card:ℝ) = (H.card:ℝ) / (R.erase i).card := by
  have hn : (0:ℝ) < (R.erase i).card := Nat.cast_pos.mpr (card_pos.mpr ⟨j,hj⟩)
  rw [eq_div_iff hn.ne',mul_comm,h.total hi,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ hk => congrArg Nat.cast (h.equal_children hi hj hk)

lemma Law.bound (h : Law M H R) {i : I} (hi : i ∈ R) (hn : 0 < (R.erase i).card)
    (E : Ω → Prop) (f : I → ℝ) {c : ℝ}
    (hf : ∀ j ∈ R.erase i, mass (child M H i j) E ≤ (child M H i j).card * f j)
    (hc : ∑ j ∈ R.erase i, f j ≤ (R.erase i).card * c) : mass H E ≤ H.card * c := by
  rw [h.mass_split hi E]
  refine le_trans (sum_le_sum hf) ?_
  rw [sum_congr rfl (g := fun j => ((H.card:ℝ)/(R.erase i).card) * f j)
    (fun j hj => by rw [h.child_card hi hj]),← mul_sum]
  refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq ?_
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]

end

end CliqueSubdivisions.Arms
