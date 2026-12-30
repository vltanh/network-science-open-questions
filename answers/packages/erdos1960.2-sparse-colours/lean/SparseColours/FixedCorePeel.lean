module

public import SparseColours.FixedDefs
public import SparseColours.SurplusGreedy

/-! Cost preservation and strict growth of excess inside the core. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Fixed

open Occ

variable {V : Type} [Fintype V] {q k u : ℕ} {x y : Multiset (Pair V)} {S : Finset V}

private lemma inside_mono (hy : y ≤ x) (hs : ∀ e ∈ y, e.val.1 ∈ S ∧ e.val.2 ∈ S) :
    y ≤ insideSet S x := by
  have he : insideSet S y = y := Multiset.filter_eq_self.mpr hs
  exact he ▸ (show insideSet S y ≤ insideSet S x from Multiset.filter_le_filter _ hy)

private lemma star_mono (hy : y ≤ x) (v : V) :
    (star y v).card ≤ (star x v).card :=
  Multiset.card_le_card (Multiset.filter_le_filter _ hy)

lemma ends_mem_vertices {e : Pair V} (h : e ∈ y) :
    e.val.1 ∈ vertices y ∧ e.val.2 ∈ vertices y := by
  have hv (v : V) (hi : incident v e = true) : v ∈ vertices y :=
    mem_filter.mpr ⟨mem_univ _,Multiset.card_pos_iff_exists_mem.mpr
      ⟨e,Multiset.mem_filter.mpr ⟨h,hi⟩⟩⟩
  exact ⟨hv _ ((incident_iff _ _).mpr (.inl rfl)),hv _ ((incident_iff _ _).mpr (.inr rfl))⟩

private lemma subset_core (h : ∀ v ∈ S, q ≤ (star (insideSet S x) v).card) :
    S ⊆ core q x :=
  fun _ hv => mem_filter.mpr ⟨mem_univ _,S,hv,h⟩

lemma core_degree {v : V} (hv : v ∈ core q x) :
    q ≤ (star (insideSet (core q x) x) v).card := by
  obtain ⟨S,hv,h⟩ := (mem_filter.mp hv).2
  refine (h v hv).trans (star_mono (inside_mono (Multiset.filter_le _ _) ?_) v)
  intro e he
  obtain ⟨_,hl,hr⟩ := Multiset.mem_filter.mp he
  exact ⟨subset_core h hl,subset_core h hr⟩

lemma core_vertices (hq : 3 ≤ q) (x : Multiset (Pair V)) :
    vertices (insideSet (core q x) x) = core q x := by
  refine Subset.antisymm ?_ fun v hv => mem_filter.mpr
    ⟨mem_univ _,lt_of_lt_of_le (by omega) (core_degree hv)⟩
  intro v hv
  obtain ⟨e,he⟩ := Multiset.card_pos_iff_exists_mem.mp (mem_filter.mp hv).2
  obtain ⟨he,hi⟩ := Multiset.mem_filter.mp he
  obtain ⟨_,hl,hr⟩ := Multiset.mem_filter.mp he
  rcases (incident_iff _ _).mp hi with rfl|rfl
  · exact hl
  · exact hr

private lemma core_stars (q : ℕ) (x : Multiset (Pair V)) :
    (∑ v ∈ core q x, (star (insideSet (core q x) x) v).card) =
      2*(insideSet (core q x) x).card :=
  Surplus.stars_total fun _ he => (Multiset.mem_filter.mp he).2

lemma core_dense (hq : 3 ≤ q) (x : Multiset (Pair V)) :
    3*(core q x).card ≤ 2*(insideSet (core q x) x).card := by
  have h := sum_le_sum (s:=core q x) fun _ hv => hq.trans (core_degree hv)
  rwa [sum_const,smul_eq_mul,mul_comm,core_stars] at h

variable [NeZero q]

private lemma retain_in (hs : core q x ⊆ S) :
    opt q (insideSet S x) = opt q (insideSet (core q x) x) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∀ v ∈ S, q ≤ (star (insideSet S x) v).card
    · rw [Subset.antisymm (subset_core h) hs]
    push Not at h
    obtain ⟨v,hv,hd⟩ := h
    have hn : v ∉ core q x := by
      intro hvc
      refine hd.not_ge ((core_degree hvc).trans
        (star_mono (inside_mono (Multiset.filter_le _ _) ?_) v))
      intro e he
      obtain ⟨_,hl,hr⟩ := Multiset.mem_filter.mp he
      exact ⟨hs hl,hs hr⟩
    rw [peel_one q _ v hd,← Surplus.inside_erase]
    exact ih _ (erase_ssubset hv) (subset_erase.mpr ⟨hs,hn⟩)

lemma core_retain (q : ℕ) [NeZero q] (x : Multiset (Pair V)) :
    opt q x = opt q (insideSet (core q x) x) := by
  simpa only [Surplus.inside_all] using retain_in (subset_univ (core q x))

lemma core_nonempty (hu : 1 ≤ u) (hf : u ≤ opt q x) : 0 < (core q x).card := by
  by_contra! h
  rw [core_retain,Surplus.inside_small x (h.trans (by decide)),Surplus.zero_cost] at hf
  omega

lemma core_witness (hq : 3 ≤ q) (hf : u ≤ opt q x) :
    witness q u (core q x).card (insideSet (core q x) x) := by
  unfold witness
  rw [core_vertices hq]
  exact ⟨rfl,fun _ hv => core_degree hv,hf.trans_eq (core_retain q x)⟩

lemma witness_core (hy : y ≤ x) (hw : witness q u k y) :
    vertices y ⊆ core q x := by
  have h : y ≤ insideSet (vertices y) x :=
    inside_mono hy (fun _ he => ends_mem_vertices he)
  exact subset_core fun _ hv => (hw.2.1 _ hv).trans (star_mono h _)

lemma core_spread (hq : 3 ≤ q) (hy : y ≤ x) (hw : witness q u k y) :
    3*((core q x).card-k) + 2*y.card ≤ 2*(insideSet (core q x) x).card := by
  have hs := witness_core hy hw
  have h : y ≤ insideSet (core q x) x :=
    inside_mono hy (fun _ he => ⟨hs (ends_mem_vertices he).1,hs (ends_mem_vertices he).2⟩)
  have h₁ := sum_le_sum (s:=core q x \ vertices y)
    (fun _ hv => hq.trans (core_degree (mem_sdiff.mp hv).1))
  have h₂ := sum_le_sum (s:=vertices y) (fun v _ => star_mono h v)
  have h₃ := add_le_add h₁ h₂
  rw [sum_sdiff hs,core_stars,sum_const,smul_eq_mul,mul_comm,card_sdiff_of_subset hs,hw.1,
    Surplus.stars_total (fun _ he => ends_mem_vertices (y:=y) he)] at h₃
  exact h₃

end SparseColours.Fixed
