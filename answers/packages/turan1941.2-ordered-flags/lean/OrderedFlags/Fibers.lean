module

public import OrderedFlags.Mass

@[expose] public section

namespace OrderedFlags

open Finset
open Module
open scoped Classical
noncomputable section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable [Fintype F] [Fintype V] [FiniteDimensional F V] {q D : ℕ}

variable {n r : ℕ} (f : Fin n → Flag F V)

def col (i : Fin n) := (f i).val.1

def row (i : Fin n) := (f i).val.2

def through (i : Fin n) : Set (Flag F V) := {e | ∃ j ≤ i, f j = e}

def level (i : Fin n) := height (through f i) (col f i)

omit [Fintype F] [Fintype V] [FiniteDimensional F V] in
lemma cross {i j : Fin n} (hc : Consistent f) (h : i ≤ j) (hij : row f i (col f j) = 1) :
    row f j (col f i) = 1 := by
  rcases h.eq_or_lt with rfl|hlt
  · exact (f i).property
  exact Classical.byContradiction fun hn => hc i j hlt ⟨hij,hn⟩

omit [Fintype F] [Fintype V] [FiniteDimensional F V] in
lemma agrees_at (hc : Consistent f) (i : Fin n) :
    Agrees (through f i) (col f i) (row f i) := by
  rintro _ ⟨e,⟨j,hj,rfl⟩,h,rfl⟩
  exact cross f hc hj h

omit [Fintype F] [Fintype V] [FiniteDimensional F V] in
lemma cross_slice {i j : Fin n} (hc : Consistent f) (h : i ≤ j)
    (hij : row f i (col f j) = 1) : Slice (through f j) (col f j) (col f i) :=
  ⟨Submodule.subset_span ⟨f i,⟨i,h,rfl⟩,hij,rfl⟩,row f j,agrees_at f hc j,cross f hc h hij⟩

omit [Fintype V] [Fintype F] in
lemma level_pos (i : Fin n) : 1 ≤ level f i := by
  have h : col f i ≠ 0 := by
    have hh : row f i (col f i) = 1 := (f i).property
    intro he
    simp [he] at hh
  have hl : Submodule.span F {col f i} ≤ space (through f i) (col f i) := by
    apply Submodule.span_mono
    exact Set.singleton_subset_iff.mpr ⟨f i,⟨i,le_rfl,rfl⟩,(f i).property,rfl⟩
  exact (finrank_span_singleton h).symm.le.trans (Submodule.finrank_mono hl)

omit [Fintype F] [Fintype V] [FiniteDimensional F V] in
lemma pair_inj (hf : Function.Injective f) {i j : Fin n} (hb : col f i = col f j)
    (ha : row f i = row f j) : i = j := hf (Subtype.ext (Prod.ext hb ha))

omit [FiniteDimensional F V] in
lemma row_size (hq : Fintype.card F = q) (hf : Function.Injective f) (hc : Consistent f)
    {S : Finset (Fin n)} {a : Dual F V}
    (hs : ∀ i ∈ S, level f i = r) (ha : ∀ i ∈ S, row f i = a) :
    #S ≤ q ^ (r - 1) := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  let j := S.max' h
  have hj : j ∈ S := max'_mem _ _
  have hl : #S ≤ #(univ.filter (Slice (through f j) (col f j))) := by
    apply card_le_card_of_injOn (col f)
    · intro i hi
      refine mem_filter.mpr ⟨mem_univ _,cross_slice f hc (le_max' _ _ hi) ?_⟩
      rw [ha i hi,← ha j hj]
      exact (f j).property
    intro i hi k hk hik
    exact pair_inj f hf hik ((ha _ hi).trans (ha _ hk).symm)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < q from hq ▸ Fintype.card_pos)
  have he := hs _ hj
  have hr : 1 ≤ r := (level_pos f j).trans_eq he
  rw [← pow_succ',Nat.sub_add_cancel hr,← he]
  exact (Nat.mul_le_mul_left _ hl).trans (slice_le hq)

lemma col_size (hq : Fintype.card F = q) (hD : finrank F V = D)
    (hf : Function.Injective f) (hc : Consistent f)
    {S : Finset (Fin n)} {b : V}
    (hs : ∀ i ∈ S, level f i = r) (hb : ∀ i ∈ S, col f i = b) :
    #S ≤ q ^ (D - r) := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  let i := S.min' h
  have hi : i ∈ S := min'_mem _ _
  rw [← hs i hi]
  refine le_trans ?_ (faces_le (checks (through f i) (col f i)) hq hD)
  apply card_le_card_of_injOn (row f)
  · intro j hj
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have hij : through f i ⊆ through f j := by
      rintro _ ⟨k,hk,rfl⟩
      exact ⟨k,hk.trans (min'_le _ _ hj),rfl⟩
    rw [hb i hi,← hb j hj]
    rintro _ ⟨e,he,hc',rfl⟩
    exact agrees_at f hc j _ ⟨e,hij he,hc',rfl⟩
  intro j hj k hk hjk
  exact pair_inj f hf ((hb _ hj).trans (hb _ hk).symm) hjk

lemma incoming_count (hq : Fintype.card F = q) (hD : finrank F V = D)
    (hf : Function.Injective f) (hc : Consistent f) {S : Finset (Fin n)} {j : Fin n}
    (hs : ∀ i ∈ S, level f i = r) (hj : level f j = r) (he : ∀ i ∈ S, i < j) :
    q * (#(S.filter fun i => row f i (col f j) = 1) + 1) ≤ q ^ D := by
  let T := insert j (S.filter fun i => row f i (col f j) = 1)
  let B := univ.filter (Slice (through f j) (col f j))
  have ht : #T = #(S.filter fun i => row f i (col f j) = 1) + 1 := by
    apply card_insert_of_notMem
    exact fun h => (he j (mem_filter.mp h).1).false
  have h₁ (i : Fin n) (hi : i ∈ T) : col f i ∈ B := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hi with rfl|h
    · exact cross_slice f hc le_rfl (f i).property
    obtain ⟨hi,hij⟩ := mem_filter.mp h
    exact cross_slice f hc (he i hi).le hij
  have h₂ : #T ≤ q ^ (D-r) * #B := by
    apply card_le_mul_card_image_of_maps_to h₁
    intro b _
    apply col_size f hq hD hf hc _ (fun _ h => (mem_filter.mp h).2)
    intro i h
    rcases mem_insert.mp (mem_filter.mp h).1 with rfl|hi
    · exact hj
    exact hs i (mem_filter.mp hi).1
  have hb : q * #B ≤ q ^ r := by rw [← hj]; exact slice_le hq
  have hr : r ≤ D := hj ▸ height_le hD (through f j) (col f j)
  rw [← ht]
  calc
    _ ≤ q * (q ^ (D-r) * #B) := Nat.mul_le_mul_left _ h₂
    _ = q ^ (D-r) * (q * #B) := by ring
    _ ≤ q ^ (D-r) * q ^ r := Nat.mul_le_mul_left _ hb
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel hr]

end
end OrderedFlags
