module

public import GraphExtrema.Compression

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace GraphExtrema

variable {V : Type}

variable [MetricSpace V]

private theorem complete (S L : Finset V) (hL : L ⊆ S) (W : Finset (V → ℝ))
    (hw : realizes L W) (k : ℕ) (hk : W.card + k ≤ L.card) :
    ∃ B, realizes S B ∧ B.card + k ≤ S.card := by
  let f (a x : V) := dist x a
  let H := (S \ L).image f
  have ext (x y : V) (hx : x ∈ S) (hn : x ∉ L) :
      ∃ g ∈ W ∪ H, tight g x y := by
    refine ⟨f x, mem_union_right _ (mem_image_of_mem f (mem_sdiff.mpr ⟨hx, hn⟩)), ?_⟩
    simp [tight, f, abs_of_nonneg dist_nonneg, dist_comm]
  refine ⟨W ∪ H, ⟨?_, ?_⟩, ?_⟩
  · intro g hg
    rcases mem_union.mp hg with h | h
    · exact hw.1 _ h
    obtain ⟨a, _, rfl⟩ := mem_image.mp h
    exact fun x y => abs_dist_sub_le x y a
  · intro x hx y hy hxy
    by_cases h1 : x ∈ L
    · by_cases h2 : y ∈ L
      · obtain ⟨g, hg, he⟩ := hw.2 _ h1 _ h2 hxy
        exact ⟨g, mem_union_left _ hg, he⟩
      obtain ⟨g, hg, he⟩ := ext y x hy h2
      exact ⟨g, hg, by rwa [tight, abs_sub_comm, dist_comm]⟩
    exact ext x y hx h1
  · have ha : H.card ≤ (S \ L).card := card_image_le
    rw [card_sdiff_of_subset hL] at ha
    have hb := card_union_le W H
    have hc := card_le_card hL
    omega

private theorem pos (m k : ℕ) : 0 < threshold m k := by
  cases k <;> rw [threshold] <;> omega

/-- Iterating common profiles saves a coordinate at every step. See `thm:compression`. -/
theorem compress {X : Type} [MetricSpace X] (S : Finset X)
    (R : Finset ℝ) (hR : ∀ x y z : X, dist x z - dist y z ∈ R)
    (k : ℕ) (hs : threshold R.card k ≤ S.card) :
    ∃ W, realizes S W ∧ W.card + k + 1 ≤ S.card := by
  induction k generalizing S with
  | zero =>
    rw [threshold] at hs
    obtain ⟨x, hx⟩ := card_pos.mp hs
    exact complete S {x} (singleton_subset_iff.mpr hx) ∅
      (by simp [realizes]) 1 (by simp)
  | succ k ih =>
    rw [threshold] at hs
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
    have ea := card_erase_of_mem ha
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (S.erase a).card by omega)
    have eb := card_erase_of_mem hb
    obtain ⟨c, hc⟩ := card_pos.mp (show 0 < ((S.erase a).erase b).card by omega)
    have ec := card_erase_of_mem hc
    obtain ⟨T, hT, ht, r, _, hp⟩ := selectProfile a b c (((S.erase a).erase b).erase c)
      R hR (threshold R.card k) (by omega)
    obtain ⟨W, hw, hk⟩ := ih T ht
    have hn := card_pos.mp (lt_of_lt_of_le (pos _ _) ht)
    let L := insert a (insert b (insert c T))
    have sub : L ⊆ S := by
      intro x hx
      simp only [L, mem_insert] at hx
      rcases hx with rfl | rfl | rfl | hx
      · exact ha
      · exact mem_of_mem_erase hb
      · exact mem_of_mem_erase (mem_of_mem_erase hc)
      exact mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase (hT hx)))
    have size : L.card = T.card + 3 := by
      have ha' : a ∉ T := fun e => (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase (hT e)))).1 rfl
      have hb' : b ∉ T := fun e => (mem_erase.mp (mem_of_mem_erase (hT e))).1 rfl
      have hc' : c ∉ T := fun e => (mem_erase.mp (hT e)).1 rfl
      have hba := (mem_erase.mp hb).1
      have hcb := (mem_erase.mp hc).1
      have hca := (mem_erase.mp (mem_of_mem_erase hc)).1
      simp [L, ha', hb', hc', Ne.symm hba, Ne.symm hcb, Ne.symm hca]
    have done (f g : X → ℝ) (h : realizes L (insert f (insert g W))) :
        ∃ W', realizes S W' ∧ W'.card + (k+1) + 1 ≤ S.card := by
      apply complete S L sub _ h (k+1+1)
      have h1 := card_insert_le f (insert g W)
      have h2 := card_insert_le g W
      omega
    rcases hp with h | h | h
    · exact done _ _ (coverTriple a b c T hn r h W hw)
    · have eq : L = insert b (insert c (insert a T)) := by
        ext x
        simp only [L, mem_insert]
        tauto
      exact done _ _ (eq.symm ▸ coverTriple b c a T hn r h W hw)
    · have eq : L = insert c (insert a (insert b T)) := by
        ext x
        simp only [L, mem_insert]
        tauto
      exact done _ _ (eq.symm ▸ coverTriple c a b T hn r h W hw)

end GraphExtrema
