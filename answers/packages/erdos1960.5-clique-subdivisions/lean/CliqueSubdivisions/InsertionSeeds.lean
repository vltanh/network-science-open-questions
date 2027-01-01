module

public import CliqueSubdivisions.InsertionWeight

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions

namespace Insertion

variable {n D L : ℕ} {V U W T A B : Finset (Fin n)} {C : Fin n → Fin n → Prop}

def clean (B : Finset (Fin n)) (C : Fin n → Fin n → Prop) (A : Finset (Fin n)) : Prop :=
  Disjoint A B ∧ (↑A : Set (Fin n)).Pairwise (fun x y => ¬ C x y)

def seeds (D : ℕ) (V U : Finset (Fin n)) :=
  U.powersetCard D \ V.powersetCard D

def forbidden (B : Finset (Fin n)) (C : Fin n → Fin n → Prop) (T : Finset (Fin n)) :=
  B ∪ T.biUnion (fun x => univ.filter (C x))

lemma mem_seed : T ∈ seeds D V U ↔ T ⊆ U ∧ T.card = D ∧ ¬ T ⊆ V := by
  simp only [seeds, Finset.mem_sdiff, mem_powersetCard]
  tauto

lemma seed_count (D : ℕ) (hsub : V ⊆ U) :
    ((seeds D V U).card:ℝ) = U.card.choose D - (V.card.choose D:ℝ) := by
  have he := card_sdiff_add_card_eq_card (powersetCard_mono (n := D) hsub)
  rw [card_powersetCard, card_powersetCard] at he
  rw [eq_sub_iff_add_eq, seeds]
  exact_mod_cast he

lemma ok_iff (hv : V ⊆ U) (hu : U ⊆ W) :
    insertOK D V U W B C A ↔ A ∩ W ∈ seeds D V U ∧ clean B C A := by
  rw [insertOK, mem_seed, clean]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    have he : A ∩ U = A ∩ W := eq_of_subset_of_card_le (inter_subset_inter_left hu)
      (by rw [h₂, h₃])
    refine ⟨⟨he ▸ inter_subset_right, h₃, ?_⟩, h₄⟩
    intro h
    have := card_le_card (subset_inter inter_subset_left h : A ∩ W ⊆ A ∩ V)
    omega
  rintro ⟨⟨hs, hd, hn⟩, hc⟩
  have he : A ∩ U = A ∩ W := eq_of_subset_of_card_le (inter_subset_inter_left hu)
    (card_le_card (subset_inter inter_subset_left hs))
  refine ⟨?_, he ▸ hd, hd, hc⟩
  by_contra! h
  have h' : A ∩ V = A ∩ W := eq_of_subset_of_card_le (inter_subset_inter_left (hv.trans hu))
    (hd.trans_le h)
  exact hn (h' ▸ inter_subset_right)

lemma split_prob (D : ℕ) (hv : V ⊆ U) (hu : U ⊆ W)
    (B : Finset (Fin n)) (C : Fin n → Fin n → Prop) (w : Finset (Fin n) → ℝ) :
    prob w (insertOK D V U W B C) = ∑ T ∈ seeds D V U, prob w (fun A => A ∩ W = T ∧ clean B C A) := by
  unfold prob
  rw [sum_comm (s := seeds D V U)]
  apply sum_congr rfl
  intro A _
  by_cases hc : clean B C A
  · simp only [ok_iff hv hu, hc, and_true, sum_ite_eq]
  simp only [ok_iff hv hu, hc, and_false, ite_false, sum_const_zero]

lemma forbidden_size (B T : Finset (Fin n)) (hcap : ∀ x, (univ.filter (C x)).card ≤ L) :
    (forbidden B C T).card ≤ B.card + T.card * L :=
  (card_union_le _ _).trans (Nat.add_le_add_left
    (card_biUnion_le_card_mul T _ L (fun x _ => hcap x)) _)

/-- A forbidden contact in T identifies a removable vertex. -/
lemma erase_fault (h : ¬ clean B C T) : ∃ y ∈ T, y ∈ forbidden B C (T.erase y) := by
  by_cases hd : Disjoint T B
  · by_contra! hf
    apply h
    refine ⟨hd, ?_⟩
    intro x hx y hy hxy hc
    exact hf y hy (mem_union_right _ (mem_biUnion.mpr
      ⟨x, mem_erase.mpr ⟨hxy,hx⟩, mem_filter.mpr ⟨mem_univ _,hc⟩⟩))
  obtain ⟨y,hy,hb⟩ := not_disjoint_iff.mp hd
  exact ⟨y,hy,mem_union_left _ hb⟩

lemma faulty_count (D : ℕ) (V U B : Finset (Fin n))
    (hcap : ∀ x, (univ.filter (C x)).card ≤ L) :
    ((seeds D V U).filter (fun T => ¬ clean B C T)).card ≤
      U.card ^ (D-1) * (B.card + D*L) := by
  let choices (R : Finset (Fin n)) := (forbidden B C R).image (fun x => insert x R)
  have hsub : (seeds D V U).filter (fun T => ¬ clean B C T) ⊆
      (U.powersetCard (D-1)).biUnion choices := by
    intro T hT
    obtain ⟨ht,hf⟩ := mem_filter.mp hT
    obtain ⟨hu,hd,_⟩ := mem_seed.mp ht
    obtain ⟨y,hy,hb⟩ := erase_fault hf
    refine mem_biUnion.mpr ⟨T.erase y, mem_powersetCard.mpr
      ⟨(erase_subset _ _).trans hu, by rw [card_erase_of_mem hy, hd]⟩, ?_⟩
    exact mem_image.mpr ⟨y, hb, insert_erase hy⟩
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ (B.card + D*L) ?_).trans ?_)
  · intro R hR
    have hr := (mem_powersetCard.mp hR).2
    exact card_image_le.trans ((forbidden_size B R hcap).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _))
  rw [card_powersetCard]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)

end Insertion

end CliqueSubdivisions
