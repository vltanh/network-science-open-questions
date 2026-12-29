module

public import LateClique.Unpack
public import LateClique.Pullback
public import LateClique.SplitGraph

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {s k n K d t : ℕ} {G : Graph (Fin n)}
  {S T : Finset (Fin n)} {P : EdgeSet k} {F : EdgeSet K}
  {m r : Fin s → ℕ} {E : ∀ i, EdgeSet (m i)} {e : Pieces m r ≃ Fin K}

open Sum

def installed (d : ℕ) (F : EdgeSet K) (G : Graph (Fin K ⊕ Fin t)) : Prop :=
  regular d G ∧ (∀ x y, G (inl x) (inl y) ↔ adjacency F x y) ∧
  (∀ x v, G (inl x) v → ∃ y, inl y = v)

lemma adjacency_forward (hf : Target d F) {x y : Fin K} (hxy : x < y) :
    adjacency F x y ↔ (x,y) ∈ F := by
  refine ⟨?_,Or.inl⟩
  rintro (h|h)
  · exact h
  exact (hxy.not_gt (hf.1 _ h)).elim

lemma installed_iff (hf : Target d F) (G : Graph (Fin K ⊕ Fin t)) (hs : Simple G) :
    installed d F G ↔ realizes d F G := by
  constructor
  · rintro ⟨hr,he,hc⟩
    refine ⟨hr,fun x y h => ?_,fun x y h => (he x y).trans (adjacency_forward hf h)⟩
    obtain ⟨w,h'⟩ := hc x _ h
    contradiction
  rintro ⟨hr,hc,he⟩
  refine ⟨hr,?_,?_⟩
  · intro x y
    rcases lt_trichotomy x y with h|h|h
    · exact (he _ _ h).trans (adjacency_forward hf h).symm
    · subst y
      have hn : (x,x) ∉ F := fun h => (lt_irrefl x) (hf.1 _ h)
      simp [adjacency,hn,hs.1]
    have hh : G (inl x) (inl y) ↔ G (inl y) (inl x) := ⟨hs.2 _ _,hs.2 _ _⟩
    have ht : adjacency F x y ↔ adjacency F y x := or_comm
    exact hh.trans ((he _ _ h).trans ((adjacency_forward hf h).symm.trans ht.symm))
  rintro x (y|v) h
  · exact ⟨y,rfl⟩
  exact (hc _ _ h).elim

def installation (f : Fin K ↪ Fin n) : Fin K ⊕ Fin (n-K) ≃ Fin n :=
  let e₂ : Fin (n-K) ≃ {v : Fin n // v ∉ sites f} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin,Fintype.card_subtype_compl,Fintype.card_coe,sites,
        card_map,card_univ,Fintype.card_fin,Fintype.card_fin])
  ((siteLabels f).sumCongr e₂).trans (Equiv.sumCompl (fun v => v ∈ sites f))

@[simp] lemma installation_val (f : Fin K ↪ Fin n) (x : Fin K) :
    installation f (inl x) = f x := rfl

lemma occurrence_pull (f : Fin K ↪ Fin n) (G : Graph (Fin n)) :
    installed d F (pull (installation f) G) ↔ regular d G ∧ occurrence F f G := by
  unfold occurrence installed
  refine and_congr ((installation f).forall_congr (fun x => by rw [pull_deg]))
    (and_congr Iff.rfl ?_)
  apply forall_congr'
  intro x
  apply (installation f).forall_congr
  intro y
  simp only [pull,installation_val]
  have hh : ∀ w, f w = installation f y ↔ (inl w : Fin K ⊕ Fin (n-K)) = y := by
    intro w
    rw [← installation_val,(installation f).injective.eq_iff]
  simp only [hh]

lemma occurrence_mean (hf : Target d F) (f : Fin K ↪ Fin n) :
    process d (fun G => regular d G ∧ occurrence F f G) =
      process (V:=Fin K ⊕ Fin (n-K)) d (realizes d F) :=
  (pull_process (installation f) d (occurrence_pull f)).symm.trans
    (process_equal fun G hs => installed_iff hf G hs.1.simple)

lemma packing_indicator (hc : ∀ i, onePiece (adjacency (E i)) univ)
    (hi : ∀ i j, i ≠ j → ¬isomorphic (E i) (E j))
    (he : assembles e E F) (G : Graph (Fin n)) (d : ℕ) :
    (automorphismFactor r E:ℝ) * (indicator (regular d) G * orderedCopies r E G) =
      ∑ f : Fin K ↪ Fin n, indicator (fun J => regular d J ∧ occurrence F f J) G := by
  have h : Fintype.card (Occurrences F G) = orderedCopies r E G * automorphismFactor r E :=
    (le_antisymm (occurrences_le hc he G) (packing_le hc hi he G)).trans (packing_card _ _ _)
  rw [Fintype.card_subtype] at h
  by_cases hr : regular d G
  · simp [indicator,hr,sum_boole,h,mul_comm]
  simp [indicator,hr]

lemma packing_mean (hf : Target d F) (hc : ∀ i, onePiece (adjacency (E i)) univ)
    (hi : ∀ i j, i ≠ j → ¬isomorphic (E i) (E j)) (he : assembles e E F) (n : ℕ) :
    (automorphismFactor r E:ℝ) *
      finalMean d (fun G : Graph (Fin n) => indicator (regular d) G * orderedCopies r E G) =
      (n.descFactorial K:ℝ) * process (V:=Fin K ⊕ Fin (n-K)) d (realizes d F) := by
  let g (f : Fin K ↪ Fin n) := indicator (fun J => regular d J ∧ occurrence F f J)
  rw [← final_scale]
  simp_rw [packing_indicator hc hi he]
  rw [final_sum _ g]
  have hh (f : Fin K ↪ Fin n) (_ : f ∈ univ) :
      finalMean d (g f) = process (V:=Fin K ⊕ Fin (n-K)) d (realizes d F) :=
    occurrence_mean hf _
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,card_univ,Fintype.card_embedding_eq,
    Fintype.card_fin,Fintype.card_fin]

lemma packing_exact (hf : Target d F) (hc : ∀ i, onePiece (adjacency (E i)) univ)
    (hi : ∀ i j, i ≠ j → ¬isomorphic (E i) (E j)) (he : assembles e E F) (n : ℕ) :
    mixedMoment n d r E =
      (n.descFactorial K:ℝ) * process (V:=Fin K ⊕ Fin (n-K)) d (realizes d F) /
        automorphismFactor r E / finish n d := by
  rw [← packing_mean hf hc hi he]
  have h : (automorphismFactor r E:ℝ) ≠ 0 := by exact_mod_cast (automorphismFactor_pos _ _).ne'
  rw [mul_div_cancel_left₀ _ h,finalMean,Fintype.card_fin]
  rfl

end LateClique
