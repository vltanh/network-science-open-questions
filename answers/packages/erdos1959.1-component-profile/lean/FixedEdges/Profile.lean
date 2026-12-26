module

public import FixedEdges.Glue

/-! Double counting the placements and the graphs. -/

public noncomputable section
open SimpleGraph Finset
open scoped Classical

namespace FixedEdges

variable {I : Type} {k e : I → ℕ} {n m : ℕ}

private lemma label_unique (hk : ∀ i, 0 < k i) {G : SimpleGraph (Fin n)}
    {p q : Labels k e G} {θ : Place k n} (h : Fits p.val θ) (g : Fits q.val θ) : p = q := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  exact (h ⟨i, ⟨0, hk i⟩⟩).symm.trans (g ⟨i, ⟨0, hk i⟩⟩)

private def withLabels (hk : ∀ i, 0 < k i) (e : I → ℕ) (G : SimpleGraph (Fin n)) :
    ((p : Labels k e G) × {θ : Place k n // Fits p.val θ}) ≃ {θ : Place k n // Split G e θ} :=
  Equiv.ofBijective (fun a => ⟨a.2.val, fits_split a.1 a.2.property⟩) (by
    constructor
    · rintro ⟨p, ⟨θ, h⟩⟩ ⟨q, ⟨η, g⟩⟩ he
      have ht : θ = η := congrArg Subtype.val he
      subst η
      have := label_unique hk h g
      subst q
      rfl
    · rintro ⟨θ, h⟩
      obtain ⟨p, hp⟩ := split_label hk h
      exact ⟨⟨p, ⟨θ, hp⟩⟩, rfl⟩)

variable [Fintype I]

private lemma places_per_graph (hk : ∀ i, 0 < k i) (e : I → ℕ)
    (G : SimpleGraph (Fin n)) :
    Nat.card {θ : Place k n // Split G e θ} =
    if profile k e G then repeats k e * ∏ i, Nat.factorial (k i) else 0 := by
  let := Fintype.ofFinite (Labels k e G)
  rw [← Nat.card_congr (withLabels hk e G), Nat.card_sigma]
  simp_rw [placement_count]
  rw [sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  split
  · rename_i h
    rw [labels_count h]
  · rename_i h
    have h0 : Nat.card (Labels k e G) = 0 :=
      Nat.card_eq_zero.mpr (Or.inl ⟨fun p => h ⟨p.val, p.property⟩⟩)
    rw [h0, zero_mul]

private lemma flip {X Y : Type} [Fintype X] [Fintype Y] (P : X → Y → Prop) :
    (∑ x, Nat.card {y // P x y}) = ∑ y, Nat.card {x // P x y} := by
  rw [← Nat.card_sigma, ← Nat.card_sigma]
  apply Nat.card_congr
  exact ⟨fun ⟨x, y, h⟩ => ⟨y, x, h⟩, fun ⟨y, x, h⟩ => ⟨x, y, h⟩, fun _ => rfl, fun _ => rfl⟩

/-- Number of fixed-edge graphs with a prescribed component profile, after
multiplication by the repeated-entry and within-component factorials. -/
theorem profile_count (k e : I → ℕ) (hk : ∀ i, 0 < k i)
    (hn : ∑ i, k i = n) (hm : ∑ i, e i = m) :
    ((graphs n m).filter (profile k e)).card *
        (repeats k e * ∏ i, Nat.factorial (k i)) =
      Nat.factorial n * ∏ i, connectedCount (k i) (e i) := by
  let := Fintype.ofFinite (Place k n)
  have h : Nat.card (Slots k) = n := by
    rw [Nat.card_sigma]
    simpa using hn
  have hp : Nat.card (Place k n) = Nat.factorial n := by
    rw [equiv_count (h.trans (Nat.card_fin n).symm), h]
  have hs : (graphs n m).filter (profile k e) =
      (univ : Finset (SimpleGraph (Fin n))).filter (profile k e) := by
    ext G
    simp only [graphs, mem_filter, mem_univ, true_and]
    exact and_iff_right_of_imp (fun h => (totals h).2.symm.trans hm)
  have hf := flip (fun (G : SimpleGraph (Fin n)) (θ : Place k n) => Split G e θ)
  simp_rw [places_per_graph hk, graphs_per_place hk] at hf
  rw [← sum_filter, sum_const, smul_eq_mul, sum_const, card_univ,
    ← Nat.card_eq_fintype_card, hp, smul_eq_mul] at hf
  rw [hs]
  exact hf

end FixedEdges
