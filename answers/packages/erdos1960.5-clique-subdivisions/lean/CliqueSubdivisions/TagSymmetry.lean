module

public import CliqueSubdivisions.TagSplit

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions
namespace Arrival

namespace Product

variable {Ω : Type} {n m : ℕ}

private def moveEdge (σ : Equiv.Perm (Fin n)) (e : Fin (n.choose 2)) : Fin (n.choose 2) :=
  (edgeLabels n).symm
    ⟨(edgeLabels n e).val.image σ, mem_powersetCard.mpr
      ⟨subset_univ _, by
        rw [card_image_of_injective _ σ.injective]
        exact (mem_powersetCard.mp (edgeLabels n e).property).2⟩⟩

private lemma edge_image (σ : Equiv.Perm (Fin n)) (e : Fin (n.choose 2)) :
    (edgeLabels n (moveEdge σ e)).val = (edgeLabels n e).val.image σ :=
  congrArg Subtype.val ((edgeLabels n).apply_symm_apply _)

private def edgePerm (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n.choose 2)) :=
  Equiv.ofBijective (moveEdge σ) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro e f he
    apply (edgeLabels n).injective
    apply Subtype.ext
    apply image_injective σ.injective
    rw [← edge_image, ← edge_image, he], rfl⟩)

/-- Relabel all observed graphs by the same vertex permutation. -/
private def move (Ω : Type) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Tags Ω n) :=
  (edgePerm σ).arrowCongr (Equiv.refl Ω)

private lemma weight_move (w : Ω → ℝ) (σ : Equiv.Perm (Fin n)) (x : Tags Ω n) :
    tagWeight w (move Ω σ x) = tagWeight w x :=
  (edgePerm σ).symm.prod_comp (fun e => w (x e))

private lemma seen_move (cut : Fin (m+1) → Ω → Prop) (σ : Equiv.Perm (Fin n))
    (x : Tags Ω n) (i : Fin (m+1)) (e : Fin (n.choose 2)) :
    moveEdge σ e ∈ seen cut (move Ω σ x) i ↔ e ∈ seen cut x i := by
  simp only [seen, mem_filter, mem_univ, true_and]
  change cut i (x ((edgePerm σ).symm (edgePerm σ e))) ↔ cut i (x e)
  rw [Equiv.symm_apply_apply]

private lemma adjacency_move (cut : Fin (m+1) → Ω → Prop) (σ : Equiv.Perm (Fin n))
    (x : Tags Ω n) (i : Fin (m+1)) (u v : Fin n) :
    (host (seen cut (move Ω σ x) i)).Adj (σ u) (σ v) ↔ (host (seen cut x i)).Adj u v := by
  constructor
  · rintro ⟨hne,e,he,he'⟩
    obtain ⟨f,rfl⟩ := (edgePerm σ).surjective e
    refine ⟨fun h => hne (congrArg σ h), f, (seen_move cut σ x i f).mp he, ?_⟩
    apply image_injective σ.injective
    rw [← edge_image, image_insert, image_singleton]
    exact he'
  rintro ⟨hne,e,he,he'⟩
  refine ⟨σ.injective.ne hne, moveEdge σ e, (seen_move cut σ x i e).mpr he, ?_⟩
  rw [edge_image, he', image_insert, image_singleton]

private lemma counts_move (cut : Fin (m+1) → Ω → Prop) (σ : Equiv.Perm (Fin n))
    (x : Tags Ω n) (D : Fin (m+1) → ℕ) :
    counts D (seen cut (move Ω σ x)) = counts D (seen cut x) := by
  funext i
  exact supply_perm σ (adjacency_move cut σ x i) (D i)

lemma mark_move [Fintype Ω] (w : Ω → ℝ) (cut : Fin (m+1) → Ω → Prop)
    (D : Fin (m+1) → ℕ) (j : Fin (m+1)) (b : ℕ) (E : (Fin (m+1) → ℕ) → Prop)
    (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    prob (tagWeight w) (fun x : Tags Ω n =>
      counts D (seen cut x) j = b ∧ E (counts D (seen cut x)) ∧
        v ∈ qualified (host (seen cut x j)) (D j)) =
    prob (tagWeight w) (fun x : Tags Ω n =>
      counts D (seen cut x) j = b ∧ E (counts D (seen cut x)) ∧
        σ v ∈ qualified (host (seen cut x j)) (D j)) := by
  apply Fintype.sum_equiv (move Ω σ)
  intro x
  simp [weight_move, counts_move, qualified_perm σ (adjacency_move cut σ x j),
    mem_image]

lemma sum_marks {X : Type} [Fintype X] (w : X → ℝ) (Q : X → Finset (Fin n))
    (b : ℕ) (E : X → Prop) :
    (b:ℝ) * prob w (fun x => (Q x).card = b ∧ E x) =
      ∑ v : Fin n, prob w (fun x => (Q x).card = b ∧ E x ∧ v ∈ Q x) := by
  unfold prob
  rw [mul_sum, sum_comm (s := (univ : Finset (Fin n)))]
  apply sum_congr rfl
  intro x _
  by_cases hb : (Q x).card = b
  · by_cases he : E x
    · simp only [hb, he, true_and, ite_true]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, hb]
    simp [he]
  simp [hb]

end Product

end Arrival
end CliqueSubdivisions
