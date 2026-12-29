module

public import FiberBound.Activity
public import FiberBound.Symmetry

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Layer

open Incidence
open scoped BigOperators

variable {Q : Type}

variable {I M : Type} [Group M] (L : I → Finset Q)

variable [Fintype Q] [Fintype I] {c : Point L M → Finset (Point L M)}

omit [Fintype I] in
lemma sum_restricted (hc : cells c) (E : Finset (Equiv.Perm Q)) (g : Equiv.Perm Q → ℝ) :
    ∑ σ ∈ E, g σ = ∑ K ∈ Bag.pieces c, ∑ σ ∈ Bag.slice K 1 ∩ E, g σ := by
  simpa only [sum_ite_mem,univ_inter] using
    Bag.sum_pieces hc (fun σ => if σ ∈ E then g σ else 0)

lemma sum_residual (J : Finset Q) (hc : cells c) :
    ∑ K ∈ Bag.pieces c, residual L J (Bag.slice K 1) = total L J := by
  unfold residual total weight
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have he : size L J i = ∑ K ∈ Bag.pieces c, entries L J (Bag.slice K 1) i := by
    simpa [size,entries] using sum_restricted L hc (eligible J (L i)) (fun _ => 1)
  rw [← sum_mul,← he,mul_one,sq]

omit [Fintype I] in
lemma trials_sum (J : Finset Q) (hL : allLabels L J)
    (i : I) (F : Equiv.Perm Q → Equiv.Perm Q → ℝ) :
    size L J i ^ 2 * trials J (L i) F =
      ∑ σ ∈ eligible J (L i), ∑ τ ∈ eligible J (L i), F σ τ := by
  have hp : 0 < ((eligible J (L i)).card:ℝ) := by
    exact_mod_cast card_pos.mpr (eligible_nonempty (hL.1 i))
  unfold trials size
  simp only [expect_eq_sum_div_card,← sum_div]
  field_simp

variable [Nonempty I]

def marks (J : Finset Q) (c : Point L M → Finset (Point L M)) (σ : Equiv.Perm Q) :=
  L (witness L J (Bag.slice (c (1,σ)) 1))

lemma main_bound (J : Finset Q) (hL : allLabels L J) (hc : cells c) :
    ∑ K ∈ Bag.pieces c, mainTerm L J (Bag.slice K 1) ≤
      weight L J (fun i => trials J (L i) (accepts (L i) (marks L J c))) := by
  unfold mainTerm test weight
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [trials_sum L J hL,sum_restricted L hc]
  refine sum_le_sum fun K hk => ?_
  let E := Bag.slice K 1 ∩ eligible J (L i)
  let Z := L (witness L J (Bag.slice K 1))
  have hmark (σ : Equiv.Perm Q) (h : σ ∈ E) : marks L J c σ = Z := by
    have hm := (Bag.piece_mem hc hk σ).mp (Bag.mem_slice.mp (mem_inter.mp h).1)
    unfold marks
    rw [hm]
  calc
    _ = ∑ _ ∈ E, ∑ _ ∈ E, oneIf (permit Z (L i)) := by
      rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,entries,sq]
      dsimp [E,Z]; ring
    _ ≤ _ := by
      refine sum_le_sum fun σ hs => ?_
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show E ⊆ _ from inter_subset_right)
        (f := accepts (L i) (marks L J c) σ) (fun _ _ _ => oneIf_nonneg _))
      refine sum_le_sum fun τ ht => ?_
      simp [accepts,permit,hmark σ hs,hmark τ ht]

def mixing (J : Finset Q) (w : ℝ) := ∀ Z : Equiv.Perm Q → Finset Q,
  (∀ σ, (Z σ).card ≤ J.card) →
    weight L J (fun i => trials J (L i) (accepts (L i) Z)) ≤ total L J * w

lemma sum_price (J : Finset Q) (hL : allLabels L J) {w : ℝ} (hw : mixing L J w)
    (m : ℕ) (hm : 1 ≤ m) (hc : cells c) :
    ∑ σ, Bag.value (price L J m) (c (1,σ)) (1,σ) ≤
      ((m:ℝ)-1) * (total L J * w) + 2*Fintype.card (I × I) * total L J := by
  have hmr : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  rw [Bag.sum_values hc]
  simp only [price,sum_add_distrib, ← mul_sum,sum_residual L J hc]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((main_bound L J hL hc).trans (hw _ (fun _ => hL.1 _))) (by linarith)) le_rfl

lemma law_bound [Fintype M] (J : Finset Q) (hL : allLabels L J) {w : ℝ} (hw : mixing L J w)
    {G : Type} [Group G] {S : Finset G} {e : G ≃ Point L M} (he : cayley (edge L J) e S)
    (hs : ∀ x : Atlas L M, ∃ g, move e g = shift x) :
    (((Fintype.card M:ℝ)-1) * (total L J * w) + 2*Fintype.card (I × I) * total L J) /
      Fintype.card (Equiv.Perm Q) ∈ upperBounds (lawScores (edge L J) e) := by
  let : Countable (Atlas L M) := atlas_countable L
  refine Bag.transfer he hs _ _ (cell_transfer L J) (fun c hc => ?_)
  rw [mul_div_cancel₀ _ (by exact_mod_cast (Fintype.card_pos (α := Equiv.Perm Q)).ne')]
  exact sum_price L J hL hw _ Fintype.card_pos hc

end Layer

end FiberBound
