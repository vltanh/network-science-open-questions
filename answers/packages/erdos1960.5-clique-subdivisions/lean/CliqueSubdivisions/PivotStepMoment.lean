module

public import CliqueSubdivisions.PivotStepTransfer
public import CliqueSubdivisions.PivotMoment

@[expose] public section

namespace CliqueSubdivisions.Pivot.Moment

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Arms Simplicity Bare Bare.Branch

variable {m n s D b : ℕ} {A : Finset (Fin n)} {E : EdgeSet n → Prop} {G : EdgeSet n → ℝ}

variable {L : ℝ}

lemma word_pivots (A : Finset (Fin n)) {v : Word A.card m} {S : EdgeSet n}
    (hr : Records v S) (hD : 4 ≤ D) (hh : hubs D b S) (hn : ¬ hubs (D+1) 1 S)
    (hu : 2 ≤ coreSurplus S) (hl : 0 ≤ L)
    (hL : 2*(coreSize S:ℝ)+coreSurplus S ≤ L*coreSurplus S) (E : EdgeSet n → Prop) :
    avg (fun π : Shuffle m => observed E (fun T => ((pivots (hubs D b) T).card:ℝ)^2)
      A (v ∘ π.symm)) ≤ 16 * ((b*D*(D+1):ℕ) * L)^2 := by
  have hbr : coreSurplus S ≤ (branches v).card :=
    hr.total.le.trans (branches_bound hr.low (sum_extra v hr.low))
  have hvol : slots m ≤ L * (branches v).card := by
    refine le_trans ?_ (hL.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hbr) hl))
    rw [slots_eq]
    exact_mod_cast hr.volume.ge
  have hb : b ≤ (heavy v D).card := le_trans hh (hr.supply_eq D).le
  obtain ⟨W,hW,hc⟩ := exists_subset_card_eq hb
  have hw (x) (hx : x ∈ W) : D ≤ freq v x := (mem_filter.mp (hW hx)).2
  have hw' (x) (hx : x ∈ W) : 3 ≤ freq v x := (show 3 ≤ D by omega).trans (hw x hx)
  refine le_trans ?_ (hit_square (K := b*D*(D+1)) (hu.trans hbr) hvol
    (fun q => marked v q W) (fun π => marked_subset (pairs_kernel v π) hw')
    (fun π => by rw [← hc]; exact marked_card (hr.max_degree hn) _ _))
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro π _
  unfold observed
  split
  · rename_i hv
    split
    · rw [← hc]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr
        (pivotal_count (read_realizes hv.1) hr.low
          (fun x hx => ⟨hw' x hx,hw x hx⟩))) 2
    exact sq_nonneg _
  exact sq_nonneg _

/-- Second moment of the number of pivotal edges on a restricted graph event. -/
lemma graph_pivots (b : ℕ) (F : EdgeSet n → Prop) (hD : 4 ≤ D) (hl : 0 ≤ L)
    (hF : ∀ S, F S → 32 ≤ coreSize S ∧ 160*coreCost S ≤ coreSize S ∧
      ¬ hubs (D+1) 1 S ∧ 2 ≤ coreSurplus S ∧
      2*(coreSize S:ℝ)+coreSurplus S ≤ L*coreSurplus S)
    (w : EdgeSet n → ℝ) (hw : ∀ S, 0 ≤ w S) (hw₁ : ∑ S, w S = 1)
    (hc : ∀ S T, S.card = T.card → w S = w T) :
    (∑ S, w S * (if F S then ((pivots (hubs D b) S).card:ℝ)^2 else 0)) ≤
      (16 * ((b*D*(D+1):ℕ)*L))^2 := by
  let E (S : EdgeSet n) := F S ∧ hubs D b S
  have he (S : EdgeSet n) :
      (if F S then ((pivots (hubs D b) S).card:ℝ)^2 else 0) =
      (@ite ℝ (E S) (Classical.propDecidable _) (((pivots (hubs D b) S).card:ℝ)^2) 0) := by
    by_cases hh : hubs D b S
    · simp [E,hh]
    simp [E,hh,pivots]
  simp_rw [he]
  have hs (S : EdgeSet n) (he : E S) :
      32 ≤ coreSize S ∧ 160*coreCost S ≤ coreSize S :=
    ⟨(hF S he.1).1,(hF S he.1).2.1⟩
  refine (graph_weight (G := fun T => ((pivots (hubs D b) T).card:ℝ)^2)
    (p := 16 * ((b*D*(D+1):ℕ)*L)^2)
    (by positivity) w hw hw₁ hc (fun _ => sq_nonneg _) ?_ hs ?_).trans_eq (by ring)
  · intro T
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr
      (card_le_card (internal_pivots D b T))) _
  intro A m v S he hr
  obtain ⟨_,_,hn,hu,hL⟩ := hF S he.1
  exact word_pivots A hr hD he.2 hn hu hl hL E

end

end CliqueSubdivisions.Pivot.Moment
