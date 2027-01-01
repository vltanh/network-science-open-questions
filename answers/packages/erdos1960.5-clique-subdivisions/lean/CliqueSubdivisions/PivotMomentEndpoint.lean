module

public import CliqueSubdivisions.PivotMomentExplore
public import CliqueSubdivisions.PivotLaw

@[expose] public section

namespace CliqueSubdivisions.Pivot.Moment

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Arms

open Simplicity

variable {V : Type} [DecidableEq V] {m : ℕ} {v : Slot m → V}
    {q : Slot m → Slot m} {i j : Slot m} {L : ℝ}

/-- Number of slots whose first branch terminal is i. -/
def count (v : Slot m → V) (π : Shuffle m) (i : Slot m) : ℝ :=
  (univ.filter fun x => compressed v π x = i).card

lemma count_le (π : Shuffle m) (hi : i ∈ branches v) :
    count v π i ≤ extent (mate π) (Arms.through v) i := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  have he := (mem_filter.mp hx).2
  have ht := terminal_mem (v := v) (π := π) (i := x) (by rw [he]; exact hi)
  rw [he] at ht
  obtain ⟨_,n,hn⟩ := ht
  exact mem_filter.mpr ⟨mem_univ _,n,hn.reverse (mate_mate π) (through_seam v).back⟩

lemma start (hi : i ∈ branches v) (hb : 2 ≤ (branches v).card)
    (hL : slots m ≤ L*(branches v).card) (hl : 0 ≤ L) :
    State (mate (m := m)) (Arms.through v) univ univ ((branches v).erase i) i (2*L) := by
  have ht := (through_seam v).back
  refine ⟨law_shuffle m,ht,mem_univ _,?_,?_,?_,?_,?_⟩
  · intro j hj
    have hn := ht.injective.ne (mem_erase.mp hj).1
    rw [(branch_iff v i).mp hi] at hn
    exact mem_erase.mpr ⟨hn,mem_univ _⟩
  · intro j hj
    rw [mem_erase, and_iff_right (mem_erase.mp hj).1,branch_iff]
  · exact fun j hj => mem_erase.mpr ⟨(mem_erase.mp hj).1,mem_univ j⟩
  · rw [card_erase_of_mem hi]
    omega
  have h₂ : ((branches v).card:ℝ) ≤ 2*((branches v).erase i).card := by
    exact_mod_cast (show (branches v).card ≤ 2*((branches v).erase i).card by
      rw [card_erase_of_mem hi]
      omega)
  exact (Nat.cast_le.mpr (card_le_univ _)).trans (hL.trans
    ((mul_le_mul_of_nonneg_left h₂ hl).trans_eq (by ring)))

lemma endpoint (hi : i ∈ branches v) (hb : 2 ≤ (branches v).card)
    (hL : slots m ≤ L*(branches v).card) :
    ∑ π : Shuffle m, count v π i ^ 2 ≤ Fintype.card (Shuffle m) * (8*L^2) := by
  have hl : 0 ≤ L := nonneg_of_mul_nonneg_left
    ((show 0 ≤ slots m by unfold slots; positivity).trans hL)
    (Nat.cast_pos.mpr (show 0 < (branches v).card by omega))
  have h := ((start hi hb hL hl).moments (by positivity)).2
  refine le_trans ?_ (h.trans_eq ?_)
  · exact sum_le_sum fun π _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (count_le π hi) _
  rw [card_univ]
  ring

def energy (v : Slot m → V) (q : Slot m → Slot m) (i : Slot m) :=
  ∑ π ∈ group v q, count v π i ^ 2

lemma energy_nonneg (v : Slot m → V) (q : Slot m → Slot m) (i : Slot m) :
    0 ≤ energy v q i :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- Shuffling branch stubs by a symmetry of the labelled kernel preserves its fibre. -/
lemma energy_le (hq : (group v q).Nonempty) (hi : i ∈ branches v) (hj : j ∈ branches v) :
    energy v q i ≤ energy v q j := by
  obtain ⟨π,hπ⟩ := hq
  obtain rfl := (group_iff.mp hπ).symm
  obtain ⟨σ,he,hσ,hc⟩ := exchange (kernel_back v π) (fun _ => kernel_inside π)
    (fun _ => kernel_ne π) hi hj
  refine sum_le_sum_of_injOn (Equiv.mulRight (σ⁻¹)) (Equiv.mulRight (σ⁻¹)).injective.injOn
    ?_ ?_ (fun _ _ _ => sq_nonneg _)
  · intro ψ hψ
    obtain ⟨φ,hφ,rfl⟩ := mem_image.mp hψ
    exact group_iff.mpr ((kernel_preserve hσ hc φ).mpr (group_iff.mp hφ))
  intro φ _
  rw [← he]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (load_map hσ φ hi)) _

end

end CliqueSubdivisions.Pivot.Moment
