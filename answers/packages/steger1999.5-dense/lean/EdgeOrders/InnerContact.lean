module

public import EdgeOrders.Model

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

variable {V : Type} [LinearOrder V] [Fintype V] {G B S T I : Finset (V × V)}

private def blockedOn (B U : Finset (V × V)) := loopCount U + ∑ e ∈ B, ways U e

private theorem blockedOn_mono (B : Finset (V × V)) (hs : S ⊆ T) :
    blockedOn B S ≤ blockedOn B T := by
  refine add_le_add (sum_le_sum fun v _ => ?_) (sum_le_sum fun e _ => ?_)
  · have hx : (degree S v : ℝ) ≤ degree T v := Nat.cast_le.mpr (degree_mono hs v)
    rcases Nat.eq_zero_or_pos (degree T v) with hh|hh
    · have hn : degree S v = 0 := Nat.eq_zero_of_le_zero ((degree_mono hs v).trans_eq hh)
      simp [hh,hn]
    have hp : 1 ≤ (degree T v : ℝ) := Nat.one_le_cast.mpr hh
    nlinarith [Nat.cast_nonneg (α:=ℝ) (degree S v)]
  unfold ways
  gcongr <;> exact degree_mono hs _

private theorem retained {U : Finset (V × V)} (hs : U ⊆ S) (ht : U ⊆ T) :
    blockedOn (G \ S) U ≤ blocked G T + ∑ e ∈ T \ S, ways S e := by
  apply le_trans _ (add_le_add_left (blockedOn_mono (G \ T) ht) (∑ e ∈ T \ S, ways S e))
  unfold blockedOn
  rw [add_assoc]
  apply add_le_add le_rfl
  rw [←sum_inter_add_sum_sdiff (G \ S) (G \ T)]
  refine add_le_add (sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun _ _ _ => ways_nonneg _ _)) ?_
  refine (sum_le_sum_of_subset_of_nonneg (t:=T \ S) ?_ (fun _ _ _ => ways_nonneg _ _)).trans ?_
  · intro e he
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    obtain ⟨hg,hs⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨by_contra fun h => hn (mem_sdiff.mpr ⟨hg,h⟩),hs⟩
  refine sum_le_sum (fun e _ => ?_)
  unfold ways
  gcongr <;> exact degree_mono hs _

private theorem inside (hg : simple G) (hs : S ⊆ G) (hi : I ⊆ S) :
    blockedOn (G \ S) I ≤ pairCount I.card := by
  have hm : blockedOn (G \ S) I ≤ blocked G I :=
    add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg
      (sdiff_subset_sdiff (Subset.refl G) hi) (fun _ _ _ => ways_nonneg _ _))
  linarith [pairPartition G I hg (hi.trans hs),remainingLower G I hg (hi.trans hs),
    Nat.cast_nonneg (α:=ℝ) I.card]

private theorem split_count (hg : simple G) (hs : S ⊆ G) (hi : I ⊆ S) :
    blocked G S = blockedOn (G \ S) I + blockedOn (G \ S) (S \ I) +
      ∑ i ∈ I, ∑ j ∈ S \ I, contact (G \ S) i j := by
  let B := G \ S
  have hh {U : Finset (V × V)} (hu : U ⊆ G) :
      (∑ i ∈ U, ∑ j ∈ U, contact B i j) = 2*blockedOn B U + 2*U.card := contactCount _ _ (hg.sub hu)
  have he : (∑ i ∈ S \ I, ∑ j ∈ I, contact B i j) =
      ∑ i ∈ I, ∑ j ∈ S \ I, contact B i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => contact_symm _ j i
  have h := hh hs
  rw [←sum_sdiff hi] at h
  simp_rw [←sum_sdiff hi,sum_add_distrib] at h
  rw [hh (sdiff_subset.trans hs),hh (hi.trans hs),he,card_sdiff_of_subset hi,
    Nat.cast_sub (card_le_card hi)] at h
  change blockedOn B S = blockedOn B I + blockedOn B (S \ I) + ∑ i ∈ I, ∑ j ∈ S \ I, contact B i j
  linarith

theorem inner_charge (hg : simple G) (hs : S ⊆ G) (ht : T ⊆ G)
    (hi : I ⊆ S) (ht' : S \ I ⊆ T) :
    blocked G S - blocked G T ≤ pairCount I.card +
      4 * (∑ e ∈ I, ((interaction G e ∩ T).card : ℝ)) +
        ∑ e ∈ T \ S, ways S e := by
  have hu : (∑ i ∈ I, ∑ j ∈ S \ I, contact (G \ S) i j) ≤
      4 * (∑ e ∈ I, ((interaction G e ∩ T).card : ℝ)) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => (sum_le_sum_of_subset_of_nonneg ht'
      (fun _ _ _ => contact_nonneg _ _ _)).trans (contact_row hg sdiff_subset ht i)
  have hc := retained (G:=G) sdiff_subset ht'
  rw [split_count hg hs hi]
  linarith [inside hg hs hi]

/-- Separate the internal pairs, contacts with retained sites, and newly blocked pairs. -/
theorem innerCharge (G : Finset (V × V)) (hg : simple G)
    (S T I : Finset ↥G) (hi : I ⊆ S) (ht : S \ I ⊆ T) :
    siteDeficit G S - siteDeficit G T ≤ pairCount I.card +
      4 * (∑ e ∈ I, ((siteH G e ∩ T).card : ℝ)) +
        ∑ e ∈ T \ S, siteCharge G S e := by
  have hm (U W : Finset ↥G) (h : U ⊆ W) : project G U ⊆ project G W :=
    map_subset_map.mpr h
  have he := inner_charge hg (project_subset G S) (project_subset G T) (hm _ _ hi)
    (by rw [←project_diff]; exact hm _ _ ht)
  rw [project_card,project_sum,←project_diff,←project_charge] at he
  simpa only [siteDeficit,project_neighbor] using he

end EdgeOrders
