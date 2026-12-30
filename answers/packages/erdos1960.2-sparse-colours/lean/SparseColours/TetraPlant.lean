module

public import SparseColours.TetraWords

/-! Planting at unused vertices and accounting for the multiplicity of the marked clique. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Tetra
open Occ VectorLaw

variable {V : Type} [Fintype V] {m j : ℕ}

omit [Fintype V] in
private theorem weight_eq {z : Word V} (hd : z.Nodup) (S : Finset V) :
    copyWeight (S.powersetCard 2) z = if completeOn S z then 1 else 0 := by
  split
  · rename_i hc
    exact prod_eq_one fun _ ha => by
      rw [Multiset.count_eq_one_of_mem hd (hc _ ha),Nat.cast_one]
  · rename_i hc
    unfold completeOn at hc
    push Not at hc
    obtain ⟨a,ha,he⟩ := hc
    exact prod_eq_zero ha (by rw [Multiset.count_eq_zero.mpr he,Nat.cast_zero])

private theorem multiplicity (j : ℕ) (z : Word V) :
    (∑ S ∈ univ.powersetCard 4, copyWeight (S.powersetCard 2) z * prize j z) ≤
      j * prize j z := by
  by_cases h : certified j z
  · rw [← sum_mul]
    apply mul_le_mul_of_nonneg_right _ (prize_nn _ _)
    simp only [weight_eq h.1,sum_boole]
    exact Nat.cast_le.mpr h.2.1
  · simp [prize,h]

/-- Vertices that have not appeared in the word. -/
private def spare (x : Graph V) : Finset V := univ \ x.toFinset.biUnion key

private theorem spare_avoids {x : Graph V} {S : Finset V} (hs : S ⊆ spare x) :
    ∀ a ∈ x.map key, Disjoint a S := by
  intro a ha
  obtain ⟨e,he,rfl⟩ := Multiset.mem_map.mp ha
  apply disjoint_left.mpr
  intro v hv hvs
  apply (mem_sdiff.mp (hs hvs)).2
  exact mem_biUnion.mpr ⟨e,Multiset.mem_toFinset.mpr he,hv⟩

private theorem enough_spare (hn : 12 ≤ Fintype.card V) (x : Graph V)
    (hm : 128*x.card ≤ Fintype.card V) :
    ((Fintype.card V:ℝ)/4)^4 / 24 ≤ (spare x).card.choose 4 := by
  have he : (x.toFinset.biUnion key).card ≤ 2 * x.card := by
    refine card_biUnion_le.trans ?_
    have h : ∀ e : Pair V, (key e).card = 2 := fun e => card_pair (ends e)
    simp only [h,sum_const,smul_eq_mul]
    have := x.toFinset_card_le
    omega
  have h : (Fintype.card V:ℝ)/4 ≤ (((spare x).card+1-4:ℕ):ℝ) := by
    rw [div_le_iff₀ (by norm_num),spare,card_sdiff_of_subset (subset_univ _),card_univ]
    exact_mod_cast (show Fintype.card V ≤
      (Fintype.card V - (x.toFinset.biUnion key).card + 1 - 4)*4 by omega)
  refine le_trans ?_ (Nat.pow_le_choose 4 _)
  rw [show ((4:ℕ).factorial:ℝ) = 24 by norm_num [Nat.factorial]]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h _) (by positivity)

private theorem many_placements (hn : 12 ≤ Fintype.card V) (j : ℕ) (x : Graph V)
    (hm : 128*x.card ≤ Fintype.card V) :
    ((Fintype.card V:ℝ)/4)^4 / 24 * prize j (x.map key) ≤
      ∑ S ∈ univ.powersetCard 4, prize (j+1) ((S.powersetCard 2).val + x.map key) := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (powersetCard_mono (subset_univ (spare x))) (fun _ _ _ => prize_nn _ _))
  by_cases h : certified j (x.map key)
  · have hp (S : Finset V) (hs : S ∈ (spare x).powersetCard 4) :
        prize (j+1) ((S.powersetCard 2).val + x.map key) = 1 := by
      obtain ⟨hh,h₄⟩ := mem_powersetCard.mp hs
      exact ite_eq_left (plant_certificate h₄ (spare_avoids hh) h)
    rw [sum_congr rfl hp,sum_const,card_powersetCard,nsmul_eq_mul,prize,ite_eq_left h,
      mul_one,mul_one]
    exact enough_spare hn _ hm
  · rw [prize,ite_eq_right h,mul_zero]
    exact sum_nonneg (fun _ _ => prize_nn _ _)

/-- Probability of a certificate after independent draws of oriented edges. -/
def chance (V : Type) [Fintype V] (m j : ℕ) := testMean m (prize (V:=V) j)

theorem chance_nn (V : Type) [Fintype V] (m j : ℕ) : 0 ≤ chance V m j := by
  unfold chance testMean
  rw [← last_avg]
  exact avg_nonneg fun _ => prize_nn _ _

private theorem placement_avg (hn : 12 ≤ Fintype.card V) (j : ℕ)
    (hm : 128*m ≤ Fintype.card V) :
    ((Fintype.card V:ℝ)/4)^4 / 24 * chance V m j ≤
      ∑ S ∈ univ.powersetCard 4, testMean m (fun z : Word V =>
        prize (j+1) ((S.powersetCard 2).val + z)) := by
  unfold chance testMean
  rw [← draws_sum,← draws_mul,← last_avg,← last_avg]
  apply avg_le
  intro ω
  exact many_placements hn j _ (by simpa [last_list])

/-- Mark and remove a four-clique. Every certified output has at most j+1 choices
of the mark. Every shorter certified word admits many placements for it. -/
theorem planting (hn : 12 ≤ Fintype.card V) (j : ℕ) (hm : 128*m ≤ Fintype.card V) :
    edgeMean V (m+6) 6 * (((Fintype.card V:ℝ)/4)^4 / 24 * chance V m j) ≤
      (j+1:ℝ) * chance V (m+6) (j+1) := by
  have h := draws_le (fun x : Graph V => multiplicity (j+1) (x.map key)) (m+6) 0
  rw [draws_sum,draws_mul,Nat.cast_succ] at h
  refine le_trans ?_ h
  refine (mul_le_mul_of_nonneg_left (placement_avg hn j hm)
    (by unfold edgeMean; positivity)).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro S hs
  have he : (S.powersetCard 2).card = 6 := by
    rw [card_powersetCard,(mem_powersetCard.mp hs).2]
    decide
  change _ ≤ testMean (m+6) (fun z => copyWeight (S.powersetCard 2) z * prize (j+1) z)
  rw [plant (valid_clique S) _ (by omega),he,Nat.add_sub_cancel]

end SparseColours.Tetra
