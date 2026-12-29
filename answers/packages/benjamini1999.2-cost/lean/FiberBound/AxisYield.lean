module

public import FiberBound.AxisSpoke

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Axis

namespace Track

open Triple Lists

open Token

def edges (n : ℕ) (z : Words) (j : ℕ) (d h : Bool) :=
  (armSlots n z j d h).card *
    (slots A₀ (segment n z hub) (turn (spoke z j d h)).1).card

lemma edge_unit {n j : ℕ} (z : Words) (hj : j < n) (d : Bool) :
    2 + 2*occ n j ≤ edges n z j d true + edges n z j d false := by
  rw [edges,edges,to_pair,to_axis]
  have hh := Nat.mul_le_mul (leaf_slots z hj d) (pair_slots z hj d)
  rw [one_mul] at hh
  exact Nat.add_le_add hh (Nat.mul_le_mul (pair_slots z hj d) (axis_slots n j z))

lemma many_edges (n : ℕ) (z : Words) :
    16*(n-1) ≤ edgeCount A₀ (segment n z hub) z := by
  let S := (range n) ×ˢ (univ : Finset (Bool × Bool))
  let D := S.image fun p => spoke z p.1 p.2.1 p.2.2
  have hd : D ⊆ gates A₀ (segment n z hub) z := by
    intro e he
    obtain ⟨⟨j,d,h⟩,hm,rfl⟩ := mem_image.mp he
    exact arm_in z (mem_range.mp (mem_product.mp hm).1) d h
  rw [edgeCount]
  apply le_trans _ (sum_le_sum_of_subset hd)
  rw [sum_image (spoke_inj z).injOn]
  change 16 * (n-1) ≤ ∑ p ∈ S, edges n z p.1 p.2.1 p.2.2
  rw [sum_product]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  have hh : 16*(n-1) ≤ ∑ j ∈ range n, ((2+2*occ n j)+(2+2*occ n j)) := by
    rw [sum_add_distrib,sum_add_distrib,←mul_sum,occ_sum,sum_const,smul_eq_mul,card_range]
    omega
  exact hh.trans (sum_le_sum fun j hj =>
    Nat.add_le_add (edge_unit z (mem_range.mp hj) true) (edge_unit z (mem_range.mp hj) false))

def weight (q : Token) : ℝ := if q = hub then 32/7 else 6

lemma hub_mean {n : ℕ} (hn : 0 < n) (z : Words) :
    weight hub * (1 - 1/(n:ℝ)) ≤ meanCell (induced (adjacent A₀)) (segment n z hub) := by
  have hc : (segment n z hub).card ≤ 7*n := by
    refine le_trans card_image_le ?_
    rw [card_product,count_hub,card_range]
  have hp : 0 < ((segment n z hub).card:ℝ) :=
    by exact_mod_cast card_pos.mpr (show (segment n z hub).Nonempty from
      ⟨_,member (z:=z) (q:=hub) (t:=hub) (token_in.mpr rfl) hn⟩)
  rw [meanCell,total_edges _ _ z,le_div_iff₀ hp,weight,ite_eq_left rfl]
  have he : 16*((n:ℝ)-1) ≤ edgeCount A₀ (segment n z hub) z := by
    rw [←Nat.cast_one (R:=ℝ),←Nat.cast_sub hn]
    exact_mod_cast many_edges n z
  have hc' : ((segment n z hub).card : ℝ) ≤ 7*(n:ℝ) := by exact_mod_cast hc
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp' : 0 ≤ 1 - 1/(n:ℝ) :=
    sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  apply le_trans (mul_le_mul_of_nonneg_left hc' (by positivity))
  rw [show 32/7*(1-1/(n:ℝ))*(7*n) = 32*((n:ℝ)-1) from by field_simp]
  linarith

lemma expected {n : ℕ} [NeZero n] (s : State n) :
    weight (baseToken s.1) * (1 - 1/(n:ℝ)) ≤ average (classes s) degree := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [average_degree _ (partition s),classes,at_origin]
  by_cases h : baseToken s.1 = hub
  · rw [h]
    exact hub_mean hn _
  have hg : baseToken (baseToken s.1) = baseToken s.1 := by cases s.1 <;> rfl
  rw [is_array hg h,weight,ite_eq_right h]
  have he := Rows.array_mean (start s origin) hn
    (show A₀.Nonempty from ⟨0,by simp [A₀]⟩) (Subset.refl A₀)
  norm_num [A₀] at he ⊢
  exact he

lemma sum_weight : (∑ t : Token, weight (baseToken t)) = 104 := by
  rw [←sum_filter_add_sum_filter_not univ (fun t => baseToken t = hub)]
  have hh : ∑ t ∈ tokens hub, weight (baseToken t) = 7*(32/7 : ℝ) := by
    rw [sum_congr (g:=fun _ => (32/7:ℝ)) rfl
      (fun t ht => by rw [weight,ite_eq_left (token_in.mp ht)])]
    rw [sum_const,nsmul_eq_mul,count_hub]
    norm_num
  have hn : ∑ t ∈ univ.filter (fun t => baseToken t ≠ hub), weight (baseToken t) =
      (12:ℝ)*6 := by
    rw [sum_congr (g:=fun _ => (6:ℝ)) rfl
      (fun t ht => by rw [weight,ite_eq_right (mem_filter.mp ht).2])]
    rw [sum_const,nsmul_eq_mul,count_other]
    norm_num
  change (∑ t ∈ tokens hub, weight (baseToken t)) +
    (∑ t ∈ univ.filter (fun t => baseToken t ≠ hub), weight (baseToken t)) = _
  rw [hh,hn]
  norm_num

lemma guarantee (n : ℕ) [NeZero n] :
    104/19*(1-1/(n:ℝ)) ≤ outcome (classes (n:=n)) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let : Nonempty Token := ⟨hub⟩
  rw [outcome,←balance invariant degree_local,le_div_iff₀ (by positivity)]
  apply le_trans _ (sum_le_sum (s:=univ) (fun s _ => expected (s:State n)))
  rw [←sum_mul,Fintype.sum_prod_type]
  simp only [sum_const,nsmul_eq_mul,card_univ,ZMod.card,←mul_sum,sum_weight,
    State,Fintype.card_prod,count_all]
  push_cast
  exact le_of_eq (by ring)

end Track

/-- Companion Proposition 28 `prop:trackLower`.
The explicit permutation action gives periodic laws approaching 104/19. -/
theorem trackLower (n : ℕ) (hn : 0 < n) :
    let A : Finset ℕ := {0,1,3}
    ∃ b ∈ Virtual.periodic (adjacent A) frame, 104/19*(1-1/(n:ℝ)) ≤ b := by
  let : NeZero n := ⟨hn.ne'⟩
  let : Nonempty Track.Token := ⟨Track.Token.hub⟩
  exact ⟨_,Lists.realizes (Track.invariant (n:=n)),Track.guarantee n⟩

end Axis

end FiberBound
