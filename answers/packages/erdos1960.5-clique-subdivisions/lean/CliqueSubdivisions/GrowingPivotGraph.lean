module

public import CliqueSubdivisions.GrowingPivotRating

@[expose] public section

namespace CliqueSubdivisions.GrowingPivot

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Arms Simplicity Pivot

variable {m n D B b k u : ℕ} {A : Finset (Fin n)} {L : ℝ}

lemma legal_charge (hD : 4 ≤ D) (hb : b ≤ B)
    (hk : 65536*(max D B+1)^4 ≤ k) (hu : k^7 ≤ u) (hm : 2*m = 2*A.card+u)
    (hl : 0 ≤ L) (hL : slots m ≤ L*u) (hs : 32 ≤ A.card) (hu' : 160*(D+1)*u ≤ A.card) :
    ∑ T ∈ legal A m, penalty D B b A T ≤ (legal A m).card * fee D B b k L := by
  have he := sum_le_sum (s := univ) (fun v _ => shuffle_bound hD hb hk hu hm hl hL hs hu' v)
  rw [sum_shuffle (rating D B b A),← sum_mul,sum_shuffle (fun w => bit (Eligible w)),mul_assoc] at he
  have hr := le_of_mul_le_mul_left he (show 0 < (Fintype.card (Shuffle m):ℝ) by positivity)
  have hw : (∑ v : Word A.card m, bit (Eligible v)) = ((words A.card m).card:ℝ) := by
    rw [mass_eq]
    rfl
  rw [hw,total_words,mul_assoc] at hr
  have hr' : (∑ v : Word A.card m, rating D B b A v) =
      m.factorial * (2:ℝ)^m * ∑ T ∈ legal A m, penalty D B b A T := by
    have ht (w : Word A.card m) (hw : w ∈ words A.card m) : readEdges A w ∈ legal A m :=
      (realized_eligible (read_realizes (mem_filter.mp hw).2.1)).mp (mem_filter.mp hw).2
    unfold rating
    rw [← sum_filter,← words,← sum_fiberwise_of_maps_to ht,mul_sum]
    apply sum_congr rfl
    intro T hT
    rw [sum_congr rfl (g := fun _ => penalty D B b A T) (fun w hw => by
      rw [(mem_filter.mp hw).2]),sum_const,nsmul_eq_mul,realization_card hT]
    push_cast
    rfl
  rw [hr'] at hr
  exact le_of_mul_le_mul_left hr (by positivity)

def charge (D B b k : ℕ) (L : ℝ) (S : EdgeSet n) : ℝ :=
  if good D B k L S ∧ missing D B b S then (pivots (hubs D b) S).card else 0

lemma charge_le (D B b k : ℕ) (L : ℝ) (S : EdgeSet n) :
    charge D B b k L S ≤ penalty D B b (verts S) (within (verts S) S) := by
  unfold charge penalty
  by_cases hh : hubs D b S
  · split
    · rename_i he
      obtain ⟨⟨_,_,_,_,hl,hn⟩,hf⟩ := he
      have h : possible D B b (verts S) (within (verts S) S) := by
        obtain ⟨R,hR,H,hH,hd,hb,hf⟩ := hf
        exact ⟨⟨R,hR,H,hH,hd,hb,fun ho => hf (occurs_mono _ (filter_subset _ _) ho)⟩,
          S,rfl,rfl,hh,hl,hn⟩
      rw [ite_eq_left h]
      exact Nat.cast_le.mpr (card_le_card (internal_pivots _ _ _))
    split <;> positivity
  have hz : pivots (hubs D b) S = ∅ := by simp [pivots,hh]
  rw [hz,card_empty,Nat.cast_zero,ite_self]
  split <;> positivity

lemma bucket_charge (hD : 4 ≤ D) (hb : b ≤ B)
    (hk : 65536*(max D B+1)^4 ≤ k) (hl : 0 ≤ L) (S : EdgeSet n) :
    ∑ T ∈ bucket S, charge D B b k L T ≤ (bucket S).card * fee D B b k L := by
  by_cases h : ∃ T ∈ bucket S, good D B k L T
  · obtain ⟨T,hT,hu,hs,hu',hL,_⟩ := h
    have he := (bucket_mem _ _).mp hT
    have ha : verts T = verts S := congrArg Prod.fst he
    have hm := profile_eq T
    change 2*size T = 2*(verts T).card + coreSurplus T at hm
    rw [ha,show size T = size S from congrArg (·.2.1) he] at hm
    rw [show size T = size S from congrArg (·.2.1) he] at hL
    rw [bucket_total]
    refine le_trans ?_ (legal_charge hD hb hk hu hm hl hL (ha ▸ hs) (ha ▸ hu'))
    have horiz (U : EdgeSet n) (hU : U ∈ bucket S) :
        within (verts S) U ∪ outside (verts S) S = U := by
      have hh := (bucket_mem _ _).mp hU
      rw [← show outside (verts U) U = outside (verts S) S from congrArg (·.2.2) hh,
        ← show verts U = verts S from congrArg Prod.fst hh]
      exact split_graph _ _
    refine sum_le_sum_of_injOn (within (verts S)) ?_ ?_ ?_ ?_
    · intro U hU V hV hUV
      exact (horiz _ hU).symm.trans ((congrArg
        (· ∪ outside (verts S) S) hUV).trans (horiz _ hV))
    · intro U hU
      obtain ⟨V,hV,rfl⟩ := mem_image.mp hU
      have hh := (bucket_mem _ _).mp hV
      rw [← show verts V = verts S from congrArg Prod.fst hh,
        ← show size V = size S from congrArg (·.2.1) hh]
      exact within_legal _
    · intro V hV
      rw [← show verts V = verts S from congrArg Prod.fst ((bucket_mem _ _).mp hV)]
      exact charge_le _ _ _ _ _ _
    intro _ _ _
    unfold penalty
    split <;> positivity
  have he (T : EdgeSet n) (hT : T ∈ bucket S) : charge D B b k L T = 0 :=
    ite_eq_right fun h' => h ⟨T,hT,h'.1⟩
  rw [sum_eq_zero he]
  exact mul_nonneg (by positivity) (fee_nonneg _ _ _ _ hl)

/-- Expected pivotal count restricted to suitable graphs with a missing target. -/
lemma finite_charge (hD : 4 ≤ D) (hb : b ≤ B)
    (hk : 65536*(max D B+1)^4 ≤ k) (hl : 0 ≤ L)
    (w : EdgeSet n → ℝ) (hw : ∀ S, 0 ≤ w S) (hw₁ : ∑ S, w S = 1)
    (hc : ∀ S T, S.card = T.card → w S = w T) :
    ∑ S, w S * charge D B b k L S ≤ fee D B b k L := by
  rw [average_charge hc]
  calc
    _ ≤ ∑ S, w S * fee D B b k L := by
      apply sum_le_sum
      intro S _
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (bucket_pos S)).mpr
        ((bucket_charge hD hb hk hl S).trans_eq (mul_comm _ _))) (hw S)
    _ = _ := by rw [← sum_mul,hw₁,one_mul]

end

end CliqueSubdivisions.GrowingPivot
