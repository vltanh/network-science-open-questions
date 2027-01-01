module

public import CliqueSubdivisions.PivotRating
public import CliqueSubdivisions.Hit

/-! Average the first moment over slot words, then over exterior completions
with the same core vertex set and internal edge count. -/

@[expose] public section

namespace CliqueSubdivisions.Pivot

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Arms Simplicity

variable {m n R D k u : ℕ} {H : SimpleGraph (Fin R)} {A : Finset (Fin n)}
    {L : ℝ}

lemma sum_shuffle (w : Word A.card m → ℝ) :
    (∑ v, ∑ π : Shuffle m, w (v ∘ π.symm)) = Fintype.card (Shuffle m) * ∑ v, w v := by
  have he (π : Shuffle m) : (∑ v, w (v ∘ π.symm)) = ∑ v, w v :=
    Fintype.sum_equiv (Equiv.arrowCongr π (Equiv.refl (Fin A.card))) _ _ (fun _ => rfl)
  rw [sum_comm]
  simp only [he,sum_const,card_univ,nsmul_eq_mul]

lemma legal_charge (hH : ∀ i, 2 ≤ deg H i) (hd : ∀ i, deg H i ≤ D) (hD : 4 ≤ D)
    (hk : 65536*(max D R+1)^4 ≤ k) (hu : k^7 ≤ u) (hm : 2*m = 2*A.card+u)
    (hl : 0 ≤ L) (hL : slots m ≤ L*u) (hs : 32 ≤ A.card) (hu' : 160*(D+1)*u ≤ A.card) :
    ∑ T ∈ legal A m, penalty H D A T ≤ (legal A m).card * fee H D k L := by
  have hb := sum_le_sum (s := univ) (fun v _ => shuffle_bound hH hd hD hk hu hm hl hL hs hu' v)
  rw [sum_shuffle (rating H D A),← sum_mul,sum_shuffle (fun w => bit (Eligible w)),mul_assoc] at hb
  have hr := le_of_mul_le_mul_left hb (show 0 < (Fintype.card (Shuffle m):ℝ) by positivity)
  have hw : (∑ v : Word A.card m, bit (Eligible v)) = ((words A.card m).card:ℝ) := by
    rw [mass_eq]
    rfl
  rw [hw,total_words,mul_assoc] at hr
  have hr' : (∑ v : Word A.card m, rating H D A v) =
      m.factorial * (2:ℝ)^m * ∑ T ∈ legal A m, penalty H D A T := by
    have ht (w : Word A.card m) (hw : w ∈ words A.card m) : readEdges A w ∈ legal A m :=
      (realized_eligible (read_realizes (mem_filter.mp hw).2.1)).mp (mem_filter.mp hw).2
    unfold rating
    rw [← sum_filter,← words,← sum_fiberwise_of_maps_to ht,mul_sum]
    apply sum_congr rfl
    intro T hT
    rw [sum_congr rfl (g := fun _ => penalty H D A T) (fun w hw => by
      rw [(mem_filter.mp hw).2]),sum_const,nsmul_eq_mul,realization_card hT]
    push_cast
    rfl
  rw [hr'] at hr
  exact le_of_mul_le_mul_left hr (by positivity)

def good (D R k : ℕ) (L : ℝ) (S : EdgeSet n) :=
  k^7 ≤ coreSurplus S ∧ 32 ≤ coreSize S ∧ 160*(D+1)*coreSurplus S ≤ coreSize S ∧
    slots (size S) ≤ L * coreSurplus S ∧ hubs (D-1) (2*R) S ∧ ¬ hubs (D+1) 1 S

def charge (H : SimpleGraph (Fin R)) (D k : ℕ) (L : ℝ) (S : EdgeSet n) : ℝ :=
  if good D R k L S ∧ ¬ occurs H S then (pivots (hubs D (demand H D)) S).card else 0

lemma internal_hubs {D b : ℕ} {S : EdgeSet n} (hb : hubs D b S) :
    hubs D b (within (verts S) S) := by
  have ht := (mem_filter.mp (within_legal S)).2.2.2
  refine le_trans hb (card_le_card ?_)
  intro x hx
  obtain ⟨hx,hd⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨subset_core ht hx,?_⟩
  have he := internal_neighbors (verts S) S hx
  exact hd.trans (he ▸ (card_le_card (nbr_mono le_rfl (subset_core ht) x)))

lemma internal_pivots (D b : ℕ) (S : EdgeSet n) :
    pivots (hubs D b) S ⊆ pivots (hubs D b) (within (verts S) S) := by
  intro f hf
  obtain ⟨_,hp,hn⟩ := mem_filter.mp hf
  have hi := internal_hubs hp
  refine mem_filter.mpr ⟨?_,hi,fun h => hn (hubs_mono D b (erase_subset_erase _
    (filter_subset _ _)) h)⟩
  by_contra h
  exact hn (hubs_mono D b (subset_erase.mpr ⟨filter_subset _ _,h⟩) hi)

lemma charge_le (H : SimpleGraph (Fin R)) (D k : ℕ) (L : ℝ) (S : EdgeSet n) :
    charge H D k L S ≤ penalty H D (verts S) (within (verts S) S) := by
  unfold charge penalty
  by_cases hh : hubs D (demand H D) S
  · split
    · rename_i he
      obtain ⟨⟨_,_,_,_,hl,hn⟩,hf⟩ := he
      have h : possible H D (verts S) (within (verts S) S) :=
        ⟨fun ho => hf (occurs_mono _ (filter_subset _ _) ho),S,rfl,rfl,hh,hl,hn⟩
      rw [ite_eq_left h]
      exact Nat.cast_le.mpr (card_le_card (internal_pivots _ _ _))
    split <;> positivity
  have hz : pivots (hubs D (demand H D)) S = ∅ := by simp [pivots,hh]
  rw [hz,card_empty,Nat.cast_zero,ite_self]
  split <;> positivity

lemma bucket_charge (hH : ∀ i, 2 ≤ deg H i) (hd : ∀ i, deg H i ≤ D) (hD : 4 ≤ D)
    (hk : 65536*(max D R+1)^4 ≤ k) (hl : 0 ≤ L) (S : EdgeSet n) :
    ∑ T ∈ bucket S, charge H D k L T ≤ (bucket S).card * fee H D k L := by
  by_cases h : ∃ T ∈ bucket S, good D R k L T
  · obtain ⟨T,hT,hu,hs,hu',hL,_⟩ := h
    have he := (bucket_mem _ _).mp hT
    have ha : verts T = verts S := congrArg Prod.fst he
    have hm := profile_eq T
    change 2*size T = 2*(verts T).card + coreSurplus T at hm
    rw [ha,show size T = size S from congrArg (·.2.1) he] at hm
    rw [show size T = size S from congrArg (·.2.1) he] at hL
    rw [bucket_total]
    refine le_trans ?_ (legal_charge hH hd hD hk hu hm hl hL (ha ▸ hs) (ha ▸ hu'))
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
      exact charge_le _ _ _ _ _
    intro _ _ _
    unfold penalty
    split <;> positivity
  have he (T : EdgeSet n) (hT : T ∈ bucket S) : charge H D k L T = 0 :=
    ite_eq_right fun h' => h ⟨T,hT,h'.1⟩
  rw [sum_eq_zero he]
  exact mul_nonneg (by positivity) (fee_nonneg _ _ _ hl)

lemma average_charge {w : EdgeSet n → ℝ} (hc : ∀ S T, S.card = T.card → w S = w T)
    (f : EdgeSet n → ℝ) :
    ∑ S, w S * f S = ∑ S, w S * ((∑ T ∈ bucket S, f T) / (bucket S).card) := by
  have hf (U : Finset (EdgeSet n)) : (univ.filter fun T => T ∈ U) = U := by ext; simp
  calc
    _ = ∑ S, ∑ T, if T ∈ bucket S then w T * f S / (bucket T).card else 0 := by
      apply sum_congr rfl
      intro S _
      rw [← sum_filter,hf,sum_eq_card_nsmul (b := w S * f S / (bucket S).card),
        nsmul_eq_mul,mul_div_cancel₀ _ (bucket_pos S).ne']
      intro T ht
      rw [hc T S (bucket_size ht),bucket_eq ht]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro T _
      have he (S : EdgeSet n) : T ∈ bucket S ↔ S ∈ bucket T := by
        rw [bucket_mem,bucket_mem,eq_comm]
      simp only [he,← sum_filter,hf,div_eq_mul_inv,← sum_mul,← mul_sum,mul_assoc]

/-- Expected pivotal count restricted to suitable graphs with no target subdivision. -/
lemma finite_charge (hH : ∀ i, 2 ≤ deg H i) (hd : ∀ i, deg H i ≤ D) (hD : 4 ≤ D)
    (hk : 65536*(max D R+1)^4 ≤ k) (hl : 0 ≤ L)
    (w : EdgeSet n → ℝ) (hw : ∀ S, 0 ≤ w S) (hw₁ : ∑ S, w S = 1)
    (hc : ∀ S T, S.card = T.card → w S = w T) :
    ∑ S, w S * charge H D k L S ≤ fee H D k L := by
  rw [average_charge hc]
  calc
    _ ≤ ∑ S, w S * fee H D k L := by
      apply sum_le_sum
      intro S _
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (bucket_pos S)).mpr
        ((bucket_charge hH hd hD hk hl S).trans_eq (mul_comm _ _))) (hw S)
    _ = _ := by rw [← sum_mul,hw₁,one_mul]

end

end CliqueSubdivisions.Pivot
