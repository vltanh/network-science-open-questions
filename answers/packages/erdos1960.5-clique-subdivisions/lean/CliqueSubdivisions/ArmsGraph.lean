module

public import CliqueSubdivisions.ArmsCount

@[expose] public section

namespace CliqueSubdivisions.Arms

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Simplicity

variable {D k m n s u : ℕ}

lemma bad_total (D : ℕ) {A : Finset (Fin n)} (hm : 2*m = 2*A.card+u) :
    (∑ x : ListX A.card u, if total x = u then badCount D m A x else 0) =
    ∑ w ∈ words A.card m, bit (Bad D A (readEdges A w)) := by
  have hsum (x : ListX A.card u) :
      (if total x = u then badCount D m A x else 0) =
      ∑ w : Word A.card m, bit (total x = u ∧ Meets w x ∧ BadWord D A w) := by
    by_cases hx : total x = u
    · simp [hx,badCount]
    simp [hx,bit]
  simp_rw [hsum]
  rw [sum_comm,words,sum_filter]
  apply sum_congr rfl
  intro w _
  by_cases he : Eligible w
  · obtain ⟨x,hx,hw⟩ := list_of_word hm he.2
    rw [sum_eq_single x,ite_eq_left he]
    · simp [hx,hw,BadWord,he.1]
    · intro y _ hy
      exact bit_no fun h => hy (funext fun i =>
        Fin.ext (Nat.add_right_cancel ((h.2.1 i).symm.trans (hw i))))
    simp
  rw [ite_eq_right he]
  apply sum_eq_zero
  intro x _
  apply bit_no
  rintro ⟨_,h,h'⟩
  exact he ⟨h'.1,fun i => by rw [h i]; omega⟩

lemma bad_edges (D m : ℕ) (A : Finset (Fin n)) :
    (∑ w ∈ words A.card m, bit (Bad D A (readEdges A w))) =
      ((m.factorial : ℝ) * 2^m) * ∑ T ∈ legal A m, bit (Bad D A T) := by
  have ht (w : Word A.card m) (hw : w ∈ words A.card m) : readEdges A w ∈ legal A m :=
    (realized_eligible (read_realizes (mem_filter.mp hw).2.1)).mp (mem_filter.mp hw).2
  rw [← sum_fiberwise_of_maps_to ht,mul_sum]
  apply sum_congr rfl
  intro T hT
  rw [sum_congr rfl (g := fun _ => bit (Bad D A T)) (fun w hw => by
    rw [(mem_filter.mp hw).2]),sum_const,nsmul_eq_mul,realization_card hT]
  push_cast
  rfl

lemma legal_bound (hD : 4 ≤ D) (hk : 65536*(D+1)^4 ≤ k) (hu : k^7 ≤ u)
    {A : Finset (Fin n)} (hm : 2*m = 2*A.card+u) (hs : 32 ≤ A.card)
    (hu' : 160*(D+1)*u ≤ A.card) :
    mass (legal A m) (Bad D A) ≤ (legal A m).card * (16*risk D k) := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < m.factorial * 2^m by positivity)
  rw [← mass_eq,← bad_edges,← bad_total D hm,← mul_assoc,← total_words,← words_total hm]
  unfold simpleTotal
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  by_cases ht : total x = u
  · rw [number,ite_eq_left ht,ite_eq_left ht]
    exact bad_ratio hD hk hu ht hm hs hu'
  simp [number,ht]

def failed (D k : ℕ) (S : EdgeSet n) :=
  routeEligible D k S ∧ ¬ ∃ L, Nonempty (Router (host S) (D+1) L)

lemma bucket_bound (hD : 4 ≤ D) (hk : 65536*(D+1)^4 ≤ k) (S : EdgeSet n) :
    mass (bucket S) (failed D k) ≤ (bucket S).card * (16*risk D k) := by
  by_cases h : ∃ T ∈ bucket S, failed D k T
  · obtain ⟨T,hT,⟨hu,hs,hu',_,_⟩,_⟩ := h
    have he := (bucket_mem _ _).mp hT
    have hm := profile_eq T
    change 2*size T = 2*(verts T).card + coreSurplus T at hm
    have ha : verts T = verts S := congrArg Prod.fst he
    rw [ha,show size T = size S from congrArg (·.2.1) he] at hm
    rw [bucket_total]
    refine le_trans ?_ (legal_bound hD hk hu hm (ha ▸ hs) (ha ▸ hu'))
    have horiz (U : EdgeSet n) (hU : U ∈ bucket S) :
        within (verts S) U ∪ outside (verts S) S = U := by
      have hh := (bucket_mem _ _).mp hU
      rw [← show outside (verts U) U = outside (verts S) S from congrArg (·.2.2) hh,
        ← show verts U = verts S from congrArg Prod.fst hh]
      exact split_graph _ _
    unfold mass
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (within (verts S))
    · intro U hU
      obtain ⟨hU,⟨_,_,_,hb,hb'⟩,hf⟩ := mem_filter.mp hU
      have hh := (bucket_mem _ _).mp hU
      have he' : verts U = verts S := congrArg Prod.fst hh
      refine mem_filter.mpr ⟨?_,U,he',rfl,hb,hb',hf⟩
      rw [← he',← show size U = size S from congrArg (·.2.1) hh]
      exact within_legal U
    intro U hU V hV hUV
    exact (horiz U (mem_filter.mp hU).1).symm.trans ((congrArg
      (· ∪ outside (verts S) S) hUV).trans (horiz V (mem_filter.mp hV).1))
  rw [mass_zero (fun T hT hf => h ⟨T,hT,hf⟩)]
  exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) (risk_nonneg D k))

lemma average_mass {w : EdgeSet n → ℝ} (hc : ∀ S T, S.card = T.card → w S = w T)
    (E : EdgeSet n → Prop) :
    prob w E = ∑ S, w S * (mass (bucket S) E / (bucket S).card) := by
  have hf (U : Finset (EdgeSet n)) : (univ.filter fun T => T ∈ U) = U := by ext; simp
  calc
    _ = ∑ S, ∑ T, if T ∈ bucket S then w T * bit (E S) / (bucket T).card else 0 := by
      apply sum_congr rfl
      intro S _
      rw [← sum_filter,hf,sum_eq_card_nsmul (b := w S * bit (E S) / (bucket S).card),
        nsmul_eq_mul,mul_div_cancel₀ _ (bucket_pos S).ne']
      · by_cases he : E S <;> simp [he,bit]
      intro T ht
      rw [hc T S (bucket_size ht),bucket_eq ht]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro T _
      have he (S : EdgeSet n) : T ∈ bucket S ↔ S ∈ bucket T := by
        rw [bucket_mem,bucket_mem,eq_comm]
      rw [← mass_eq]
      simp only [he,← sum_filter,hf,div_eq_mul_inv,← sum_mul,← mul_sum,mul_assoc]

lemma finite_routing (hD : 4 ≤ D) (hk : 65536*(D+1)^4 ≤ k) (w : EdgeSet n → ℝ)
    (hw : ∀ S, 0 ≤ w S) (hw₁ : ∑ S, w S = 1)
    (hc : ∀ S T, S.card = T.card → w S = w T) :
    prob w (failed D k) ≤ 16*risk D k := by
  rw [average_mass hc]
  calc
    _ ≤ ∑ S, w S * (16*risk D k) := by
      apply sum_le_sum
      intro S _
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (bucket_pos S)).mpr
        ((bucket_bound hD hk S).trans_eq (mul_comm _ _))) (hw S)
    _ = _ := by rw [← sum_mul,hw₁,one_mul]

end

end CliqueSubdivisions.Arms
