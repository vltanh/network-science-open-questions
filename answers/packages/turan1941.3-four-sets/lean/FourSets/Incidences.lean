module

public import FourSets.Packing
public import FourSets.Peeling

@[expose] public section

namespace FourSets

open Finset
variable {V W X T A B C D F S U : Pts} {E G H M R L : Fam} {x y z t b m k p : ℕ}

namespace Dual

private theorem sparse_overlap (hu : Uniform V (insert A (insert B M) ∪ G))
    (hd : Sparse V (insert A (insert B M) ∪ G))
    (h : Pairs M p) (hs : Disjoint M G) (ne : A ≠ B)
    (ha : A ∉ M ∪ G) (hb : B ∉ M ∪ G) (adj : Meets A B)
    (hm : Maximum (insert A (insert B M) ∪ G) (p+1))
    (hh : #(A \ support G) + #(B \ support G) ≤ 4) :
    #(A \ support G) + #(B \ support G) = 4 ∧
    ∃ f ∈ G, Meets A f ∧ Meets B f ∧ f ⊆ A ∪ B := by
  have a : A ∈ insert A (insert B M) ∪ G := by simp
  have b : B ∈ insert A (insert B M) ∪ G := by simp
  have se : Disjoint (A ∩ B) (support G) := by
    refine disjoint_left.mpr fun x hx hg => ?_
    obtain ⟨f,hf,hx'⟩ := in_support.mp hg
    exact disjoint_left.mp (hd.sep hu a b (mem_union_right _ hf) ne (by grind) (by grind))
      hx hx'
  have sd : Disjoint (A ∩ support G) (B ∩ support G) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact disjoint_left.mp se (mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_inter.mp hy).1⟩)
      (mem_inter.mp hx).2
  obtain ⟨x,hx,hy⟩ := adj
  have hₓ := disjoint_left.mp se (mem_inter.mpr ⟨hx,hy⟩)
  have nA := card_pos.mpr (show (A \ support G).Nonempty from ⟨x,mem_sdiff.mpr ⟨hx,hₓ⟩⟩)
  have nB := card_pos.mpr (show (B \ support G).Nonempty from ⟨x,mem_sdiff.mpr ⟨hy,hₓ⟩⟩)
  have ca := (hu _ a).2
  have cb := (hu _ b).2
  have ea := card_sdiff_add_card_inter A (support G)
  have eb := card_sdiff_add_card_inter B (support G)
  obtain ⟨y,hya⟩ := card_pos.mp (show 0 < #(A ∩ support G) by omega)
  obtain ⟨z,hzb⟩ := card_pos.mp (show 0 < #(B ∩ support G) by omega)
  obtain ⟨f,hf,hyf⟩ := in_support.mp (mem_inter.mp hya).2
  obtain ⟨g,hg,hzg⟩ := in_support.mp (mem_inter.mp hzb).2
  have maf : Meets A f := ⟨_,(mem_inter.mp hya).1,hyf⟩
  have mbg : Meets B g := ⟨_,(mem_inter.mp hzb).1,hzg⟩
  have same := no_path h hs ne ha hb hm hf hg maf mbg
  subst g
  have sub : A ∩ support G ∪ B ∩ support G ⊆ f := by
    intro w hw
    rcases mem_union.mp hw with hw|hw
    · obtain ⟨l,hl,hw'⟩ := in_support.mp (mem_inter.mp hw).2
      exact (no_path h hs ne ha hb hm hl hf ⟨_,(mem_inter.mp hw).1,hw'⟩ mbg) ▸ hw'
    · obtain ⟨l,hl,hw'⟩ := in_support.mp (mem_inter.mp hw).2
      exact (no_path h hs ne ha hb hm hf hl maf ⟨_,(mem_inter.mp hw).1,hw'⟩).symm ▸ hw'
  have cc := (hu _ (mem_union_right _ hf)).2
  have hc := card_le_card sub
  rw [card_union_of_disjoint sd] at hc
  have he := eq_of_subset_of_card_le sub (by rw [card_union_of_disjoint sd]; omega)
  exact ⟨by omega,f,hf,maf,mbg,by rw [← he]; grind⟩

theorem lower_sum (h : Pairs M p) (hu : Uniform V (M ∪ G)) (hd : Sparse V (M ∪ G))
    (hs : Disjoint M G) (hm : Maximum (M ∪ G) p) :
    4*p ≤ ∑ A ∈ M, #(A \ support G) := by
  induction h with
  | empty => simp
  | @cons M A B p adj ne ha hb h ih =>
    obtain ⟨ha',h'⟩ := disjoint_insert_left.mp hs
    obtain ⟨hb',hs'⟩ := disjoint_insert_left.mp h'
    have na : A ∉ M ∪ G := by simp [ha,ha']
    have nb : B ∉ M ∪ G := by simp [hb,hb']
    have hsub : M ∪ G ⊆ insert A (insert B M) ∪ G := by grind
    have hr := ih (fun _ he => hu _ (hsub he))
      (fun _ hx => (card_le_card (star_le hsub)).trans (hd _ hx))
      hs' (rest_max hm adj ne na nb)
    have hc : 4 ≤ #(A \ support G) + #(B \ support G) := by
      by_contra! hh
      have := (sparse_overlap hu hd h hs' ne na nb adj hm hh.le).1
      omega
    rw [sum_insert (by simp [ne,ha]),sum_insert hb]
    omega

theorem upper_sum (h : Pairs M p) (hu : Uniform V (M ∪ G)) (hd : Sparse V (M ∪ G))
    (hs : Disjoint M G) (hm : Maximum (M ∪ G) p) :
    (∑ A ∈ M, #(A \ support G)) + 8 * #G ≤ 2 * #V := by
  have hg : support G ⊆ V := by
    intro x hx
    obtain ⟨f,hf,hm⟩ := in_support.mp hx
    exact (hu _ (mem_union_right _ hf)).1 hm
  have he : (∑ A ∈ M, #(A \ support G)) = ∑ x ∈ V \ support G, #(star M x) := by
    conv_rhs =>
      simp only [star,card_filter]
      rw [sum_comm]
    apply sum_congr rfl
    intro f hf
    rw [← card_filter]
    have hv := (hu _ (mem_union_left _ hf)).1
    congr 1
    ext; simp; grind
  have ht : ∀ x ∈ V \ support G, #(star M x) ≤ 2 := fun _ hx =>
    (card_le_card (star_le subset_union_left)).trans (hd _ (mem_sdiff.mp hx).1)
  have hl := sum_le_sum ht
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at hl
  have hv := card_sdiff_add_card_eq_card hg
  rw [free_count hu h hs hm] at hv
  rw [he]
  omega


def Sharp (V : Pts) (E : Fam) : Prop :=
  ∀ T, Covers T E → #V + 2 * #E ≤ 6 * #T

theorem sparse_CM (hu : Uniform V E) (hd : Sparse V E) :
    ∃ T, Covers T E ∧ 6 * #T ≤ #V + 2 * #E := by
  obtain ⟨M,G,p,h,hs,rfl,hm⟩ := packing E
  obtain ⟨T,ht,hT⟩ := h.cover
  obtain ⟨S,hh,hS⟩ := single_cover (show Uniform V G from fun _ he => hu _ (mem_union_right _ he))
  refine ⟨_,ht.union hh,?_⟩
  have := lower_sum h hu hd hs hm
  have := upper_sum h hu hd hs hm
  have := card_union_le T S
  rw [card_union_of_disjoint hs,h.number]
  omega

/-- Saturation at a specified pair in a maximum packing. -/
theorem front (hu : Uniform V (insert A (insert B M) ∪ G))
    (hd : Sparse V (insert A (insert B M) ∪ G))
    (h : Pairs M p) (hs : Disjoint M G) (ne : A ≠ B)
    (ha : A ∉ M ∪ G) (hb : B ∉ M ∪ G) (adj : Meets A B)
    (hm : Maximum (insert A (insert B M) ∪ G) (p+1))
    (he : Sharp V (insert A (insert B M) ∪ G)) :
    ∃ f ∈ G, Meets A f ∧ Meets B f ∧ f ⊆ A ∪ B := by
  have hsub : M ∪ G ⊆ insert A (insert B M) ∪ G := by grind
  have hr := lower_sum h (fun _ hf => hu _ (hsub hf))
    (fun _ hx => (card_le_card (star_le hsub)).trans (hd _ hx))
    hs (rest_max hm adj ne ha hb)
  have hp := Pairs.cons adj ne (by grind) (by grind) h
  have sep : Disjoint (insert A (insert B M)) G := by
    simp only [disjoint_insert_left]
    grind
  have hl := upper_sum hp hu hd sep hm
  rw [sum_insert (show A ∉ insert B M by grind), sum_insert (show B ∉ M by grind)] at hl
  obtain ⟨T,ht,hT⟩ := hp.cover
  obtain ⟨S,hh,hS⟩ := single_cover (show Uniform V G from fun _ hf => hu _ (mem_union_right _ hf))
  have h₀ := he _ (ht.union hh)
  rw [card_union_of_disjoint sep,hp.number] at h₀
  have := card_union_le T S
  exact (sparse_overlap hu hd h hs ne ha hb adj hm (by omega)).2

end Dual

theorem chvatal_mcdiarmid : ChvatalMcDiarmid := by
  intro V
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    intro E hu
    by_cases h : Dual.Sparse V E
    · exact Dual.sparse_CM hu h
    unfold Dual.Sparse at h
    push Not at h
    obtain ⟨x,hx,h₃⟩ := h
    have hv := card_erase_add_one hx
    have he := core_single E x
    have hu' := core_uniform (S := {x}) hu
    rw [sdiff_singleton_eq_erase] at hu'
    obtain ⟨T,ht,hb⟩ := ih _ (erase_ssubset hx) _ hu'
    have hs := card_union_le T {x}
    rw [card_singleton] at hs
    exact ⟨_,covers_lift ht,by omega⟩

end FourSets
