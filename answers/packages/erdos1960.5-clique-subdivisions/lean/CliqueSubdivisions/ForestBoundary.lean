module

public import CliqueSubdivisions.ForestBranching

/-! Split the edge set along disjoint vertex sets. When each vertex on the free
side has at most one neighbour on the other side, the crossing edges inject into
functions from the marked free vertices to the opposite vertices. -/

@[expose] public section

namespace CliqueSubdivisions.Forest

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Simplicity

variable {n : ℕ} {A V J : Finset (Fin n)} {S T : EdgeSet n}

/-- Edges outside both induced graphs. -/
def boundary (A V : Finset (Fin n)) (S : EdgeSet n) :=
  S \ (within A S ∪ within V S)

/-- Vertices of V with a neighbour in A. -/
def marks (A V : Finset (Fin n)) (S : EdgeSet n) :=
  V.filter (fun v => ∃ u ∈ A, (host S).Adj v u)

/-- Each vertex of V has at most one neighbour in A. -/
def sparse (A V : Finset (Fin n)) (S : EdgeSet n) :=
  ∀ v ∈ V, (nbr (host S) A v).card ≤ 1

lemma mark_iff {v : Fin n} : v ∈ marks A V S ↔ v ∈ V ∧ ∃ u ∈ A, (host S).Adj v u :=
  mem_filter

lemma other_unique (h : sparse A V S) {v u u' : Fin n} (hv : v ∈ V) (hu : u ∈ A)
    (hu' : u' ∈ A) (ha : (host S).Adj v u) (ha' : (host S).Adj v u') : u = u' :=
  card_le_one.mp (h v hv) _ ((nbr_mem _ _ _ _).mpr ⟨hu,ha⟩)
    _ ((nbr_mem _ _ _ _).mpr ⟨hu',ha'⟩)

lemma within_disjoint (hd : Disjoint A V) (S : EdgeSet n) :
    Disjoint (within A S) (within V S) := by
  apply disjoint_left.mpr
  intro e he hf
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (ends e).card by rw [ends_card]; omega)
  exact disjoint_left.mp hd ((mem_filter.mp he).2 hx) ((mem_filter.mp hf).2 hx)

lemma boundary_make (hd : Disjoint A V) {e : Label n} (he : e ∈ S)
    {v u : Fin n} (hv : v ∈ V) (hu : u ∈ A) (heq : ends e = {v,u}) :
    e ∈ boundary A V S := by
  refine mem_sdiff.mpr ⟨he,?_⟩
  intro hm
  rcases mem_union.mp hm with h | h
  · exact disjoint_left.mp hd ((mem_filter.mp h).2 (show v ∈ ends e by rw [heq]; simp)) hv
  exact disjoint_left.mp hd hu ((mem_filter.mp h).2 (show u ∈ ends e by rw [heq]; simp))

lemma boundary_ends (hin : Inside (A ∪ V) S) {e : Label n} (he : e ∈ boundary A V S) :
    ∃ v ∈ V, ∃ u ∈ A, ends e = {v,u} := by
  obtain ⟨he,hn⟩ := mem_sdiff.mp he
  obtain ⟨v,u,_,heq⟩ := card_eq_two.mp (ends_card e)
  have h := hin e he
  rw [heq] at h
  obtain ⟨hv,hu⟩ : v ∈ A ∪ V ∧ u ∈ A ∪ V := by simpa [insert_subset_iff] using h
  rcases mem_union.mp hv with hv|hv <;> rcases mem_union.mp hu with hu|hu
  · exact (hn (mem_union_left _ (mem_filter.mpr ⟨he,by
      rw [heq]; simp [insert_subset_iff,hv,hu]⟩))).elim
  · exact ⟨u,hu,v,hv,heq.trans (pair_comm _ _)⟩
  · exact ⟨v,hv,u,hu,heq⟩
  exact (hn (mem_union_right _ (mem_filter.mpr ⟨he,by
    rw [heq]; simp [insert_subset_iff,hv,hu]⟩))).elim

lemma marked_ends (hd : Disjoint A V) {v u : Fin n} {e : Label n}
    (he : e ∈ S) (hv : v ∈ V) (hu : u ∈ A) (heq : ends e = {v,u}) :
    (host S).Adj v u :=
  ⟨(disjoint_iff_ne.mp hd u hu v hv).symm,e,he,heq⟩

lemma boundary_card (hd : Disjoint A V) (hin : Inside (A ∪ V) S) (h : sparse A V S) :
    (boundary A V S).card = (marks A V S).card := by
  choose x hx u hu heq using fun e (he : e ∈ boundary A V S) => boundary_ends hin he
  have ha (e : Label n) (he : e ∈ boundary A V S) :
      (host S).Adj (x e he) (u e he) :=
    marked_ends hd (mem_sdiff.mp he).1 (hx e he) (hu e he) (heq e he)
  apply card_bij x
  · intro e he
    exact mark_iff.mpr ⟨hx e he,u e he,hu e he,ha e he⟩
  · intro e he f hf h'
    have he' := other_unique h (hx e he) (hu e he) (hu f hf)
      (ha e he) (by rw [h']; exact ha f hf)
    exact ends_inj n (by rw [heq e he,heq f hf,h',he'])
  intro v hv
  obtain ⟨hv,u',hu',hne,e,he,he'⟩ := mark_iff.mp hv
  have hb := boundary_make hd he hv hu' he'
  refine ⟨e,hb,?_⟩
  rcases pair_cases hne ((show ends e = {v,u'} from he').symm.trans (heq e hb)) with h'|h'
  · exact h'.1.symm
  exact (disjoint_left.mp hd (h'.1.symm ▸ hu e hb) hv).elim

lemma split_card (hd : Disjoint A V) (hin : Inside (A ∪ V) S) (h : sparse A V S) :
    S.card = (marks A V S).card + ((within A S).card + (within V S).card) := by
  rw [← boundary_card hd hin h,← card_union_of_disjoint (within_disjoint hd S)]
  exact (card_sdiff_add_card_eq_card (union_subset (filter_subset _ _) (filter_subset _ _))).symm

lemma sparse_subset (hd : Disjoint A V) (hin : Inside (A ∪ V) S) (h : sparse A V S)
    (hj : marks A V S = J) (hi : within A S = within A T) (ht : within V S = within V T)
    {f : J → A} (hf : ∀ v : J, (host S).Adj v (f v))
    (hg : ∀ v : J, (host T).Adj v (f v)) : S ⊆ T := by
  intro e he
  by_cases h' : e ∈ within A S ∪ within V S
  · rw [hi,ht] at h'
    exact union_subset (filter_subset _ _) (filter_subset _ _) h'
  obtain ⟨v,hv,u,hu,heq⟩ := boundary_ends hin (mem_sdiff.mpr ⟨he,h'⟩)
  have ha := marked_ends hd he hv hu heq
  have hv' : v ∈ J := hj ▸ mark_iff.mpr ⟨hv,u,hu,ha⟩
  let j : J := ⟨v,hv'⟩
  have hu' := other_unique h hv hu (f j).property ha (hf j)
  obtain ⟨_,e',he',heq'⟩ := hg j
  have hee : e = e' := ends_inj n (by rw [heq,hu']; exact heq'.symm)
  exact hee.symm ▸ he'

lemma sparse_count (hd : Disjoint A V) {W : Finset (EdgeSet n)} {I : EdgeSet n}
    (hin : ∀ S ∈ W, Inside (A ∪ V) S) (h : ∀ S ∈ W, sparse A V S)
    (hj : ∀ S ∈ W, marks A V S = J)
    (hi : ∀ S ∈ W, within A S = I) (hv : ∀ S ∈ W, within V S = T) :
    W.card ≤ A.card ^ J.card := by
  have he (S : W) (v : J) : ∃ u : A, (host S.val).Adj v.val u.val := by
    obtain ⟨u,hu,ha⟩ := (mark_iff.mp (show v.val ∈ marks A V S.val from by
      rw [hj S.val S.property]; exact v.property)).2
    exact ⟨⟨u,hu⟩,ha⟩
  choose f hf using he
  have hf' (S T : W) (h' : f S = f T) : S.val ⊆ T.val :=
    sparse_subset hd (hin _ S.property) (h _ S.property) (hj _ S.property)
      ((hi _ S.property).trans (hi _ T.property).symm)
      ((hv _ S.property).trans (hv _ T.property).symm)
      (hf S) (h' ▸ hf T)
  have hfinj : Function.Injective f :=
    fun S T h' => Subtype.ext (Subset.antisymm (hf' S T h') (hf' T S h'.symm))
  have hc := Fintype.card_le_of_injective f hfinj
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at hc
  exact hc

def mass (W : Finset (EdgeSet n)) (w : ℝ) := ∑ S ∈ W, w^S.card

lemma mass_nonneg {w : ℝ} (hw : 0 ≤ w) (W : Finset (EdgeSet n)) :
    0 ≤ mass W w := sum_nonneg fun _ _ => by positivity

lemma sparse_mass (hd : Disjoint A V) {W : Finset (EdgeSet n)} {I : EdgeSet n} {w : ℝ}
    (hw : 0 ≤ w) (hin : ∀ S ∈ W, Inside (A ∪ V) S) (h : ∀ S ∈ W, sparse A V S)
    (hj : ∀ S ∈ W, marks A V S = J)
    (hi : ∀ S ∈ W, within A S = I) (hv : ∀ S ∈ W, within V S = T) :
    mass W w ≤ (A.card*w)^J.card * (w^I.card*w^T.card) := by
  have he : ∀ S ∈ W, w^S.card = w^J.card * (w^I.card*w^T.card) := by
    intro S hS
    rw [split_card hd (hin S hS) (h S hS),hj S hS,hi S hS,hv S hS,pow_add,pow_add]
  rw [mass,sum_eq_card_nsmul he,nsmul_eq_mul,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast sparse_count hd hin h hj hi hv) (by positivity)

lemma partition (hd : Disjoint A V) {W : Finset (EdgeSet n)} {w : ℝ} (hw : 0 ≤ w)
    (L : Finset (EdgeSet n)) (K : Finset (Finset (Fin n)))
    (H : Finset (Fin n) → Finset (EdgeSet n)) (hin : ∀ S ∈ W, Inside (A ∪ V) S)
    (h : ∀ S ∈ W, sparse A V S) (hj : ∀ S ∈ W, marks A V S ∈ K)
    (hi : ∀ S ∈ W, within A S ∈ L) (hv : ∀ S ∈ W, within V S ∈ H (marks A V S)) :
    mass W w ≤ mass L w * (∑ J ∈ K, (A.card*w)^J.card * mass (H J) w) := by
  rw [mass,← sum_fiberwise_of_maps_to hj,mul_sum]
  apply sum_le_sum
  intro J _
  let W' := W.filter fun S => marks A V S = J
  let proj (S : EdgeSet n) := (within A S,within V S)
  have hm (S : EdgeSet n) (hS : S ∈ W') : proj S ∈ L ×ˢ H J := by
    obtain ⟨hS,hj'⟩ := mem_filter.mp hS
    exact mem_product.mpr ⟨hi S hS,hj' ▸ hv S hS⟩
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ z ∈ L ×ˢ H J, (A.card*w)^J.card * (w^z.1.card*w^z.2.card) := by
      apply sum_le_sum
      intro z _
      apply sparse_mass hd hw
      · exact fun S hS => hin S (mem_filter.mp (mem_filter.mp hS).1).1
      · exact fun S hS => h S (mem_filter.mp (mem_filter.mp hS).1).1
      · exact fun _ hS => (mem_filter.mp (mem_filter.mp hS).1).2
      · exact fun _ hS => congrArg Prod.fst (mem_filter.mp hS).2
      exact fun _ hS => congrArg Prod.snd (mem_filter.mp hS).2
    _ = _ := by
      rw [← mul_sum,sum_product]
      simp only [← mul_sum,← sum_mul,mass]
      ring

end

end CliqueSubdivisions.Forest
