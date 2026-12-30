module

public import SparseColours.FixedDefs
public import SparseColours.BlockDraws
public import SparseColours.Extension
public import Mathlib.Logic.Equiv.Fintype

/-! Counting ordered witnesses by their set of incident vertices. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Fixed

open Occ

variable {A V : Type} [Fintype A] [Fintype V] {n k t : ℕ}

/-- The first k labels can be permuted onto any prescribed k-set. -/
lemma labels_on (hk : k ≤ n) {S : Finset (Fin n)} (hs : S.card = k) :
    ∃ π : Equiv.Perm (Fin n), univ.map ((Fin.castLEEmb hk).trans π.toEmbedding) = S := by
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_map_finset_eq (univ.map (Fin.castLEEmb hk)) S
    (by simp [hs])
  rw [map_map] at hπ
  exact ⟨π,hπ⟩

private lemma incident_vertex {x : Graph V} {v : V} :
    v ∈ vertices x ↔ ∃ e ∈ x, v = e.val.1 ∨ v = e.val.2 := by
  simp only [vertices, mem_filter, mem_univ, true_and, Multiset.card_pos_iff_exists_mem,
    star, Multiset.mem_filter, incident_iff]

private lemma vertices_lift (f : A ↪ V) (x : Graph A) :
    vertices (x.map (edgeMap f)) = (vertices x).map f := by
  ext v
  rw [incident_vertex,mem_map]
  constructor
  · rintro ⟨e,he,hi⟩
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp he
    rcases hi with rfl|rfl
    · exact ⟨a.val.1,incident_vertex.mpr ⟨a,ha,Or.inl rfl⟩,rfl⟩
    · exact ⟨a.val.2,incident_vertex.mpr ⟨a,ha,Or.inr rfl⟩,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨e,he,him⟩ := incident_vertex.mp hu
    exact ⟨edgeMap f e,Multiset.mem_map.mpr ⟨e,he,rfl⟩,
      him.imp (congrArg f) (congrArg f)⟩

private lemma degree_lift (f : A ↪ V) (x : Graph A) (a : A) :
    (star (x.map (edgeMap f)) (f a)).card = (star x a).card := by
  rw [star,Multiset.filter_map,Multiset.card_map,star]
  refine congrArg Multiset.card (Multiset.filter_congr ?_)
  intro e _
  simp only [Function.comp_apply, incident_iff, edgeMap, f.injective.eq_iff]

/-- A colouring restricts to the image of the embedding. Arbitrary colours on the
remaining isolated vertices give the reverse inequality. -/
private lemma optimal_lift (q : ℕ) [NeZero q] (f : A ↪ V) (x : Graph A) :
    opt q (x.map (edgeMap f)) = opt q x := by
  apply le_antisymm
  · obtain ⟨c,hc⟩ := exists_opt q x
    let d := Function.extend f c (fun _ => 0)
    have hd : d ∘ f = c := funext (f.injective.extend_apply c (fun _ => 0))
    exact (opt_le q _ d).trans_eq (by rw [cost_lift,hd,hc])
  · obtain ⟨c,hc⟩ := exists_opt q (x.map (edgeMap f))
    rw [← hc,cost_lift]
    exact opt_le q _ _

private lemma witness_lift (q : ℕ) [NeZero q] (u k : ℕ) (f : A ↪ V) (x : Graph A) :
    witness q u k (x.map (edgeMap f)) ↔ witness q u k x := by
  rw [witness,vertices_lift,card_map,optimal_lift,witness]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor
  · intro h a ha
    exact (h (f a) ((mem_map' _).mpr ha)).trans_eq (degree_lift _ _ _)
  · rintro h v hv
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hv
    rw [degree_lift]
    exact h _ ha

private lemma key_lift (f : A ↪ V) (e : Pair A) :
    key (edgeMap f e) = (key e).map f := by
  simp [key,edgeMap]

private def relabel (f : A ↪ V) (t : ℕ) : Fresh A t ↪ Fresh V t where
  toFun w := ⟨fun i => edgeMap f (w.val i), by
    intro i j h
    apply w.property
    apply map_injective f
    exact (key_lift _ _).symm.trans (h.trans (key_lift _ _))⟩
  inj' := by
    intro w z h
    apply Subtype.ext
    funext i
    exact Subtype.ext (Prod.ext
      (f.injective (congrArg (fun y : Fresh V t => (y.val i).val.1) h))
      (f.injective (congrArg (fun y : Fresh V t => (y.val i).val.2) h)))

private lemma relabel_bag (f : A ↪ V) (w : Fresh A t) :
    edgeBag (relabel f t w) = (edgeBag w).map (edgeMap f) := by
  rw [edgeBag,edgeBag,Multiset.map_coe,List.map_ofFn]
  rfl

/-- Every simple word supported on the chosen labels has an inverse image. -/
private lemma relabel_onto (f : A ↪ V) (w : Fresh V t)
    (hs : vertices (edgeBag w) ⊆ univ.map f) :
    ∃ z : Fresh A t, relabel f t z = w := by
  have inv (i : Fin t) : ∃ e : Pair A, edgeMap f e = w.val i := by
    have hi : w.val i ∈ edgeBag w := Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)
    obtain ⟨a,_,ha⟩ := mem_map.mp (hs (incident_vertex.mpr ⟨w.val i,hi,Or.inl rfl⟩))
    obtain ⟨b,_,hb⟩ := mem_map.mp (hs (incident_vertex.mpr ⟨w.val i,hi,Or.inr rfl⟩))
    have hab : a ≠ b := by
      intro h
      exact ends (w.val i) (ha.symm.trans ((congrArg f h).trans hb))
    exact ⟨⟨(a,b),mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hab⟩⟩,Subtype.ext (Prod.ext ha hb)⟩
  choose z hz using inv
  have hf : Function.Injective (fun i => key (z i)) := by
    intro i j hij
    apply w.property
    change key (w.val i) = key (w.val j)
    rw [← hz,← hz,key_lift,key_lift]
    exact congrArg (Finset.map f) hij
  exact ⟨⟨z,hf⟩,Subtype.ext (funext hz)⟩

variable (q : ℕ) [NeZero q] (u : ℕ)

/-- The number of witnesses on a prescribed support is the labelled pattern count. -/
private lemma count_support (a : ℕ) (hk : k ≤ n) {S : Finset (Fin n)} (hs : S.card = k) :
    ((univ.filter fun w : Fresh (Fin n) (k+a) => witness q u k (edgeBag w)).filter
      fun w => vertices (edgeBag w) = S).card = patterns q u a k := by
  obtain ⟨π,hπ⟩ := labels_on hk hs
  let f := (Fin.castLEEmb hk).trans π.toEmbedding
  have hf : univ.map f = S := hπ
  unfold patterns
  rw [← card_map (relabel f (k+a))]
  congr 1
  ext w
  simp only [mem_filter,mem_univ,true_and,mem_map]
  constructor
  · rintro ⟨hw,hv⟩
    obtain ⟨z,rfl⟩ := relabel_onto f w (by rw [hv,hf])
    rw [relabel_bag,witness_lift] at hw
    exact ⟨z,hw,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    rw [relabel_bag,vertices_lift,witness_lift]
    have hv : vertices (edgeBag z) = univ :=
      eq_univ_of_card _ (hz.1.trans (Fintype.card_fin k).symm)
    exact ⟨hz,hv.symm ▸ hf⟩

/-- Partition the ordered witnesses by their incident vertex set. -/
theorem count_words (a k n : ℕ) (hk : k ≤ n) :
    (univ.filter fun ω : Fresh (Fin n) (k+a) => witness q u k (edgeBag ω)).card =
      n.choose k * patterns q u a k := by
  let f (w : Fresh (Fin n) (k+a)) := vertices (edgeBag w)
  let W := univ.filter fun w : Fresh (Fin n) (k+a) => witness q u k (edgeBag w)
  let T := (univ : Finset (Fin n)).powersetCard k
  have h : Set.MapsTo f (↑W) (↑T) := by
    intro w hw
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hw).2.1⟩
  rw [card_eq_sum_card_fiberwise h]
  calc
    _ = ∑ _S ∈ T, patterns q u a k :=
      sum_congr rfl fun S hS => count_support q u a hk (mem_powersetCard.mp hS).2
    _ = _ := by
      unfold T
      rw [sum_const,card_powersetCard,card_univ,Fintype.card_fin,smul_eq_mul]

end SparseColours.Fixed
