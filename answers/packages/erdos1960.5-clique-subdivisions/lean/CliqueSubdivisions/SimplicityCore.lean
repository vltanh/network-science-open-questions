module

public import CliqueSubdivisions.SimplicityLists

@[expose] public section

namespace CliqueSubdivisions.Simplicity

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ}

def within (A : Finset (Fin n)) (S : EdgeSet n) := S.filter fun e => ends e ⊆ A
def outside (A : Finset (Fin n)) (S : EdgeSet n) := S.filter fun e => ¬ ends e ⊆ A
def verts (S : EdgeSet n) := core (host S)
def size (S : EdgeSet n) := (within (verts S) S).card
def key (S : EdgeSet n) := (verts S, size S, outside (verts S) S)
def bucket (S : EdgeSet n) := univ.filter fun T => key T = key S

lemma split_graph (A : Finset (Fin n)) (S : EdgeSet n) :
    within A S ∪ outside A S = S := filter_union_filter_not_eq _ _

lemma split_size (S : EdgeSet n) : size S + (outside (verts S) S).card = S.card :=
  card_filter_add_card_filter_not _

lemma bucket_mem (S T : EdgeSet n) : T ∈ bucket S ↔ key T = key S := by simp [bucket]

lemma bucket_size {S T : EdgeSet n} (h : T ∈ bucket S) : T.card = S.card := by
  have he := (bucket_mem _ _).mp h
  rw [← split_size, ← split_size S, show size T = size S from congrArg (·.2.1) he,
    show outside (verts T) T = outside (verts S) S from congrArg (·.2.2) he]

lemma bucket_eq {S T : EdgeSet n} (h : T ∈ bucket S) : bucket T = bucket S := by
  unfold bucket
  rw [(bucket_mem _ _).mp h]

lemma bucket_pos (S : EdgeSet n) : 0 < ((bucket S).card:ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨S,(bucket_mem _ _).mpr rfl⟩)

private lemma internal_adj (A : Finset (Fin n)) (S : EdgeSet n)
    {x y : Fin n} (hx : x ∈ A) (hy : y ∈ A) :
    (host (within A S)).Adj x y ↔ (host S).Adj x y := by
  constructor
  · rintro ⟨hne,e,he,he'⟩
    exact ⟨hne,e,(mem_filter.mp he).1,he'⟩
  rintro ⟨hne,e,he,he'⟩
  refine ⟨hne,e,mem_filter.mpr ⟨he,?_⟩,he'⟩
  change ends e = {x,y} at he'
  rw [he']
  simp [insert_subset_iff,hx,hy]

lemma internal_neighbors (A : Finset (Fin n)) (S : EdgeSet n) {x : Fin n} (hx : x ∈ A) :
    nbr (host (within A S)) A x = nbr (host S) A x :=
  filter_congr fun _ hy => internal_adj A S hx hy

lemma within_legal (S : EdgeSet n) : within (verts S) S ∈ legal (verts S) (size S) := by
  refine mem_filter.mpr ⟨mem_univ _,rfl,fun _ he => (mem_filter.mp he).2,?_⟩
  intro x hx
  rw [internal_neighbors _ _ hx]
  exact core_thick _ x hx

lemma profile_eq (S : EdgeSet n) : 2 * size S = 2 * coreSize S + coreSurplus S := by
  have h := legal_extra (within_legal S)
  refine h.trans (congrArg (2 * coreSize S + ·) ?_)
  apply sum_congr rfl
  intro v hv
  rw [internal_neighbors (verts S) S hv]
  rfl

lemma core_counts_eq (S : EdgeSet n) :
    coreCounts S = edgeCounts (verts S) (within (verts S) S) := by
  funext i
  apply congrArg card
  apply filter_congr
  intro v hv
  rw [internal_neighbors (verts S) S hv]
  rfl

private lemma within_glue {A : Finset (Fin n)} {T : EdgeSet n} (h : Inside A T)
    (S : EdgeSet n) : within A (T ∪ outside A S) = T := by
  ext e
  simp only [within,outside,mem_filter,mem_union]
  exact ⟨fun he => he.1.resolve_right (fun h => h.2 he.2), fun he => ⟨Or.inl he,h _ he⟩⟩

private lemma outside_glue {A : Finset (Fin n)} {T : EdgeSet n} (h : Inside A T)
    (S : EdgeSet n) : outside A (T ∪ outside A S) = outside A S := by
  ext e
  simp only [outside,mem_filter,mem_union]
  exact ⟨fun he => he.1.resolve_left (fun ht => he.2 (h _ ht)),fun he => ⟨Or.inr he,he.2⟩⟩

private lemma glue {S T : EdgeSet n} (h : T ∈ legal (verts S) (size S)) :
    T ∪ outside (verts S) S ∈ bucket S := by
  obtain ⟨hc,hi,ht⟩ := (mem_filter.mp h).2
  have he : verts (T ∪ outside (verts S) S) = verts S := by
    apply core_replacement (host S)
    · intro x hx
      change 2 ≤ (nbr _ (verts S) x).card
      rw [← internal_neighbors (verts S) _ hx, within_glue hi]
      exact ht x hx
    intro x hx y
    rintro ⟨hne,e,he,he'⟩
    rcases mem_union.mp he with hT | hS
    · exact (hx (hi e hT (by unfold ends; rw [he']; simp))).elim
    exact ⟨hne,e,(mem_filter.mp hS).1,he'⟩
  rw [bucket_mem,key,key,size,he,within_glue hi,outside_glue hi,hc]

lemma bucket_sum (S : EdgeSet n) (f : (ℕ → ℕ) → ℝ) :
    ∑ T ∈ bucket S, f (coreCounts T) =
      ∑ U ∈ legal (verts S) (size S), f (edgeCounts (verts S) U) := by
  apply sum_bij' (fun T _ => within (verts S) T) (fun U _ => U ∪ outside (verts S) S)
  · intro T hT
    have he := (bucket_mem _ _).mp hT
    rw [← show verts T = verts S from congrArg Prod.fst he,
      ← show size T = size S from congrArg (·.2.1) he]
    exact within_legal T
  · intro U hU; exact glue hU
  · intro T hT
    have he := (bucket_mem _ _).mp hT
    rw [← show outside (verts T) T = outside (verts S) S from congrArg (·.2.2) he,
      ← show verts T = verts S from congrArg Prod.fst he]
    exact split_graph _ _
  · intro U hU; exact within_glue (mem_filter.mp hU).2.2.1 _
  intro T hT
  have he := (bucket_mem _ _).mp hT
  rw [← show verts T = verts S from congrArg Prod.fst he, core_counts_eq T]

lemma bucket_total (S : EdgeSet n) :
    ((bucket S).card:ℝ) = (legal (verts S) (size S)).card := by
  simpa using bucket_sum S fun _ => 1

end

end CliqueSubdivisions.Simplicity
