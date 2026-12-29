module

public import LastCycles.Rotation

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {V : Type} [Fintype V] {n d l r t i I y : ℕ} {G J : Graph V}
  {x h : ℝ} {v w : V}
variable {L : List ℕ} {S : ℝ} {p : Fin l ↪ V}
open Filter Topology
variable {A : Type} [Fintype A] {m k : ℕ} {q : Fin m ↪ V} {f : A ↪ V}
  {E : Finset (V × V)} {T : Finset V}

variable {B : Type} [Fintype B] {H : Finset (A × A)} {J' : Finset (B × B)}

def leftMap (f : (A ⊕ B) ↪ V) := Function.Embedding.inl.trans f
def rightMap (f : (A ⊕ B) ↪ V) := Function.Embedding.inr.trans f

omit [Fintype V] [Fintype A] [Fintype B] in
lemma present_direct (f : (A ⊕ B) ↪ V) :
    present (direct H J') f G ↔ present H (leftMap f) G ∧ present J' (rightMap f) G := by
  constructor
  · intro h
    exact ⟨fun a ha => h _ (direct_iff.mpr (Or.inl ⟨a,ha,rfl⟩)),
      fun b hb => h _ (direct_iff.mpr (Or.inr ⟨b,hb,rfl⟩))⟩
  intro h e he
  rcases direct_iff.mp he with ⟨a,ha,rfl⟩ | ⟨b,hb,rfl⟩
  · exact h.1 _ ha
  exact h.2 _ hb

omit [Fintype V] in
lemma vertices_direct (f : (A ⊕ B) ↪ V) :
    vertices f = vertices (leftMap f) ∪ vertices (rightMap f) := by
  ext v
  simp only [mem_union,mem_vertices,Sum.exists]
  rfl

omit [Fintype V] in
lemma direct_disjoint_nodes (f : (A ⊕ B) ↪ V) :
    Disjoint (vertices (leftMap f)) (vertices (rightMap f)) := by
  refine disjoint_left.mpr ?_
  intro v h₁ h₂
  obtain ⟨a,rfl⟩ := mem_vertices.mp h₁
  obtain ⟨b,he⟩ := mem_vertices.mp h₂
  have h : Sum.inr b = (Sum.inl a : A ⊕ B) := f.injective he
  cases h

lemma mem_blocked : p ∈ blocked l G f ↔ p ∈ roots l G ∧ cross p f := mem_filter

lemma blocked_direct (f : (A ⊕ B) ↪ V) (m : ℕ) (G : Graph V) :
    blocked m G f = blocked m G (leftMap f) ∪ blocked m G (rightMap f) := by
  ext p
  rw [mem_union]
  rw [mem_blocked,mem_blocked,mem_blocked]
  simp only [cross,vertices_direct,mem_union,exists_or,and_or_left]

def limited (k : ℕ) (L : List ℕ) := ∀ l ∈ L, l ≤ k

lemma limited_cons : limited k (l::L) ↔ l ≤ k ∧ limited k L := by simp [limited]

lemma slice_status (f : Nodes (l::L) ↪ V) (G : Graph V) :
    f ∈ placements (rings (l::L)) G ↔ leftMap (A:=Fin l) (B:=Nodes L) f ∈ roots l G ∧
      rightMap (A:=Fin l) (B:=Nodes L) f ∈ placements (rings L) G := by
  simp only [placements,mem_filter,mem_univ,true_and]
  change present (direct (perimeter l) (rings L)) f G ↔ _
  exact (present_direct (A:=Fin l) (B:=Nodes L) (H:=perimeter l) (J':=rings L)
    (G:=G) f).trans (and_congr_left fun _ => on_perimeter _ _)

lemma empty_blocked (f : Nodes [] ↪ V) (m : ℕ) (G : Graph V) :
    blocked m G f = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p h
  obtain ⟨_,i,_⟩ := cross_iff.mp (mem_filter.mp h).2
  exact Fin.elim0 i

lemma blocked_subset (hg : thin (2*k) G) (hl : validList L)
    (hk : limited k L) (hm : 3 ≤ m) (hm' : m ≤ k)
    {f : Nodes L ↪ V} (hf : f ∈ placements (rings L) G)
    (hq : q ∈ blocked m G f) : vertices q ⊆ vertices f := by
  induction L with
  | nil => rw [empty_blocked] at hq; exact (notMem_empty _ hq).elim
  | cons l L ih =>
    obtain ⟨ha,hb⟩ := slice_status _ _ |>.mp hf
    obtain ⟨hl₁,hl₂⟩ := valid_cons.mp hl
    obtain ⟨hk₁,hk₂⟩ := limited_cons.mp hk
    change q ∈ blocked m G (f : (Fin l ⊕ Nodes L) ↪ V) at hq
    erw [blocked_direct (A:=Fin l) (B:=Nodes L) f] at hq
    erw [vertices_direct (A:=Fin l) (B:=Nodes L) f]
    rcases mem_union.mp hq with h|h
    · exact (subset_overlap hg (by omega : l+m ≤ 2*k) hl₁ hm ha
        (mem_filter.mp h).1 (mem_filter.mp h).2).trans subset_union_left
    exact (ih hl₂ hk₂ hb h).trans subset_union_right

lemma blocked_count (hs : Simple G) (hg : thin (2*k) G) (hl : validList L)
    (hk : limited k L) (hm : 3 ≤ m) (hm' : m ≤ k)
    {f : Nodes L ↪ V} (hf : f ∈ placements (rings L) G) :
    #(blocked m G f) = 2*m * L.count m := by
  induction L with
  | nil => rw [empty_blocked]; simp
  | cons l L ih =>
    obtain ⟨ha,hb⟩ := slice_status _ _ |>.mp hf
    obtain ⟨hl₁,hl₂⟩ := valid_cons.mp hl
    obtain ⟨hk₁,hk₂⟩ := limited_cons.mp hk
    let p := leftMap (A:=Fin l) (B:=Nodes L) f
    let g := rightMap (A:=Fin l) (B:=Nodes L) f
    have hd : Disjoint (blocked m G p) (blocked m G g) := by
      apply disjoint_left.mpr
      intro q h₁ h₂
      obtain ⟨a,h⟩ := (mem_blocked.mp h₁).2
      have hx := blocked_subset hg hl₂ hk₂ hm hm' hb h₂ (in_vertices q a)
      exact disjoint_left.mp (direct_disjoint_nodes (A:=Fin l) (B:=Nodes L) f) h hx
    erw [blocked_direct (A:=Fin l) (B:=Nodes L) f,card_union_of_disjoint hd,
      all_blocked hs hg (by omega : l+m ≤ 2*k) hl₁ hm ha,ih hl₂ hk₂ hb]
    by_cases h : m = l
    · subst l
      simp [mul_add,add_comm]
    simp [h,Ne.symm h]

def free (l : ℕ) (G : Graph V) (f : A ↪ V) :=
  roots l G \ blocked l G f

lemma free_iff : p ∈ free l G f ↔ p ∈ roots l G ∧ ¬cross p f := by
  refine Iff.trans mem_sdiff ?_
  rw [mem_blocked]
  tauto

lemma free_count (hs : Simple G) (hg : thin (2*k) G) (hl : validList L)
    (hk : limited k L) (hm : 3 ≤ m) (hm' : m ≤ k)
    {f : Nodes L ↪ V} (hf : f ∈ placements (rings L) G) :
    (#(free m G f):ℝ) = rootFactor m * (cycles m G - L.count m) := by
  have he : (#(free m G f):ℝ) + #(blocked m G f) = #(roots m G) := by
    unfold free blocked
    exact_mod_cast card_sdiff_add_card_eq_card (filter_subset _ _)
  rw [blocked_count hs hg hl hk hm hm' hf,Nat.cast_mul] at he
  change _ = rootFactor m * ((#(roots m G):ℝ) / rootFactor m - _)
  rw [mul_sub,mul_div_cancel₀ _ (factor_pos hm).ne',rootFactor]
  linarith

end LastCycles
