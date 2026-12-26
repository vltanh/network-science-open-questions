module

public import FactorObstructions.Omissions

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

/-- Orient every bridge away from a fixed vertex. -/
structure Root (G : Graph V E) (r : V) where
  side : ↥G.bridges → Finset V
  head : ↥G.bridges → V
  tail : ↥G.bridges → V
  separates : ∀ e, G.cut (side e) = {e.val}
  opposite : ∀ e, r ∉ side e
  toward : ∀ e, head e ∈ side e
  away : ∀ e, tail e ∉ side e
  ends : ∀ e, (head e = G.left e ∧ tail e = G.right e) ∨
    (head e = G.right e ∧ tail e = G.left e)

omit [Fintype V] in
lemma orientation (G : Graph V E) (T : Finset V) (e : E) (he : e ∈ G.cut T) :
    ∃ u v, u ∈ T ∧ v ∉ T ∧
      ((u = G.left e ∧ v = G.right e) ∨ (u = G.right e ∧ v = G.left e)) := by
  have hh := mem_cut.mp he
  unfold crosses at hh
  by_cases hl : G.left e ∈ T
  · exact ⟨_,_,hl,fun hr => hh (iff_of_true hl hr),.inl ⟨rfl,rfl⟩⟩
  exact ⟨_,_,not_not.mp (fun hr => hh (iff_of_false hl hr)),hl,.inr ⟨rfl,rfl⟩⟩

lemma root_exists (G : Graph V E) (r : V) : Nonempty (G.Root r) := by
  have hs (e : G.bridges) : ∃ T, G.cut T = {e.val} ∧ r ∉ T := by
    obtain ⟨T,hT⟩ := mem_bridges.mp e.property
    by_cases hr : r ∈ T
    · exact ⟨Tᶜ,(G.complement _).trans hT,by simpa⟩
    exact ⟨T,hT,hr⟩
  choose side sep opp using hs
  choose head tail ht ha he using fun e : G.bridges =>
    G.orientation (side e) e (by rw [sep];simp)
  exact ⟨⟨side,head,tail,sep,opp,ht,ha,he⟩⟩

namespace Root

variable {r : V} (t : G.Root r)
include t

lemma side_constant {u v : V} (e : G.bridges) (h : G.block u = G.block v) :
    u ∈ t.side e ↔ v ∈ t.side e :=
  same_side (G.block_mem u) (G.block_self u) (h.symm ▸ G.block_self v)
    (by simp [t.separates])

omit [Fintype V] in
lemma other {e f : G.bridges} (h : e ≠ f) :
    t.head e ∈ t.side f ↔ t.tail e ∈ t.side f := by
  have hn : e.val ∉ G.cut (t.side f) := by
    rw [t.separates,mem_singleton]
    exact fun he => h (Subtype.ext he)
  simp only [mem_cut,crosses,not_not] at hn
  rcases t.ends e with ⟨he,hf⟩|⟨he,hf⟩ <;> rw [he,hf]
  · exact hn
  exact hn.symm

lemma different_from_root (e : G.bridges) : G.block (t.head e) ≠ G.block r :=
  fun h => t.opposite e ((t.side_constant e h).mp (t.toward e))

lemma injective (gc : G.Connected) :
    Function.Injective (fun e => G.block (t.head e)) := by
  intro e f he
  change G.block (t.head e) = G.block (t.head f) at he
  by_contra hn
  have hf : t.head e ∈ t.side f := (t.side_constant f he).mpr (t.toward f)
  have hh : t.head f ∈ t.side e := (t.side_constant e he).mp (t.toward e)
  have cross {e f : G.bridges} (h : e ≠ f) (hs : t.head e ∈ t.side f) :
      G.left e ∈ t.side f ∧ G.right e ∈ t.side f := by
    have ht := (t.other h).mp hs
    rcases t.ends e with ⟨hv,hu⟩|⟨hv,hu⟩
    · exact ⟨hv ▸ hs,hu ▸ ht⟩
    exact ⟨hu ▸ ht,hv ▸ hs⟩
  have hc : G.cut (t.side e ∪ t.side f) = ∅ := by
    ext a
    simp only [mem_cut,crosses,mem_union,notMem_empty,iff_false,not_not]
    by_cases ha : a = e.val
    · subst a
      simp [(cross hn hf).1,(cross hn hf).2]
    by_cases hb : a = f.val
    · subst a
      simp [(cross (Ne.symm hn) hh).1,(cross (Ne.symm hn) hh).2]
    have he' : a ∉ G.cut (t.side e) := by simp [t.separates,ha]
    have hf' : a ∉ G.cut (t.side f) := by simp [t.separates,hb]
    simp only [mem_cut,crosses,not_not] at he' hf'
    rw [he',hf']
  have ht := gc _ ⟨_,mem_union_left _ (t.toward e)⟩ hc
  exact (not_or.mpr ⟨t.opposite e,t.opposite f⟩) (mem_union.mp (ht.symm ▸ mem_univ r))

end Root

end FactorObstructions.Graph
