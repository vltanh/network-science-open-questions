module

public import PathCover.Switch
public import PathCover.Splice
public import PathCover.Routing

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PathCover

variable {V : Type}

private lemma lowCompat {p q k : Box V} (h : Touch p q)
    (cp : Compat p k) (cq : Compat q k) : Compat (low p q) k := by
  rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
  obtain ⟨hx,hk⟩ := mem_inter.mp hx
  obtain ⟨xp,xq⟩ := mem_inter.mp hx
  obtain ⟨hy,yk⟩ := mem_inter.mp hy
  obtain ⟨z,hz⟩ := h.2
  obtain ⟨zp,zq⟩ := mem_inter.mp hz
  have l : Before (low p q) p := ⟨inter_subset_left,subset_union_left⟩
  have r : Before (low p q) q := ⟨inter_subset_right,subset_union_right⟩
  have both (a : Before k p) (b : Before k q) : Before k (low p q) :=
    ⟨subset_inter a.1 b.1,union_subset a.2 b.2⟩
  rcases mem_union.mp hy with yp | yq
  · rcases cp ⟨⟨x,mem_inter.mpr ⟨xp,hk⟩⟩,⟨y,mem_inter.mpr ⟨yp,yk⟩⟩⟩ with a|a
    · exact Or.inl (chain l a)
    rcases cq ⟨⟨x,mem_inter.mpr ⟨xq,hk⟩⟩,⟨z,mem_inter.mpr ⟨zq,a.2 zp⟩⟩⟩ with b|b
    · exact Or.inl (chain r b)
    exact Or.inr (both a b)
  · rcases cq ⟨⟨x,mem_inter.mpr ⟨xq,hk⟩⟩,⟨y,mem_inter.mpr ⟨yq,yk⟩⟩⟩ with a|a
    · exact Or.inl (chain r a)
    rcases cp ⟨⟨x,mem_inter.mpr ⟨xp,hk⟩⟩,⟨z,mem_inter.mpr ⟨zp,a.2 zq⟩⟩⟩ with b|b
    · exact Or.inl (chain l b)
    exact Or.inr (both b a)

private lemma dualCompat {p q : Box V} (h : Compat p q) :
    Compat (p.2,p.1) (q.2,q.1) := by
  intro d
  rcases h ⟨d.2,d.1⟩ with a|a
  · exact Or.inr ⟨a.2,a.1⟩
  · exact Or.inl ⟨a.2,a.1⟩

private lemma reduced {S : Finset (Box V)} (k : Box V) (hc : Closed S) :
    Closed (S.filter fun p => Compat p k) := by
  intro p hp q hq h
  obtain ⟨ap,bp⟩ := mem_filter.mp hp
  obtain ⟨aq,bq⟩ := mem_filter.mp hq
  obtain ⟨a,b⟩ := hc p ap q aq h
  exact ⟨mem_filter.mpr ⟨a,lowCompat h bp bq⟩,
    mem_filter.mpr ⟨b,dualCompat (lowCompat ⟨h.2,h.1⟩ (dualCompat bp) (dualCompat bq))⟩⟩

private lemma lift [Fintype V] (G : Arc V) (m : ℕ) (hm : 2 ≤ m) (hb : Bound G m)
    (S : Finset (Box V)) (ht : ∀ p ∈ S, Tight G m p) (hc : Closed S) :
    ∃ f, Covers f S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases n : Nested S
    · obtain ⟨f,hf⟩ := matching V G m S hm hb ht n
      exact splice V S f hf
    unfold Nested at n
    push Not at n
    obtain ⟨p,hp,k,hk,nc⟩ := n
    have sub : (S.filter fun q => Compat q k) ⊂ S := filter_ssubset.mpr ⟨p,hp,nc⟩
    obtain ⟨f,hf⟩ := ih _ sub (fun q hq => ht q (mem_filter.mp hq).1) (reduced k hc)
    exact switching V G m S hb ht hc k hk f (fun r hr c => hf r (mem_filter.mpr ⟨hr,c⟩))

/-- A permutation hits every ordered tight rectangle. See `thm:permutation`. -/
theorem permutation (V : Type) [Fintype V] (G : Arc V) (m : ℕ)
    (hm : 2 ≤ m) (hb : Bound G m) : ∃ f, ∀ p, Tight G m p → Hit f p := by
  let S := univ.filter (Tight G m)
  have h (p : Box V) : p ∈ S ↔ Tight G m p := by simp [S]
  have closed : Closed S := by
    intro p hp q hq t
    obtain ⟨l,u⟩ := uncross hb ((h p).mp hp) ((h q).mp hq) t
    exact ⟨(h _).mpr l,(h _).mpr u⟩
  obtain ⟨f,hf⟩ := lift G m hm hb S (fun p => (h p).mp) closed
  exact ⟨f,fun p hp => hf p ((h p).mpr hp)⟩

end PathCover
