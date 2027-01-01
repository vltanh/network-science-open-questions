module

public import Broom.FirstLayer

@[expose] public section
open Finset
open SimpleGraph
noncomputable section

namespace Broom

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {o a b : V} {L : Finset V} {p : ℕ → V} {i : ℕ}

lemma prefixRest_succ (L : Finset V) (p : ℕ → V) (i : ℕ) :
    prefixRest L p (i+1) = (prefixRest L p i).erase (p i) := by
  ext v
  simp only [prefixRest, range_add_one, image_insert, mem_sdiff, mem_union,
    mem_insert, mem_erase, mem_univ, true_and]
  tauto

namespace BroomPrefix

lemma cut (F : BroomPrefix G o L p i) {j : ℕ} (hj : 2 ≤ j) (hi : j ≤ i) :
    BroomPrefix G o L p j :=
  ⟨hj,F.leaves,F.root,F.neighbors,F.leaf,F.inj.mono (Set.Iic_subset_Iic.mpr hi),
    fun k h => F.off k (h.trans hi), fun k h => F.path k (h.trans hi)⟩

lemma boundary (F : BroomPrefix G o L p i) (ha : a ∈ prefixRest L p i)
    (hb : b ∉ prefixRest L p i) (e : G.Adj a b) :
    a = p i ∧ b = p (i-1) := by
  have hi := F.len
  obtain ⟨al,an⟩ := mem_prefixRest.mp ha
  have m := (G.mem_neighborFinset _ _).mpr e.symm
  have bo : b ∉ L := by
    intro h
    rw [F.leaf b h, mem_singleton, ← F.root] at m
    exact an 0 (by omega) m
  have t : ¬∀ j, j < i → b ≠ p j := fun h => hb (mem_prefixRest.mpr ⟨bo,h⟩)
  push Not at t
  obtain ⟨j,hj,rfl⟩ := t
  cases j with
  | zero =>
    rw [F.root, F.neighbors] at m
    exact False.elim (an 1 (by omega) ((mem_insert.mp m).resolve_right al))
  | succ j =>
    rw [F.path j (by omega)] at m
    have ep := mem_singleton.mp ((mem_insert.mp m).resolve_left (an j (by omega)))
    have eq : i = j+2 := by
      by_contra ne
      exact an (j+2) (by omega) ep
    rw [eq]
    exact ⟨ep,rfl⟩

lemma beyond (F : BroomPrefix G o L p i) (e : G.Adj (p i) a) (h : a ≠ p (i-1)) :
    a ∈ prefixRest L p (i+1) := by
  rw [prefixRest_succ]
  refine mem_erase.mpr ⟨e.symm.ne,?_⟩
  by_contra z
  exact h (F.boundary F.endpoint z e).2

lemma terminal (F : BroomPrefix G o L p i) (C : G.Connected)
    (edge : G.neighborFinset (p i) = {p (i-1)}) :
    prefixRest L p i = {p i} := by
  refine eq_singleton_iff_unique_mem.mpr ⟨F.endpoint,?_⟩
  intro v hv
  by_contra ne
  let T := (prefixRest L p i).erase (p i)
  obtain ⟨a,ha,b,hb,e⟩ := crossing C (T := T) ⟨v,mem_erase.mpr ⟨ne,hv⟩⟩
    (notMem_erase _ _ : p i ∉ T)
  obtain ⟨h,m⟩ := mem_erase.mp ha
  have u : b ∈ prefixRest L p i := by
    by_contra z
    exact h (F.boundary m z e).1
  have r : b = p i := by
    by_contra n
    exact hb (mem_erase.mpr ⟨n,u⟩)
  have k := (G.mem_neighborFinset _ _).mpr e.symm
  rw [r, edge, mem_singleton] at k
  exact (mem_prefixRest.mp m).2 (i-1) (by have := F.len; omega) k

private lemma extend (F : BroomPrefix G o L p i) (h : a ∈ prefixRest L p (i+1))
    (edge : G.neighborFinset (p i) = {p (i-1),a}) :
    ∃ q, BroomPrefix G o L q (i+1) ∧ q i = p i ∧ q (i+1) = a ∧
      prefixRest L q (i+1) = prefixRest L p (i+1) := by
  let q := fun j => if j ≤ i then p j else a
  have same {j : ℕ} (hj : j ≤ i) : q j = p j := ite_eq_left hj
  have endpt : q (i+1) = a := ite_eq_right (by omega)
  have hi := F.len
  obtain ⟨al,an⟩ := mem_prefixRest.mp h
  refine ⟨q,⟨by omega,F.leaves,by rw [same (by omega),F.root],
    by rw [same (by omega),F.neighbors],F.leaf,?_,?_,?_⟩,same le_rfl,endpt,?_⟩
  · intro j hj k hk eq
    change j ≤ i+1 at hj
    change k ≤ i+1 at hk
    by_cases s : j ≤ i
    · rw [same s] at eq
      by_cases t : k ≤ i
      · rw [same t] at eq
        exact F.inj s t eq
      rw [show k=i+1 by omega, endpt] at eq
      exact False.elim (an j (by omega) eq.symm)
    rw [show j=i+1 by omega, endpt] at eq
    by_cases t : k ≤ i
    · rw [same t] at eq
      exact False.elim (an k (by omega) eq)
    omega
  · intro j hj
    by_cases u : j ≤ i
    · rw [same u]
      exact F.off j u
    rw [show j=i+1 by omega,endpt]
    exact al
  · intro j hj
    rw [same (show j+1 ≤ i by omega),same (show j ≤ i by omega)]
    by_cases r : j+2 ≤ i
    · rw [same r,F.path j r]
    rw [show j+2=i+1 by omega,endpt,show j+1=i by omega,edge,show i-1=j by omega]
  · ext v
    rw [mem_prefixRest,mem_prefixRest]
    exact and_congr_right (fun _ => forall_congr' (fun j =>
      forall_congr' (fun hj => by rw [same (show j ≤ i by omega)])))

private lemma continuePath (F : BroomPrefix G o L p i) (C : G.Connected) :
    (Handle G (p (i-1)) (p i) (prefixRest L p i) ∧
      ∃ q, BroomPrefix G o L q (Fintype.card V - 6)) ∨
    ∃ q j, FirstFork G o L q j := by
  generalize hT : prefixRest L p i = T
  induction T using Finset.strongInductionOn generalizing i p with
  | _ T ih =>
    have hi := F.len
    have y := F.front
    have t := F.tailCard
    let N := (G.neighborFinset (p i)).erase (p (i-1))
    have side (a : V) (ha : a ∈ N) : a ∈ prefixRest L p (i+1) ∧ G.Adj (p i) a := by
      obtain ⟨ne,m⟩ := mem_erase.mp ha
      have e := (G.mem_neighborFinset _ _).mp m
      exact ⟨F.beyond e ne,e⟩
    have edge : G.neighborFinset (p i) = insert (p (i-1)) N :=
      (insert_erase ((G.mem_neighborFinset _ _).mpr y)).symm
    rcases eq_empty_or_nonempty N with eq|nz
    · rw [eq] at edge
      have z := F.terminal C edge
      rw [z, card_singleton] at t
      left
      rw [← hT,z,show Fintype.card V-6=i by omega]
      exact ⟨Handle.tip y.symm.ne edge,p,F⟩
    obtain ⟨a,ha⟩ := nz
    obtain ⟨ma,ea⟩ := side a ha
    by_cases sa : N = {a}
    · rw [sa] at edge
      obtain ⟨q,Q,s,r,g⟩ := F.extend ma edge
      have sub : prefixRest L p (i+1) ⊂ T := by
        rw [← hT,prefixRest_succ]
        exact erase_ssubset F.endpoint
      rcases ih _ sub Q g with ⟨H,q',Q'⟩|fork
      · rw [Nat.add_sub_cancel, s, r] at H
        have pm : p i ∈ T := hT ▸ F.endpoint
        have no : p (i-1) ∉ T := by
          rw [← hT]
          exact fun h => (mem_prefixRest.mp h).2 (i-1) (by omega) rfl
        rw [prefixRest_succ,hT] at H
        have K := Handle.step (p := p (i-1)) (u := p i)
          (by rwa [insert_erase pm]) (notMem_erase _ _) edge H
        rw [insert_erase pm] at K
        exact Or.inl ⟨K,q',Q'⟩
      exact Or.inr fork
    have ex : ∃ b ∈ N, b ≠ a := by
      by_contra! h
      exact sa (eq_singleton_iff_unique_mem.mpr ⟨ha,h⟩)
    obtain ⟨b,hb,ne⟩ := ex
    obtain ⟨mb,eb⟩ := side b hb
    obtain ⟨al,an⟩ := mem_prefixRest.mp ma
    obtain ⟨bl,bn⟩ := mem_prefixRest.mp mb
    exact Or.inr ⟨p,i,F,a,b,ne.symm,al,bl,fun j h =>
      ⟨an j (by omega),bn j (by omega)⟩,ea,eb⟩

/-- A prefix either continues to a full handle or reaches a first fork. -/
lemma classify (F : BroomPrefix G o L p 2) (C : G.Connected) :
    (RootBroom G o (Fintype.card V - 6) ∧ ∃ q, BroomPrefix G o L q (Fintype.card V - 6)) ∨
    ∃ q j, FirstFork G o L q j := by
  rcases F.continuePath C with ⟨H,q,Q⟩|fork
  · left
    refine ⟨?_,q,Q⟩
    let T := prefixRest L p 2
    have one : p 1 ∉ T := fun h => (mem_prefixRest.mp h).2 1 (by decide) rfl
    have out : o ∉ insert (p 1) T := by
      rw [← F.root,mem_insert]
      exact not_or.mpr ⟨(F.adj (by decide : 0+1 ≤ 2)).ne,
        fun h => (mem_prefixRest.mp h).2 0 (by decide) rfl⟩
    have e := F.path 0 le_rfl
    rw [F.root] at e
    have h := Handle.step out one e H
    have d : Disjoint (insert (p 1) T) L := disjoint_insert_left.mpr
      ⟨F.off 1 (by decide),disjoint_left.mpr (fun _ hz => (mem_prefixRest.mp hz).1)⟩
    have ca : #(insert (p 1) T) = Fintype.card V - 6 := by
      rw [card_insert_of_notMem one]
      dsimp [T]
      have := F.tailCard
      omega
    refine ⟨p 1,insert (p 1) T,L,h,ca,F.leaves,d,?_,F.neighbors,F.leaf⟩
    have ol : o ∉ L := by rw [← F.root]; exact F.off _ (by decide)
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      rintro rfl
      exact (not_or.mpr ⟨out,ol⟩) (mem_union.mp hz)
    · rw [card_union_of_disjoint d,ca,F.leaves,card_erase_of_mem (mem_univ o),card_univ]
      have := F.tailCard
      omega
  exact Or.inr fork

end BroomPrefix
end Broom
