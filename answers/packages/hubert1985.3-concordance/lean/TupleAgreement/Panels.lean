module

public import TupleAgreement.Chance

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TupleAgreement

variable {X A : Type} {m : ℕ}

private def move (p : Panel X m) (x y : X) : Panel X m :=
  p.trans (Equiv.swap x y).toEmbedding

theorem headVote {p : Panel X m} (hm : 1 ≤ m) {u : X → A} {r : X}
    (hr : anchor p ⟨0,hm⟩ = r) (hs : u r = u (left p)) (ht : u r ≠ u (right p)) :
    vote u p = 1 := by
  cases m with
  | zero => omega
  | succ j =>
    have ha : anchor p 0 = r := hr
    simp only [vote,anchors,List.ofFn_succ,ha,scan,ite_eq_left (And.intro hs ht)]

theorem constantScan {u : X → A} {s t : X} (h : u s = u t) (l : List X) :
    scan u s t l = 0 := by
  induction l with
  | nil => rfl
  | cons r l ih => simp [scan,h,ih]

theorem positiveScan {u : X → A} {s t : X} {l : List X} (h : scan u s t l = 1) :
    ∃ a ∈ l, u a = u s ∧ u a ≠ u t := by
  induction l with
  | nil => norm_num [scan] at h
  | cons r l ih =>
    rw [scan] at h
    split at h
    next hc => exact ⟨r,List.mem_cons_self ..,hc⟩
    split at h
    · norm_num at h
    obtain ⟨a,ha,he⟩ := ih h
    exact ⟨a,List.mem_cons_of_mem _ ha,he⟩

theorem voteWitness {u : X → A} {p : Panel X m} (h : vote u p = 1) :
    mate u (left p) ∧ u (left p) ≠ u (right p) := by
  obtain ⟨a,ha,hs,ht⟩ := positiveScan h
  exact ⟨⟨a,(separate p ha).1,hs⟩,fun he => ht (hs.trans he)⟩

theorem negWitness {u : X → A} {p : Panel X m} (h : vote u p = -1) :
    mate u (right p) ∧ u (left p) ≠ u (right p) := by
  have hr : scan u (right p) (left p) (anchors p) = 1 := by
    rw [reverse]; change -vote u p = 1; rw [h, neg_neg]
  obtain ⟨a,ha,ht,hs⟩ := positiveScan hr
  exact ⟨⟨a,(separate p ha).2,ht⟩,fun he => hs (ht.trans he.symm)⟩

variable [Fintype X]

theorem panel (hn : m + 2 ≤ Fintype.card X) {s t : X} (hst : s ≠ t) :
    ∃ p : Panel X m, left p = s ∧ right p = t := by
  have hc : Fintype.card (Option (Option (Fin m))) ≤ Fintype.card X := by simpa using hn
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le hc
  let q := move p (left p) s
  have hs : left q = s := Equiv.swap_apply_left _ _
  refine ⟨move q (right q) t,?_,Equiv.swap_apply_left _ _⟩
  change Equiv.swap (right q) t (left q) = s
  rw [Equiv.swap_apply_of_ne_of_ne (different q) (hs ▸ hst), hs]

theorem firstAnchor (hm : 1 ≤ m) (hn : m + 2 ≤ Fintype.card X)
    {s t a : X} (hst : s ≠ t) (has : a ≠ s) (hat : a ≠ t) :
    ∃ p : Panel X m, left p = s ∧ right p = t ∧ anchor p ⟨0,hm⟩ = a := by
  obtain ⟨p,hp,hq⟩ := panel hn hst
  let i : Fin m := ⟨0,hm⟩
  have hh := separate p (show anchor p i ∈ anchors p from List.mem_ofFn.mpr ⟨i,rfl⟩)
  refine ⟨move p (anchor p i) a, ?_, ?_, Equiv.swap_apply_left _ _⟩
  · change Equiv.swap (anchor p i) a (left p) = s
    rw [Equiv.swap_apply_of_ne_of_ne hh.1.symm (hp ▸ has.symm), hp]
  · change Equiv.swap (anchor p i) a (right p) = t
    rw [Equiv.swap_apply_of_ne_of_ne hh.2.symm (hq ▸ hat.symm), hq]

/-- Directed attainability identifies a nonsingleton and a separation, `lem:detects`. -/
theorem detects {X A : Type} [Fintype X] {m : ℕ} (hm : 1 ≤ m)
    (hn : m + 2 ≤ Fintype.card X) (u : X → A) (s t : X) :
    (∃ p : Panel X m, left p = s ∧ right p = t ∧ vote u p = 1) ↔ mate u s ∧ u s ≠ u t := by
  constructor
  · rintro ⟨p,rfl,rfl,hp⟩
    exact voteWitness hp
  rintro ⟨⟨a,has,hau⟩,hst⟩
  have hat : u a ≠ u t := hau.trans_ne hst
  obtain ⟨p,hp,hq,ha⟩ := firstAnchor hm hn (ne_of_apply_ne _ hst) has (ne_of_apply_ne _ hat)
  exact ⟨p,hp,hq,headVote hm ha (hp ▸ hau) (hq ▸ hat)⟩

theorem positiveActive (hm : 1 ≤ m) (hn : m + 2 ≤ Fintype.card X)
    {u : X → A} (hu : proper u) : 0 < #(active m u) := by
  obtain ⟨s,t,h⟩ := hu
  obtain ⟨p,_,_,hp⟩ := (detects hm hn u s t).2 h
  exact card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,by simp [hp]⟩⟩

end TupleAgreement
