module

public import TupleAgreement.Equality

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TupleAgreement

variable {X A B : Type} {m : ℕ} {u : X → A} {v : X → B}

private theorem blockScan {S : Finset X} (hu : oneBlock u S) (s t : X) (l : List X)
    (h : ∀ r ∈ l, r ≠ s ∧ r ≠ t) :
    scan u s t l = if ∃ a ∈ l, a ∈ S then
      (if s ∈ S then 1 else 0) - (if t ∈ S then 1 else 0) else 0 := by
  induction l with
  | nil => simp [scan]
  | cons r l ih =>
    obtain ⟨hs,ht⟩ := h r (List.mem_cons_self ..)
    have he := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rw [scan]
    by_cases h1 : r ∈ S <;> by_cases h2 : s ∈ S <;> by_cases h3 : t ∈ S <;>
      simp [ne_eq,hu r s,hu r t,hs,ht,h1,h2,h3,he]

theorem blockVote {S : Finset X} (hu : oneBlock u S) (p : Panel X m) :
    vote u p = if ∃ a ∈ anchors p, a ∈ S then
      (if left p ∈ S then 1 else 0) - (if right p ∈ S then 1 else 0) else 0 :=
  blockScan hu _ _ _ (fun _ h => separate p h)

private def contrary (m : ℕ) (u : X → A) (v : X → B) :=
  ∀ p : Panel X m, vote u p = -vote v p

private theorem flipContrary (h : contrary m u v) : contrary m v u :=
  fun p => by rw [h p,neg_neg]

variable [Fintype X]

private theorem cross (hm : 1 ≤ m) (hn : m + 2 ≤ Fintype.card X)
    (h : contrary m u v) {s t : X} (hs : mate u s) (hst : u s ≠ u t) :
    mate v t ∧ v s ≠ v t := by
  obtain ⟨p,rfl,rfl,hp⟩ := (detects hm hn u s t).2 ⟨hs,hst⟩
  exact negWitness (show vote v p = -1 by rw [flipContrary h p,hp])

private theorem exclusive (hm : 1 ≤ m) (hn : m + 2 ≤ Fintype.card X)
    (hu : proper u) (h : contrary m u v) (s : X) : mate v s ↔ ¬ mate u s := by
  constructor
  · rintro hs hsu
    obtain ⟨t,ht⟩ := otherBlock hu s
    have hv := (cross hm hn h hsu ht).2
    obtain ⟨a,ha,he⟩ := hsu
    have hev : v a = v s := by
      by_contra hne
      exact (cross hm hn (flipContrary h) hs (Ne.symm hne)).2 he.symm
    have hat := he.trans_ne ht
    obtain ⟨p,hp,hq,hr⟩ := firstAnchor hm hn (ne_of_apply_ne _ ht) ha (ne_of_apply_ne _ hat)
    have hp1 : vote u p = 1 := headVote hm hr (hp ▸ he) (hq ▸ hat)
    have hp2 : vote v p = 1 := headVote hm hr (hp ▸ hev) (hq ▸ hev.trans_ne hv)
    linarith only [hp1,hp2,h p]
  · intro hs
    obtain ⟨t,_,ht,_⟩ := hu
    have hst : u t ≠ u s := by
      intro he
      by_cases heq : t = s
      · exact hs (heq ▸ ht)
      exact hs ⟨t,heq,he⟩
    exact (cross hm hn h ht hst).1

private theorem uniqueBlock (hm : 1 ≤ m) (hn : m + 2 ≤ Fintype.card X)
    (hu : proper u) (h : contrary m u v) {S : Finset X} (hs : ∀ x, x ∈ S ↔ mate u x) :
    oneBlock u S := by
  intro s t
  constructor
  · intro hst
    by_cases he : s = t
    · exact Or.inl he
    exact Or.inr ⟨(hs s).2 ⟨t,Ne.symm he,hst.symm⟩,(hs t).2 ⟨s,he,hst⟩⟩
  rintro (rfl|⟨hx,hy⟩)
  · rfl
  by_contra he
  have hv := (cross hm hn h ((hs s).1 hx) he).1
  exact (exclusive hm hn hu h t).1 hv ((hs t).1 hy)

private theorem short (hm : 1 ≤ m) (h : contrary m u v) (hu : proper u) {S : Finset X}
    (ha : oneBlock u S) (hb : oneBlock v Sᶜ) : #S ≤ m := by
  by_contra! hlong
  have he : ∃ x, x ∉ S := by
    by_contra! hfull
    obtain ⟨a,b,_,hne⟩ := hu
    exact hne ((ha a b).2 (Or.inr ⟨hfull _,hfull _⟩))
  obtain ⟨x,hx⟩ := he
  have hc : Fintype.card (Option (Fin m)) ≤ Fintype.card ↥S := by simpa using Nat.succ_le_of_lt hlong
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let f : Option (Option (Fin m)) → X
    | none => x
    | some i => (e i).1
  have hi : Function.Injective f := by
    intro i j heq
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some a =>
        have eq : x = (e a).val := heq
        exact False.elim (hx (eq.symm ▸ (e a).property))
    | some i =>
      cases j with
      | none =>
        have eq : (e i).val = x := heq
        exact False.elim (hx (eq ▸ (e i).property))
      | some j => exact congrArg some (e.injective (Subtype.ext heq))
  let p : Panel X m := ⟨f,hi⟩
  have h₁ : left p ∉ S := hx
  have h₂ : right p ∈ S := (e none).2
  have hall : ∀ a ∈ anchors p, a ∈ S := by
    intro a ha'
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha'
    exact (e (some i)).2
  have hit : ∃ a ∈ anchors p, a ∈ S :=
    ⟨anchor p ⟨0,hm⟩,List.mem_ofFn.mpr ⟨_,rfl⟩,(e _).2⟩
  have miss : ¬∃ a ∈ anchors p, a ∈ Sᶜ :=
    fun ⟨a,ha',hs⟩ => (mem_compl.mp hs) (hall a ha')
  have wrong := h p
  rw [blockVote ha,blockVote hb] at wrong
  norm_num only [ite_eq_left hit,ite_eq_right miss,ite_eq_right h₁,ite_eq_left h₂] at wrong

private theorem forced {S : Finset X} (hs : #S ≤ m) (p : Panel X m)
    (h : left p ∈ S ∨ right p ∈ S) : ∃ a ∈ anchors p, a ∈ Sᶜ := by
  by_contra! hm
  have sub : (anchors p).toFinset ⊆ S := by
    intro a ha
    exact not_not.mp (fun hh => hm a (List.mem_toFinset.mp ha) (mem_compl.mpr hh))
  have hd : (anchors p).Nodup := by
    apply List.nodup_ofFn.mpr
    exact fun i j he => Option.some.inj (Option.some.inj (p.injective he))
  have hc : #(anchors p).toFinset = m := by
    rw [List.toFinset_card_of_nodup hd,anchors,List.length_ofFn]
  have heq := eq_of_subset_of_card_le sub (by omega)
  rcases h with hl|hr
  · rw [← heq, List.mem_toFinset] at hl
    exact (separate p hl).1 rfl
  · rw [← heq, List.mem_toFinset] at hr
    exact (separate p hr).2 rfl

private theorem reverseBlock {S : Finset X} (ha : oneBlock u S) (hb : oneBlock v Sᶜ)
    (hs : #S ≤ m) (ht : #Sᶜ ≤ m) : contrary m u v := by
  intro p
  have hf : left p ∈ Sᶜ ∨ right p ∈ Sᶜ → ∃ a ∈ anchors p, a ∈ S := by
    intro hw
    simpa only [compl_compl] using forced ht p hw
  rw [blockVote ha,blockVote hb]
  by_cases h1 : left p ∈ S <;> by_cases h2 : right p ∈ S
  · simp [mem_compl,h1,h2]
  · have hA := hf (Or.inr (mem_compl.mpr h2))
    have hB := forced hs p (Or.inl h1)
    rw [ite_eq_left hA,ite_eq_left hB]
    norm_num [h1,h2]
  · have hA := hf (Or.inl (mem_compl.mpr h1))
    have hB := forced hs p (Or.inr h2)
    rw [ite_eq_left hA,ite_eq_left hB]
    norm_num [h1,h2]
  · simp [mem_compl,h1,h2]

/-- The negative endpoint consists of complementary blocks of bounded size, `thm:opposite`. -/
theorem opposite {X A B : Type} [Fintype X] {m : ℕ} (hm : 1 ≤ m)
    (hn : m + 2 ≤ Fintype.card X) {u : X → A} {v : X → B} (hu : proper u) (hv : proper v) :
    index m u v .larger = -1 ↔
      ∃ S : Finset X, oneBlock u S ∧ oneBlock v Sᶜ ∧ #S ≤ m ∧ #Sᶜ ≤ m := by
  rw [extremum hm hn hu hv (Or.inr rfl)]
  simp only [neg_one_mul]
  constructor
  · intro h
    let S := univ.filter (mate u)
    have hu' : oneBlock u S := uniqueBlock hm hn hu h (by simp [S])
    have hv' : oneBlock v Sᶜ := uniqueBlock hm hn hv (flipContrary h) (by
      intro x
      simp only [S,mem_compl,mem_filter,mem_univ,true_and]
      exact (exclusive hm hn hu h x).symm)
    exact ⟨S,hu',hv',short hm h hu hu' hv',
      short hm (flipContrary h) hv hv' (by rwa [compl_compl])⟩
  rintro ⟨S,ha,hb,hs,ht⟩
  exact reverseBlock ha hb hs ht

end TupleAgreement
