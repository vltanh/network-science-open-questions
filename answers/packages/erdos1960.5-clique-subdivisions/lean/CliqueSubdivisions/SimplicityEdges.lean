module

public import CliqueSubdivisions.SimplicityWordLaw
public import CliqueSubdivisions.Core

@[expose] public section

namespace CliqueSubdivisions.Simplicity

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {n m : ℕ}

abbrev Label (n : ℕ) := Fin (n.choose 2)

def ends (e : Label n) := (edgeLabels n e).val

lemma ends_card (e : Label n) : (ends e).card = 2 :=
  (mem_powersetCard.mp (edgeLabels n e).property).2

lemma ends_inj (n : ℕ) : Function.Injective (ends (n := n)) :=
  fun _ _ h => (edgeLabels n).injective (Subtype.ext h)

lemma pair_cases {a b c d : Fin n} (hab : a ≠ b) (h : ({a,b} : Finset (Fin n)) = {c,d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a = c ∨ a = d := by simpa using (show a ∈ ({c,d} : Finset (Fin n)) by rw [← h]; simp)
  have hb : b = c ∨ b = d := by simpa using (show b ∈ ({c,d} : Finset (Fin n)) by rw [← h]; simp)
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (hab (ha.trans hb.symm)).elim
  · exact Or.inl ⟨ha,hb⟩
  · exact Or.inr ⟨ha,hb⟩
  exact (hab (ha.trans hb.symm)).elim

def vertex (A : Finset (Fin n)) : Fin A.card ≃ A :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm

def name (A : Finset (Fin n)) (j : Fin A.card) := (vertex A j).val

lemma name_mem (A : Finset (Fin n)) (j : Fin A.card) : name A j ∈ A :=
  (vertex A j).property

lemma name_inj (A : Finset (Fin n)) : Function.Injective (name A) :=
  fun _ _ h => (vertex A).injective (Subtype.ext h)

lemma name_surj {A : Finset (Fin n)} {v : Fin n} (h : v ∈ A) : ∃ j, name A j = v := by
  refine ⟨(vertex A).symm ⟨v,h⟩, ?_⟩
  simp [name]

def bundle (A : Finset (Fin n)) (w : Word A.card m) (i : Slot m) :=
  ({name A (w i), name A (w (turn i))} : Finset (Fin n))

lemma bundle_turn (A : Finset (Fin n)) (w : Word A.card m) (i : Slot m) :
    bundle A w (turn i) = bundle A w i := by
  rw [bundle,bundle,turn_turn,pair_comm]

def readEdges (A : Finset (Fin n)) (w : Word A.card m) : EdgeSet n :=
  univ.filter fun e => ∃ i, ends e = bundle A w i

def Lists (A : Finset (Fin n)) (T : EdgeSet n) (w : Word A.card m) (e : Fin m ≃ T) :=
  ∀ i : Slot m, ends (e i.1).val = bundle A w i

def Realizes (A : Finset (Fin n)) (T : EdgeSet n) (w : Word A.card m) :=
  ∃ e : Fin m ≃ T, Lists A T w e

def Inside (A : Finset (Fin n)) (T : EdgeSet n) := ∀ e ∈ T, ends e ⊆ A

def legal (A : Finset (Fin n)) (m : ℕ) :=
  univ.filter fun T : EdgeSet n => T.card = m ∧ Inside A T ∧ Thick (host T) A

variable {A : Finset (Fin n)} {T : EdgeSet n} {w : Word A.card m}

lemma unique_edges (h : Realizes A T w) : readEdges A w = T := by
  obtain ⟨e,he⟩ := h
  ext f
  constructor
  · intro hf
    obtain ⟨i,hi⟩ := (mem_filter.mp hf).2
    rw [ends_inj _ (hi.trans (he i).symm)]
    exact (e _).property
  intro hf
  refine mem_filter.mpr ⟨mem_univ _, ⟨(e.symm ⟨f,hf⟩,false),?_⟩⟩
  simpa using he (e.symm ⟨f,hf⟩,false)

lemma realized_card (h : Realizes A T w) : T.card = m := by
  obtain ⟨e,_⟩ := h
  simpa using (Fintype.card_congr e).symm

lemma realized_inside (h : Realizes A T w) : Inside A T := by
  rw [← unique_edges h]
  intro f hf
  obtain ⟨i,hi⟩ := (mem_filter.mp hf).2
  rw [hi,bundle]
  simp [insert_subset_iff,name_mem]

lemma realized_simple (h : Realizes A T w) : Simple w := by
  obtain ⟨e,he⟩ := h
  have hn (i : Slot m) : w i ≠ w (turn i) := by
    intro hh
    have hc := ends_card (e i.1).val
    rw [he i,bundle,hh] at hc
    simp at hc
  refine ⟨hn,?_⟩
  intro i j hij
  have hb : bundle A w i = bundle A w j := by
    rw [bundle,bundle,show w i = w j from congrArg Prod.fst hij,
      show w (turn i) = w (turn j) from congrArg Prod.snd hij]
  have hfst := e.injective (Subtype.ext (ends_inj _ ((he i).trans (hb.trans (he j).symm))))
  by_cases hs : i.2 = j.2
  · exact Prod.ext hfst hs
  have ht : turn i = j := Prod.ext hfst (by
    change (!_ ) = _
    cases hi : i.2 <;> cases hj : j.2 <;> simp [hi,hj] at hs ⊢)
  exact (hn i (by rw [ht]; exact congrArg Prod.fst hij)).elim

lemma realized_adj (h : Realizes A T w) (u v : Fin n) :
    (host T).Adj u v ↔ ∃ i, name A (w i) = u ∧ name A (w (turn i)) = v := by
  constructor
  · rintro ⟨huv,e,he,he'⟩
    rw [← unique_edges h] at he
    obtain ⟨i,hi⟩ := (mem_filter.mp he).2
    rcases pair_cases huv (he'.symm.trans hi) with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · exact ⟨i,hu.symm,hv.symm⟩
    exact ⟨turn i,hu.symm,by rw [turn_turn,hv]⟩
  rintro ⟨i,rfl,rfl⟩
  have hn := (name_inj A).ne ((realized_simple h).1 i)
  obtain ⟨e,he⟩ := h
  exact ⟨hn, (e i.1).val, (e i.1).property, he i⟩

lemma realized_degree (h : Realizes A T w) (j : Fin A.card) :
    freq w j = (nbr (host T) A (name A j)).card := by
  apply card_bij (fun i _ => name A (w (turn i)))
  · intro i hi
    exact mem_filter.mpr ⟨name_mem _ _, (realized_adj h _ _).mpr
      ⟨i,congrArg _ (mem_filter.mp hi).2,rfl⟩⟩
  · intro i hi k hk he
    exact (realized_simple h).2 (Prod.ext
      ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm) (name_inj A he))
  intro v hv
  obtain ⟨i,hj,hv'⟩ := (realized_adj h _ _).mp (mem_filter.mp hv).2
  exact ⟨i,mem_filter.mpr ⟨mem_univ _, name_inj A hj⟩,hv'⟩

lemma realized_eligible (h : Realizes A T w) :
    Eligible w ↔ T ∈ legal A m := by
  constructor
  · intro hw
    refine mem_filter.mpr ⟨mem_univ _,realized_card h,realized_inside h, ?_⟩
    intro v hv
    obtain ⟨j,rfl⟩ := name_surj hv
    rw [← realized_degree h]
    exact hw.2 j
  intro ht
  refine ⟨realized_simple h,fun j => ?_⟩
  rw [realized_degree h]
  exact (mem_filter.mp ht).2.2.2 _ (name_mem A j)

lemma read_realizes (h : Simple w) : Realizes A (readEdges A w) w := by
  have hx (j : Fin m) : ∃ e : ↥(readEdges A w), ends e.val = bundle A w (j,false) := by
    let p := bundle A w (j,false)
    have hp : p ∈ (univ : Finset (Fin n)).powersetCard 2 :=
      mem_powersetCard.mpr ⟨subset_univ _, card_pair ((name_inj A).ne (h.1 _))⟩
    let f := (edgeLabels n).symm ⟨p,hp⟩
    have hf : ends f = p := by simp [ends,f]
    exact ⟨⟨f,mem_filter.mpr ⟨mem_univ _,⟨(j,false),hf⟩⟩⟩,hf⟩
  choose g hg using hx
  have hg' (i : Slot m) : ends (g i.1).val = bundle A w i := by
    obtain ⟨j,b⟩ := i
    cases b
    · exact hg j
    exact (hg j).trans (bundle_turn A w (j,false)).symm
  have hgi : Function.Injective g := by
    intro j k he
    have hb : bundle A w (j,false) = bundle A w (k,false) :=
      (hg j).symm.trans (by rw [he,hg])
    rcases pair_cases ((name_inj A).ne (h.1 (j,false))) hb with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · have : (j,false) = (k,false) := h.2 (Prod.ext (name_inj A ha) (name_inj A hb))
      exact congrArg Prod.fst this
    have : (j,false) = turn (k,false) := h.2 (Prod.ext (name_inj A ha)
      (by change w (turn (j,false)) = w (turn (turn (k,false))); rw [turn_turn]; exact name_inj A hb))
    exact congrArg Prod.fst this
  have hgs : Function.Surjective g := by
    intro e
    obtain ⟨i,hi⟩ := (mem_filter.mp e.property).2
    exact ⟨i.1,Subtype.ext (ends_inj _ ((hg' i).trans hi.symm))⟩
  exact ⟨Equiv.ofBijective g ⟨hgi,hgs⟩, hg'⟩

def edgeCounts (A : Finset (Fin n)) (T : EdgeSet n) (i : ℕ) :=
  (A.filter fun v => (nbr (host T) A v).card = i+4).card

def extra (A : Finset (Fin n)) (T : EdgeSet n) :=
  ∑ v ∈ A, ((nbr (host T) A v).card - 2)

lemma realized_counts (h : Realizes A T w) : wordCounts w = edgeCounts A T := by
  funext i
  apply card_bij (fun j _ => name A j)
  · intro j hj
    exact mem_filter.mpr ⟨name_mem _ _, by rw [← realized_degree h]; exact (mem_filter.mp hj).2⟩
  · intro _ _ _ _ he; exact name_inj A he
  intro v hv
  obtain ⟨j,rfl⟩ := name_surj (mem_filter.mp hv).1
  exact ⟨j,mem_filter.mpr ⟨mem_univ _,by rw [realized_degree h]; exact (mem_filter.mp hv).2⟩,rfl⟩

lemma realized_extra (h : Realizes A T w) (he : Eligible w) :
    2*m = 2*A.card + extra A T := by
  refine (sum_extra w he.2).trans (congrArg (2*A.card + ·) ?_)
  unfold extra
  rw [sum_subtype A (fun v => Iff.rfl)]
  apply Fintype.sum_equiv (vertex A)
  intro j
  rw [realized_degree h]
  rfl

end

end CliqueSubdivisions.Simplicity
