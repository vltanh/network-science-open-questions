module

public import LastCycles.Lists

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

def supports (T : Finset V) (G : Graph V) (E : Finset (V × V)) :=
  ∀ e ∈ E, e.1 ∈ T ∧ e.2 ∈ T ∧ G e.1 e.2

def thin (k : ℕ) (G : Graph V) :=
  ∀ (T : Finset V), #T ≤ k → ∀ E, oriented E → supports T G E → #E ≤ #T

def excess (m : ℕ) :=
  univ.filter fun E : Finset (Fin m × Fin m) => oriented E ∧ m < #E

def witness (k : ℕ) (G : Graph V) :=
  ∑ m ∈ range (k+1), ∑ E ∈ excess m, placed E G

def rareEvent (k : ℕ) (G : Graph V) := indicator (fun J => ¬thin k J) G

lemma witness_limit (hd : 2 ≤ d) (hS : 0 ≤ S) (k : ℕ) :
    Tendsto (fun n => prefixAvg d n S (witness k)) atTop (𝓝 0) := by
  have hh (m) (_ : m ∈ range (k+1)) :
      Tendsto (fun n => ∑ E ∈ excess m, prefixAvg d n S (placed E)) atTop (𝓝 0) := by
    have ht := tendsto_finsetSum (excess m) fun E he => embedding_vanishes hd hS
      (mem_filter.mp he).2.1 (by rw [Fintype.card_fin]; exact (mem_filter.mp he).2.2)
    simpa only [sum_const_zero] using ht
  have h := tendsto_finsetSum _ hh
  simp only [sum_const_zero] at h
  apply h.congr'
  refine .of_forall fun n => ?_
  dsimp only [prefixAvg]
  unfold witness
  rw [runTo_sum _ _ _ _ _ _ (fun m J => ∑ E ∈ excess m, placed E J)]
  exact sum_congr rfl fun _ _ => (runTo_sum _ _ _ _ _ _ placed).symm

lemma witness_nonneg (k : ℕ) (G : Graph V) : 0 ≤ witness k G :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold placed; positivity

lemma witness_le (hm : m ≤ k) {H : Finset (Fin m × Fin m)} (he : H ∈ excess m)
    {p : Fin m ↪ V} (h : present H p G) : 1 ≤ witness k G := by
  have hb : 1 ≤ placed H G := by
    have h' : (placements H G).Nonempty := ⟨p,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    unfold placed
    exact_mod_cast (show 1 ≤ #(placements H G) from card_pos.mpr h')
  refine hb.trans ?_
  unfold witness
  refine le_trans ?_ (single_le_sum (f:=fun m => ∑ E ∈ excess m, placed E G)
    (fun _ _ => sum_nonneg fun _ _ => by unfold placed; positivity)
    (mem_range.mpr (show m < k+1 by omega)))
  exact single_le_sum (f:=fun E => placed E G) (fun _ _ => by unfold placed; positivity) he

lemma witness_capture (hT : #T ≤ k) (ho : oriented E) (he : supports T G E)
    (hb : #T < #E) : 1 ≤ witness k G := by
  let b : Fin (#T) ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let p : Fin (#T) ↪ V := b.toEmbedding.trans (Function.Embedding.subtype _)
  let g := p.prodMap p
  let H := univ.filter fun e : Fin (#T) × Fin (#T) => g e ∈ E
  have hh : H.map g = E := by
    ext e
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_map.mp h
      exact (mem_filter.mp ha).2
    intro ha
    obtain ⟨x,hx⟩ := b.surjective ⟨e.1,(he e ha).1⟩
    obtain ⟨y,hy⟩ := b.surjective ⟨e.2,(he e ha).2.1⟩
    have hz : g (x,y) = e := Prod.ext (congrArg Subtype.val hx) (congrArg Subtype.val hy)
    exact mem_map.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,hz.symm ▸ ha⟩,hz⟩
  have hc : #H = #E := by rw [← hh,card_map]
  have h₁ : oriented H := fun e ha h => ho (g e) (mem_filter.mp ha).2 (mem_filter.mp h).2
  have h₂ : present H p G := fun e ha => (he _ (mem_filter.mp ha).2).2.2
  exact witness_le hT (mem_filter.mpr ⟨mem_univ _,h₁,hb.trans_eq hc.symm⟩) h₂

omit [Fintype V] in
lemma rare_range (k : ℕ) (G : Graph V) : rareEvent k G ∈ Set.Icc 0 1 := by
  unfold rareEvent indicator
  split <;> simp

lemma rare_le (k : ℕ) (G : Graph V) : rareEvent k G ≤ witness k G := by
  unfold rareEvent indicator
  split
  · rename_i h
    unfold thin at h
    push Not at h
    obtain ⟨T,hT,E,ho,he,hb⟩ := h
    exact witness_capture hT ho he hb
  exact witness_nonneg _ _

lemma rare_limit (hd : 2 ≤ d) (hS : 0 ≤ S) (k : ℕ) :
    Tendsto (fun n => prefixAvg d n S (rareEvent k)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (witness_limit hd hS k)
    (.of_forall fun _ => (runTo_range (rare_range k) _ _ _ _ _).1)
    (.of_forall fun _ => runTo_mono (empty_valid _ _) (fun _ _ => rare_le _ _) _ _ _)

end LastCycles
