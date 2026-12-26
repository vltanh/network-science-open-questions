module

public import FactorObstructions.Interpolation

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

def paired (G : Graph V E) (z : E → ℝ) : Prop :=
  ∀ S a b, a ≠ b → G.cut S = {a,b} → z a = z b

omit [Fintype V] in
lemma Relax.paired (r : G.Relax 1 3 x) : G.paired x := by
  have aux (S : Finset V) (a b : E) (hn : a ≠ b) (hc : G.cut S = {a,b}) : x a ≤ x b := by
    have hs : (G.cut S).card < 3 := by rw [hc,card_pair hn]; decide
    have ha : ({a} : Finset E) ⊆ G.cut S := by simp [hc]
    have ht := r.valid _ hs _ ha (by simp)
    simp only [blossom,hc,sum_pair hn,mem_singleton,hn.symm,↓reduceIte] at ht
    linarith
  intro S a b hn hc
  exact le_antisymm (aux _ _ _ hn hc) (aux S _ _ hn.symm (hc.trans (pair_comm _ _)))

omit [Fintype V] in
lemma paired.blossom_pair (hp : G.paired x) (hn : a ≠ b) (hc : G.cut S = {a,b}) :
    1 ≤ G.blossom x S {a} := by
  simp only [blossom,hc,sum_pair hn,mem_singleton,hn.symm,↓reduceIte]
  linarith [hp _ _ _ hn hc]

omit [Fintype V] in
lemma paired.relax (hp : G.paired x) (hg : G.Bridgeless)
    (hl : ∀ e, 0 ≤ x e) (hu : ∀ e, x e ≤ 1) (hv : ∀ v, ∑ e ∈ G.star v, x e ≤ 2) :
    G.Relax 1 3 x := by
  refine ⟨hl,hu,hv,?_⟩
  intro S hs A ha ho
  have hc : (G.cut S).card = 2 ∧ A.card = 1 := by
    have := card_le_card ha
    have := hg S
    rw [Nat.odd_iff] at ho
    omega
  obtain ⟨a,b,hn,hab⟩ := card_eq_two.mp hc.1
  obtain ⟨e, rfl⟩ := card_eq_one.mp hc.2
  rw [singleton_subset_iff,hab,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl
  · exact hp.blossom_pair hn hab
  exact hp.blossom_pair hn.symm (hab.trans (pair_comm _ _))

omit [Fintype V] in
lemma paired.const (G : Graph V E) (a : ℝ) : G.paired (fun _ => a) :=
  fun _ _ _ _ _ => rfl

omit [Fintype V] in
lemma paired.neg (hp : G.paired x) : G.paired (fun e => -x e) := by
  intro S a b hn hc
  simp only [hp _ _ _ hn hc]

omit [Fintype V] in
lemma paired.linear {y : E → ℝ} (hp : G.paired x) (hq : G.paired y) (u v : ℝ) :
    G.paired (fun e => u * x e + v * y e) := by
  intro S a b hn hc
  simp only [hp _ _ _ hn hc,hq _ _ _ hn hc]

noncomputable def full (G : Graph V E) (d : ℝ) : Finset V :=
  univ.filter fun v => ((G.star v).card : ℝ) = d

variable {d : ℝ}

lemma mem_full : v ∈ G.full d ↔ ((G.star v).card : ℝ) = d := by simp [full]

def Down (G : Graph V E) (F : Finset V) (z : E → ℝ) : Prop :=
  G.paired z ∧ ∀ v ∈ F, ∑ e ∈ G.star v, z e ≤ 0

end FactorObstructions.Graph
