module

public import LastCycles.Charges

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {A B : Type} {E : Finset (A × A)} {H : Finset (B × B)}
  {q : A → ℕ} {p : B → ℕ} {d : ℕ} {x : ℝ}

def eL (A B : Type) : A × A ↪ (A ⊕ B) × (A ⊕ B) :=
  Function.Embedding.inl.prodMap Function.Embedding.inl

def eR (A B : Type) : B × B ↪ (A ⊕ B) × (A ⊕ B) :=
  Function.Embedding.inr.prodMap Function.Embedding.inr

def direct (E : Finset (A × A)) (H : Finset (B × B)) : Finset ((A ⊕ B) × (A ⊕ B)) :=
  E.map (eL A B) ∪ H.map (eR A B)

lemma direct_iff {r : (A ⊕ B) × (A ⊕ B)} :
    r ∈ direct E H ↔ (∃ a ∈ E, eL A B a = r) ∨ (∃ b ∈ H, eR A B b = r) := by
  simp only [direct,mem_union,mem_map]

lemma el_not_er (a : A × A) (b : B × B) : eL A B a ≠ eR A B b := by
  intro h
  have he : (Sum.inl a.1 : A ⊕ B) = Sum.inr b.1 := congrArg Prod.fst h
  cases he

lemma direct_disjoint (E : Finset (A × A)) (H : Finset (B × B)) :
    Disjoint (E.map (eL A B)) (H.map (eR A B)) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨a,_,rfl⟩ := mem_map.mp hx
  obtain ⟨b,_,hb⟩ := mem_map.mp hy
  exact el_not_er a b hb.symm

lemma direct_size (E : Finset (A × A)) (H : Finset (B × B)) :
    #(direct E H) = #E + #H := by
  rw [direct,card_union_of_disjoint (direct_disjoint E H),card_map,card_map]

lemma direct_empty : direct E H = ∅ ↔ E = ∅ ∧ H = ∅ := by
  simp only [direct,union_eq_empty,map_eq_empty]

lemma direct_oriented (he : oriented E) (hh : oriented H) : oriented (direct E H) := by
  intro r hr ht
  rcases direct_iff.mp hr with ⟨a,ha,rfl⟩|⟨b,hb,rfl⟩ <;>
    rcases direct_iff.mp ht with ⟨c,hc,h⟩|⟨e,h₁,h⟩
  · exact he a ha ((eL A B).injective (show eL A B c = eL A B a.swap from h) ▸ hc)
  · exact el_not_er a.swap e h.symm
  · exact el_not_er c b.swap h
  exact hh b hb ((eR A B).injective (show eR A B e = eR A B b.swap from h) ▸ h₁)

lemma erase_direct_L (a : A × A) (E : Finset (A × A)) (H : Finset (B × B)) :
    (direct E H).erase (eL _ _ a) = direct (E.erase a) H := by
  have hn : eL A B a ∉ H.map (eR A B) :=
    fun h => by obtain ⟨b,_,hb⟩ := mem_map.mp h; exact el_not_er a b hb.symm
  rw [direct,erase_union_distrib,erase_eq_of_notMem hn,direct,map_erase]

lemma erase_direct_R (b : B × B) (E : Finset (A × A)) (H : Finset (B × B)) :
    (direct E H).erase (eR _ _ b) = direct E (H.erase b) := by
  have hn : eR A B b ∉ E.map (eL A B) :=
    fun h => by obtain ⟨a,_,ha⟩ := mem_map.mp h; exact el_not_er a b ha
  rw [direct,erase_union_distrib,erase_eq_of_notMem hn,direct,map_erase]

lemma direct_sum (E : Finset (A × A)) (H : Finset (B × B))
    (F : ((A ⊕ B) × (A ⊕ B)) → ℝ) :
    ∑ e ∈ direct E H, F e =
      ∑ e ∈ E, F (eL A B e) + ∑ e ∈ H, F (eR A B e) := by
  rw [direct,sum_union (direct_disjoint E H),sum_map,sum_map]

lemma charge_split :
    (∀ z, Sum.elim q p z ≤ d) ↔ (∀ a, q a ≤ d) ∧ (∀ b, p b ≤ d) := by
  simp [Sum.forall]

lemma raiseL (q : A → ℕ) (p : B → ℕ) (a : A) :
    raise (Sum.elim q p) (.inl a) = Sum.elim (raise q a) p := by
  funext z
  cases z <;> simp [raise]

lemma raiseR (q : A → ℕ) (p : B → ℕ) (b : B) :
    raise (Sum.elim q p) (.inr b) = Sum.elim q (raise p b) := by
  funext z
  cases z <;> simp [raise]

lemma reserveL (q : A → ℕ) (p : B → ℕ) (e : A × A) :
    reserve (Sum.elim q p) (eL _ _ e) = Sum.elim (reserve q e) p := by
  change raise (raise (Sum.elim q p) (.inl e.1)) (.inl e.2) = _
  rw [raiseL,raiseL]; rfl

lemma reserveR (q : A → ℕ) (p : B → ℕ) (e : B × B) :
    reserve (Sum.elim q p) (eR _ _ e) = Sum.elim q (reserve p e) := by
  change raise (raise (Sum.elim q p) (.inr e.1)) (.inr e.2) = _
  rw [raiseR,raiseR]; rfl

lemma charged_elim [Fintype A] [Fintype B] (q : A → ℕ) (p : B → ℕ) :
    charged (Sum.elim q p) = (charged q).disjSum (charged p) := by
  ext z
  cases z <;> simp [charged]

end LastCycles
