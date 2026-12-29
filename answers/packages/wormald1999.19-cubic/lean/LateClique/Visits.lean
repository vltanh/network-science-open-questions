module

public import LateClique.Pairs
public import LateClique.Past

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {n L t b d i j W : ℕ} {ω : Drawing n L} {p : Slot L} {v : Fin n}

variable {χ ψ : Pattern L} {r : Block b L}
variable {ν : Slot L → Fin d} {S T : Finset (Fin n)}

/-- The slots of a vertex have distinct visit indices. Their order within a block is irrelevant. -/
def visitLabels (ω : Drawing n L) (ν : Slot L → Fin d) :=
  Function.Injective (fun p => (ω p, ν p))

lemma visits_exist (h : withinCap d ω (2*L)) :
    ∃ ν : Slot L → Fin d, visitLabels ω ν := by
  have he (v : Fin n) : Nonempty ({p // ω p = v} ↪ Fin d) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Fintype.card_subtype,Fintype.card_fin,countAt,earlier_all] using h v
  let e v := Classical.choice (he v)
  refine ⟨fun p => e (ω p) ⟨p,rfl⟩,?_⟩
  intro p q hh
  obtain ⟨hv,hj⟩ := Prod.mk.inj hh
  change e (ω p) ⟨p,rfl⟩ = e (ω q) ⟨q,rfl⟩ at hj
  have h' : e (ω p) ⟨p,rfl⟩ = e (ω p) ⟨q,hv.symm⟩ := by
    have hq (x : Fin n) (h : ω q = x) : e (ω q) ⟨q,rfl⟩ = e x ⟨q,h⟩ := by
      subst x
      rfl
    exact hj.trans (hq _ hv.symm)
  exact congrArg Subtype.val ((e _).injective h')

def missingVisits (ω : Drawing n L) (ν : Slot L → Fin d) :=
  (univ.image fun p => (ω p,ν p))ᶜ

lemma missing_card (h : visitLabels ω ν) :
    #(missingVisits ω ν) = d*n-2*L := by
  rw [missingVisits,card_compl,card_image_of_injective _ h,card_univ]
  simp [Slot,mul_comm]

def reads (ω : Drawing n L) (S : Finset (Fin n)) : Pattern L :=
  fun p => decide (ω p ∈ S)

lemma pairs_of_cut (h : separated (pastGraph ω L) S) : pairsOnly (reads ω S) := by
  intro a
  have h₁ : ω (a,false) ∈ S ↔ ω (a,true) ∈ S := by
    constructor
    · intro hv
      by_contra hh
      exact h _ hv _ hh ⟨a,a.isLt,Or.inl ⟨rfl,rfl⟩⟩
    intro hv
    by_contra hh
    exact h _ hv _ hh ⟨a,a.isLt,Or.inr ⟨rfl,rfl⟩⟩
  simp [monochrome,reads,h₁]

def visitCount (b : ℕ) (ω : Drawing n L) (ν : Slot L → Fin d) (S : Finset (Fin n))
    (u : Block b L × Fin d) :=
  #(univ.filter fun p => block b p = u.1 ∧ ν p = u.2 ∧ ω p ∈ S)

lemma visit_bound (hb : 0 < b) (ω : Drawing n L) (ν : Slot L → Fin d)
    (S : Finset (Fin n)) (u : Block b L × Fin d) :
    visitCount b ω ν S u ≤ 2*b :=
  (card_le_card (fun _ hp => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2.1⟩)).trans
    (block_bound hb _)

def combine (ω : Drawing n L) (ν : Slot L → Fin d)
    (f : Fin d → Finset (Fin n)) : Pattern L :=
  fun p => decide (ω p ∈ f (ν p))

lemma combined_profile (b : ℕ) (ω : Drawing n L) (ν : Slot L → Fin d)
    (f : Fin d → Finset (Fin n)) (r : Block b L) :
    profile b (combine ω ν f) r = ∑ j : Fin d, visitCount b ω ν (f j) (r,j) := by
  unfold profile visitCount
  rw [card_filter]
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [Finset.sum_eq_single (ν p)]
  · simp [combine]
  · intro j _ hj
    simp [Ne.symm hj]
  simp

lemma reads_profile (b : ℕ) (ω : Drawing n L) (ν : Slot L → Fin d)
    (S : Finset (Fin n)) (r : Block b L) :
    profile b (reads ω S) r = ∑ j : Fin d, visitCount b ω ν S (r,j) :=
  combined_profile b ω ν (fun _ => S) r

lemma read_same (h : visitCount b ω ν S = visitCount b ω ν T) :
    profile b (reads ω S) = profile b (reads ω T) := by
  funext r
  rw [reads_profile _ _ ν,reads_profile _ _ ν T,h]

end LateClique
