module

public import CostBases.Orbit

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CostBases

variable {A V : Type}

private def switch (T : Finset A) (f g : A → A) (u : A) := if u ∈ T then g u else f u

variable {S T : Finset A} {L : A → A → Prop} {f g : A → A} {w : A → ℝ}

private lemma validSwitch (hf : Valid S L f) (hg : Valid S L g)
    (cf : ClosedOn T f) (cg : ClosedOn T g) : Valid S L (switch T f g) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    by_cases h : x ∈ T
    · simp only [switch,h,cg x h,↓reduceIte,hg.1 x]
    have n : f x ∉ T := fun k => h (by simpa only [hf.1 x] using cf _ k)
    simp only [switch,h,n,↓reduceIte,hf.1 x]
  · intro x
    by_cases h : x ∈ T
    · simpa only [switch,h,↓reduceIte] using hg.2.1 x
    simpa only [switch,h,↓reduceIte] using hf.2.1 x
  intro x hx
  by_cases h : x ∈ T
  · simpa only [switch,h,↓reduceIte] using hg.2.2 x hx
  simpa only [switch,h,↓reduceIte] using hf.2.2 x hx

private lemma prices [Fintype A] (T : Finset A) (w : A → ℝ) (f g : A → A) :
    price w f + price w g = price w (switch T f g) + price w (switch T g f) := by
  simp only [price,moved,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ T
  · simp only [switch,h,↓reduceIte,add_comm]
  simp only [switch,h,↓reduceIte]

private lemma disj [Fintype A] (T : Finset A) (f : A → A) :
    Disjoint (moved f) (fixedOn T f) :=
  disjoint_left.mpr fun _ h k => (mem_filter.mp h).2 (mem_filter.mp k).2

private lemma fix_mem (T : Finset A) (f : A → A) (i) :
    i ∈ fixedOn T f ↔ i ∈ T ∧ f i = i := mem_filter

private lemma mov_mem [Fintype A] (f : A → A) (i) :
    i ∈ moved f ↔ f i ≠ i := by simp [moved]

private lemma counts [Fintype A] (T : Finset A) (f g : A → A) :
    #(moved f) + #(fixedOn T f) = #(moved (switch T f g)) + #(fixedOn T g) := by
  have eq : fixedOn T g = fixedOn T (switch T f g) := by
    ext i
    rw [fix_mem,fix_mem]
    by_cases h : i ∈ T <;> simp [switch,h]
  rw [eq,← card_union_of_disjoint (disj _ _),← card_union_of_disjoint (disj _ _)]
  congr 1
  ext i
  simp only [mem_union,fix_mem,mov_mem]
  by_cases h : i ∈ T
  · simp only [h,true_and,ne_eq]
    exact iff_of_true (em' _) (em' _)
  simp [h,switch]

private lemma switchBest [Fintype A] (hf : Best S L w f) (hg : Best S L w g)
    (cf : ClosedOn T f) (cg : ClosedOn T g) :
    Best S L w (switch T f g) ∧ #(fixedOn T f) = #(fixedOn T g) := by
  have v := validSwitch hf.1 hg.1 cf cg
  have v' := validSwitch hg.1 hf.1 cg cf
  obtain ⟨l,m⟩ := hf.2 _ v
  obtain ⟨l',m'⟩ := hg.2 _ v'
  obtain ⟨e,p⟩ := (add_eq_add_iff_eq_and_eq l l').mp (prices T w f g)
  have h := m e
  have k := m' p
  have u := counts T f g
  have z := counts T g f
  refine ⟨⟨v,?_⟩,by omega⟩
  intro r hr
  obtain ⟨a,b⟩ := hf.2 _ hr
  exact ⟨e ▸ a,fun q => le_trans (by omega : #(moved (switch T f g)) ≤ #(moved f))
    (b (e.trans q))⟩

/-- The covered sets of optimum matchings have the basis exchange property. See `lem:exchange`. -/
theorem exchange (A : Type) [Fintype A] (S : Finset A) (L : A → A → Prop)
    (w : A → ℝ) : Matroid.ExchangeProperty (Attained S L w) := by
  rintro B D ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩ a ⟨h,k⟩
  have af : f a ≠ a := (mem_filter.mp h).2
  have ag : g a = a := by
    by_contra n
    exact k (mem_filter.mpr ⟨mem_univ _,n⟩)
  obtain ⟨T,ha,cf,cg,cap⟩ := component A f g hf.1.1 hg.1.1 a
  obtain ⟨best,eq⟩ := switchBest hf hg cf cg
  have aG : a ∈ fixedOn T g := mem_filter.mpr ⟨ha,ag⟩
  have gpos := card_pos.mpr (show (fixedOn T g).Nonempty from ⟨a,aG⟩)
  obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < #(fixedOn T f))
  have fone := card_le_one.mp (by omega : #(fixedOn T f) ≤ 1)
  have gone := card_le_one.mp (by omega : #(fixedOn T g) ≤ 1)
  have bt := (mem_filter.mp hb).1
  have bf := (mem_filter.mp hb).2
  have bg : g b ≠ b := by
    intro q
    have ba := gone _ (mem_filter.mpr ⟨bt,q⟩) _ aG
    exact af (ba ▸ bf)
  refine ⟨b,⟨mem_filter.mpr ⟨mem_univ _,bg⟩,fun t => (mem_filter.mp t).2 bf⟩,
    switch T f g,best,?_⟩
  ext x
  simp only [Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff,mem_coe,
    mov_mem]
  by_cases xt : x ∈ T
  · have ef : f x = x ↔ x = b := ⟨fun e => fone _ (mem_filter.mpr ⟨xt,e⟩) _ hb,
      fun e => by subst x; exact bf⟩
    have eg : g x = x ↔ x = a := ⟨fun e => gone _ (mem_filter.mpr ⟨xt,e⟩) _ aG,
      fun e => by subst x; exact ag⟩
    simp only [switch,xt,↓reduceIte,ne_eq,ef,eg]
    have n : b ≠ a := fun e => af (e ▸ bf)
    by_cases z : x = b
    · simp [z,n]
    simp [z]
  have nb : x ≠ b := fun e => xt (e.symm ▸ bt)
  have na : x ≠ a := fun e => xt (e.symm ▸ ha)
  simp [switch,xt,nb,na]

end CostBases
