module

public import CostBases.Witness

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CostBases

variable {A V : Type}

private def spent (T : Finset A) (f : A → A) :=
  T.filter fun x => f x ≠ x ∧ f x ∈ T

private lemma grow {f : A → A} (hf : Function.Involutive f)
    {T : Finset A} {a : A} (ha : a ∈ T) (h : f a ∉ T) :
    #(spent T f) + 2 ≤ #(spent (insert (f a) T) f) := by
  have n : f a ≠ a := fun e => h (e.symm ▸ ha)
  have na : a ∉ spent T f := fun k => h (mem_filter.mp k).2.2
  have nb : f a ∉ insert a (spent T f) :=
    fun k => (mem_insert.mp k).elim n (fun t => h (mem_filter.mp t).1)
  have sub : insert (f a) (insert a (spent T f)) ⊆ spent (insert (f a) T) f := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact mem_filter.mpr ⟨mem_insert_self _ _, by rw [hf a]; exact n.symm,
        by rw [hf a]; exact mem_insert_of_mem ha⟩
    rcases mem_insert.mp hx with rfl|hx
    · exact mem_filter.mpr ⟨mem_insert_of_mem ha,n,mem_insert_self _ _⟩
    obtain ⟨u,v,w⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_insert_of_mem u,v,mem_insert_of_mem w⟩
  simpa only [card_insert_of_notMem nb,card_insert_of_notMem na] using card_le_card sub

private lemma force {T : Finset A} {f g : A → A} (hf : Function.Involutive f)
    (h : 2 * #T ≤ #(spent T f) + #(spent T g) + 2)
    (hm : ∀ J : Finset A, T ⊆ J → 2 * #J ≤ #(spent J f) + #(spent J g) + 2 → #J ≤ #T) :
    ClosedOn T f := by
  intro a ha
  by_contra n
  have a1 := grow hf ha n
  have a2 : spent T g ⊆ spent (insert (f a) T) g := by
    intro x hx
    obtain ⟨u,v,w⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_insert_of_mem u,v,mem_insert_of_mem w⟩
  have b := card_le_card a2
  have e := card_insert_of_notMem n
  have c := hm (insert (f a) T) (subset_insert _ _) (by omega)
  omega

private lemma partition (T : Finset A) (f : A → A) :
    #(spent T f) + #(fixedOn T f) ≤ #T := by
  have h : spent T f ⊆ T.filter fun x => ¬f x = x :=
    fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩
  have c := card_le_card h
  have d := card_filter_add_card_filter_not (s := T) (fun x => f x = x)
  unfold fixedOn
  omega

/-- A closed region containing a prescribed vertex has at most two fixed points for some choice of region. See `lem:component`. -/
theorem component (A : Type) [Fintype A] (f g : A → A)
    (hf : Function.Involutive f) (hg : Function.Involutive g) (a : A) :
    ∃ T : Finset A, a ∈ T ∧ ClosedOn T f ∧ ClosedOn T g ∧
      #(fixedOn T f) + #(fixedOn T g) ≤ 2 := by
  let P (T : Finset A) := a ∈ T ∧ 2 * #T ≤ #(spent T f) + #(spent T g) + 2
  obtain ⟨T,ht,m⟩ := (univ.filter P).exists_max_image card
    ⟨{a},mem_filter.mpr ⟨mem_univ _,mem_singleton_self _,by rw [card_singleton];omega⟩⟩
  obtain ⟨ha,h⟩ := (mem_filter.mp ht).2
  have hm (J : Finset A) (s : T ⊆ J) (d : 2 * #J ≤ #(spent J f) + #(spent J g) + 2) :
      #J ≤ #T := m J (mem_filter.mpr ⟨mem_univ _,s ha,d⟩)
  refine ⟨T,ha,force hf h hm,force (g := f) hg (by omega)
    (fun J s d => hm J s (by omega)),?_⟩
  have k := partition T f
  have l := partition T g
  omega

end CostBases
