module

public import HakimiCircuits.Affine

@[expose] public section

open Finset
open scoped Classical

namespace HakimiCircuits

/-- Each excluded position has enough alternatives on both sides. -/
structure Offers (P V : Finset ℕ) (d : ℕ → ℕ) (s : ℕ) : Prop where
  sub : P ⊆ V
  low : ∀ i ∈ V, i ∉ P →
    2*s ≤ (P.filter (fun j => min s (d i) ≤ d j ∧ d j ≤ d i)).card
  high : ∀ i ∈ V, i ∉ P →
    2*s ≤ (P.filter (fun j => d i ≤ d j)).card

def swapAt (i j a : ℕ) : ℕ :=
  if a=i then j else if a=j then i else a

def Limited (P : Finset ℕ) (A : Adj) (V : Finset ℕ) (σ : ℕ → ℕ) : Prop :=
  ∀ i ∈ actors A V, σ i ∈ P

variable {A B : Adj} {V U : Finset ℕ} {s t v i j x y k m : ℕ}

variable {d σ τ : ℕ → ℕ} {D h : ℕ}

variable {P : Finset ℕ}

theorem Fits.actor_bound (hf : Fits A σ d V s) : (actors A V).card ≤ 2*s := by
  have hs : actors A V ⊆ V := filter_subset _ _
  have he := hf.graph.mass_eq V
  rw [hf.edges] at he
  rw [he]
  unfold total
  calc
    _ = ∑ _ ∈ actors A V, 1 := by simp
    _ ≤ ∑ j ∈ actors A V, row A V j :=
      sum_le_sum fun _ hj => (mem_filter.mp hj).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (by intros; omega)

theorem spare_slot (hf : Fits A σ d V s)
    (hi : i ∈ actors A V) (hout : σ i ∉ P)
    (hu : U ⊆ P) (hv : P ⊆ V) (hc : 2*s ≤ U.card) :
    ∃ j ∈ V, j ∉ actors A V ∧ σ j ∈ U := by
  have hcard : (((actors A V).erase i).image σ).card < U.card :=
    lt_of_le_of_lt card_image_le (lt_of_lt_of_le (card_erase_lt_of_mem hi)
      (le_trans hf.actor_bound hc))
  obtain ⟨y,hy,hn⟩ := exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨j,hj,he⟩ := hf.labels.onto y (hv (hu hy))
  refine ⟨j,hj,?_,he ▸ hy⟩
  intro hji
  have hne : j ≠ i := by intro e; subst j; exact hout (he.symm ▸ hu hy)
  exact hn (mem_image.mpr ⟨j,mem_erase.mpr ⟨hne,hji⟩,he⟩)

theorem swapAt_twice (i j a : ℕ) : swapAt i j (swapAt i j a) = a := by
  by_cases hi : a=i
  · subst a
    by_cases he : j=i
    · subst j; simp [swapAt]
    · simp [swapAt,he]
  by_cases hj : a=j
  · subst a; simp [swapAt,hi]
  · simp [swapAt,hi,hj]

theorem swapAt_mem (hi : i ∈ V) (hj : j ∈ V) (hx : x ∈ V) :
    swapAt i j x ∈ V := by
  unfold swapAt
  split
  · exact hj
  · split <;> assumption

theorem Labels.swap (p : Labels V σ) (hi : i ∈ V) (hj : j ∈ V) :
    Labels V (σ ∘ swapAt i j) where
  mem := fun _ hx => p.mem _ (swapAt_mem hi hj hx)
  inj := by
    intro a ha b hb he
    have hm := p.inj _ (swapAt_mem hi hj ha) _ (swapAt_mem hi hj hb) he
    simpa only [swapAt_twice] using congrArg (swapAt i j) hm
  onto := by
    intro a ha
    obtain ⟨x,hx,h⟩ := p.onto _ ha
    exact ⟨_,swapAt_mem hi hj hx,by simp [swapAt_twice,h]⟩

theorem Fits.swap (hf : Fits A σ d V s) (hi : i ∈ actors A V)
    (hj : j ∈ V) (hj' : j ∉ actors A V)
    (hd : min s (d (σ i)) ≤ d (σ j)) :
    Fits A (σ ∘ swapAt i j) d V s := by
  have hi' := (mem_filter.mp hi).1
  refine ⟨hf.graph,hf.labels.swap hi' hj,hf.edges,?_⟩
  intro a ha
  by_cases h : a=i
  · subst a
    have h1 := hf.cap _ hi'
    have h2 := hf.graph.cost hi'
    rw [hf.edges] at h2
    simp only [Function.comp_apply,swapAt,ite_true]
    omega
  by_cases h' : a=j
  · subst a
    rw [inactive hj hj']
    omega
  · simpa [swapAt,h,h'] using hf.cap a ha

end HakimiCircuits
