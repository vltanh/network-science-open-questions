module

public import HakimiCircuits.Offer

@[expose] public section

open Finset
open scoped Classical

namespace HakimiCircuits

/-- Maximization when up is true, minimization otherwise. -/
def Improves (up : Bool) (old new : ℕ) : Prop :=
  if up then old ≤ new else new ≤ old

def PrefersHigh (up : Bool) (f z : ℕ) : Prop :=
  if up then f ≤ z else z ≤ f

variable {A B : Adj} {V U : Finset ℕ} {s t v i j x y k m : ℕ}

variable {d σ τ : ℕ → ℕ} {D h : ℕ}

variable {P : Finset ℕ} {up : Bool}

theorem Improves.refl (up : Bool) (k : ℕ) : Improves up k k := by
  cases up <;> simp [Improves]

theorem Improves.trans {a b c : ℕ} (h : Improves up a b) (k : Improves up b c) :
    Improves up a c := by
  cases up <;> simp [Improves] at * <;> omega

theorem improve_slope {a b f z x y : ℕ}
    (he : b + f*y + z*x = a + f*x + z*y)
    (h : if PrefersHigh up f z then x ≤ y else y ≤ x) : Improves up a b := by
  cases up <;> simp [Improves,PrefersHigh] at *
  · split at h
    · nlinarith
    · nlinarith
  · split at h
    · nlinarith
    · nlinarith

theorem improve_one (up : Bool) (hf : Fits A σ d V s) (hp : Offers P V d s)
    (hi : i ∈ actors A V) (out : σ i ∉ P) :
    ∃ j ∈ V, j ∉ actors A V ∧ σ j ∈ P ∧ Fits A (σ ∘ swapAt i j) d V s ∧
      Improves up (score A σ d V) (score A (σ ∘ swapAt i j) d V) := by
  have hm := hf.labels.mem _ (mem_filter.mp hi).1
  let cond := PrefersHigh up (row A V i) (factor A V d σ i)
  have choose : ∃ j ∈ V, j ∉ actors A V ∧ σ j ∈ P ∧
      min s (d (σ i)) ≤ d (σ j) ∧ (if cond then d (σ i) ≤ d (σ j) else d (σ j) ≤ d (σ i)) := by
    by_cases h : cond
    · obtain ⟨j,hj,hj',hh⟩ := spare_slot hf hi out (filter_subset _ _) hp.sub
        (hp.high _ hm out)
      obtain ⟨hp',hu⟩ := mem_filter.mp hh
      exact ⟨j,hj,hj',hp',le_trans (min_le_right _ _) hu,by simpa [h] using hu⟩
    · obtain ⟨j,hj,hj',hh⟩ := spare_slot hf hi out (filter_subset _ _) hp.sub
        (hp.low _ hm out)
      obtain ⟨hp',hu,hv⟩ := mem_filter.mp hh
      exact ⟨j,hj,hj',hp',hu,by simpa [h] using hv⟩
  obtain ⟨j,hj,hj',hslot,hc,hs⟩ := choose
  have hf' := hf.swap hi hj hj' hc
  refine ⟨j,hj,hj',hslot,hf',?_⟩
  have ha (a) (h : a ∈ (actors A V).erase i) : (σ ∘ swapAt i j) a = σ a := by
    obtain ⟨h₁,h₂⟩ := mem_erase.mp h
    simp [swapAt,h₁,ne_of_mem_of_not_mem h₂ hj']
  have he := score_affine hf hf' hi ha
  have equ : (σ ∘ swapAt i j) i = σ j := by simp [swapAt]
  rw [equ] at he
  exact improve_slope he hs

theorem restrict_aux (up : Bool) (hp : Offers P V d s) (hf : Fits A σ d V s)
    (hn : ∀ i ∈ actors A V, i ∉ U → σ i ∈ P) :
    ∃ τ, Fits A τ d V s ∧ Limited P A V τ ∧
      Improves up (score A σ d V) (score A τ d V) := by
  induction U using Finset.induction_on generalizing σ with
  | empty => exact ⟨σ,hf,fun i hi => hn i hi (notMem_empty _),Improves.refl _ _⟩
  | @insert i U hi ih =>
    by_cases he : i ∈ actors A V ∧ σ i ∉ P
    · obtain ⟨j,hj,hj',hs,hf',hc⟩ := improve_one up hf hp he.1 he.2
      have haux (a) (ha : a ∈ actors A V) (hu : a ∉ U) : (σ ∘ swapAt i j) a ∈ P := by
        by_cases h : a=i
        · subst a; simpa [swapAt] using hs
        · simpa [swapAt,h,ne_of_mem_of_not_mem ha hj'] using hn a ha (by simp [h,hu])
      obtain ⟨τ,hτ,hp',hq⟩ := ih hf' haux
      exact ⟨τ,hτ,hp',hc.trans hq⟩
    · apply ih hf
      intro a ha hu
      by_cases h : a=i
      · subst a
        by_contra hn'
        exact he ⟨ha,hn'⟩
      exact hn a ha (by simp [h,hu])

theorem restrict_score (up : Bool) (hp : Offers P V d s) (hf : Fits A σ d V s) :
    ∃ τ, Fits A τ d V s ∧ Limited P A V τ ∧
      Improves up (score A σ d V) (score A τ d V) :=
  restrict_aux (U:=V) up hp hf fun _ hi h => False.elim (h (mem_filter.mp hi).1)

end HakimiCircuits
