module

public import FactorObstructions.MergeColors

@[expose] public section

open Finset SimpleGraph
open scoped Classical

namespace FactorObstructions.Barrier

universe u

variable {W : Type u} {I : Type*} [Fintype W] [Fintype I] {H : SimpleGraph W}
  {f : W → Option I} {v u : W} {i j : I}

/-- A deficient coloring in which no deleted vertex can be restored
by combining two retained classes. -/
structure Normal (H : SimpleGraph W) (f : W → Option I) : Prop extends Bad H f where
  many : ∀ v, f v = none → ∀ a b : Option I,
    ¬ ∀ u, H.Adj v u → f u = none ∨ f u = a ∨ f u = b

lemma Bad.nonempty (h : Bad H f) : Nonempty I := by
  by_contra hi
  have he (u : W) : f u = none := by
    cases hi' : f u with
    | none => rfl
    | some i => exact (hi ⟨i⟩).elim
  have hd : count f none = Fintype.card W := by simp [count,he]
  have := h.short
  unfold cost at this
  omega

lemma normalize (h : Bad H f) : ∃ g : W → Option I, Normal H g := by
  let C (n : ℕ) := ∃ g : W → Option I, Bad H g ∧ count g none = n
  have he : ∃ n, C n := ⟨_,f,h,rfl⟩
  obtain ⟨g,hg,hn⟩ := Nat.find_spec he
  refine ⟨g,hg,?_⟩
  intro v hv a b ht
  obtain ⟨r⟩ := hg.nonempty
  let i := a.getD r
  let j := b.getD r
  have hm (u : W) (ha : H.Adj v u) : g u = none ∨ g u = some i ∨ g u = some j := by
    rcases ht u ha with hu|hu|hu
    · exact .inl hu
    · rw [hu]
      cases a <;> simp [i]
    rw [hu]
    cases b <;> simp [j]
  have hb : Bad H (join g v i j) :=
    ⟨joins hg.agrees hm,lt_of_le_of_lt (Nat.mul_le_mul_left _ (cost_bound hv i j)) hg.short⟩
  have ht' := Nat.find_min' he (show C (count (join g v i j) none) from ⟨_,hb,rfl⟩)
  have hd := count_drop hv i j
  omega

lemma normal_of_missing (H : SimpleGraph W)
    (hn : ¬∃ M : H.Subgraph, M.IsPerfectMatching) :
    ∃ (I : Type u) (_ : Fintype I) (f : W → Option I), Normal H f := by
  obtain ⟨I,hi,f,h⟩ := color_of_missing H hn
  let : Fintype I := hi
  obtain ⟨g,hg⟩ := normalize h
  exact ⟨I,hi,g,hg⟩

lemma Normal.twin (h : Normal H f) (he : ∀ w, H.Adj v w → H.Adj u w)
    (hv : f v = none) : f u = none := by
  by_contra hu
  apply h.many v hv (f u) none
  intro w hw
  rcases h.agrees _ _ (he w hw) with h₁|h₁|h₁
  · contradiction
  · exact .inl h₁
  exact .inr (.inl h₁.symm)

lemma Normal.three (h : Normal H f) {a b c : W}
    (ht : ∀ w, H.Adj v w → w = a ∨ w = b ∨ w = c) (hv : f v = none) :
    f a ≠ none ∧ f b ≠ none ∧ f c ≠ none ∧ f a ≠ f b := by
  refine ⟨?_,?_,?_,?_⟩
  · intro ha
    apply h.many v hv (f b) (f c)
    intro w hw
    rcases ht w hw with rfl|rfl|rfl <;> simp [ha]
  · intro hb
    apply h.many v hv (f a) (f c)
    intro w hw
    rcases ht w hw with rfl|rfl|rfl <;> simp [hb]
  · intro hc
    apply h.many v hv (f a) (f b)
    intro w hw
    rcases ht w hw with rfl|rfl|rfl <;> simp [hc]
  intro he
  apply h.many v hv (f b) (f c)
  intro w hw
  rcases ht w hw with rfl|rfl|rfl <;> simp [he]

end FactorObstructions.Barrier
