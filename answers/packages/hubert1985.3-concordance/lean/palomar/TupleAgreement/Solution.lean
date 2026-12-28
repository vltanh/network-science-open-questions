module

public import TupleAgreement.Bounds

public section
open Finset
open scoped Classical
open TupleAgreement

namespace TupleAgreementChallenge

theorem triple {X A : Type} (u : X → A) (p : Panel X 1) :
    vote u p = (if u (anchor p 0) = u (left p) then 1 else 0) -
      (if u (anchor p 0) = u (right p) then 1 else 0) := by
  exact TupleAgreement.triple u p

theorem counts {X A B : Type} [Fintype X] (m : ℕ) (u : X → A) (v : X → B) :
    raw m u v = (#(outcome m u v 1) : ℚ) - #(outcome m u v (-1)) ∧
    #(window m u v .joint) = #(outcome m u v 1) + #(outcome m u v (-1)) := by
  exact TupleAgreement.counts m u v

theorem conditional {X A B : Type} [Fintype X] (m : ℕ) (u : X → A) (v : X → B) (w : Mode)
    (h : (window m u v w).Nonempty) :
    let W := window m u v w
    index m u v w = (#(W ∩ outcome m u v 1) : ℚ) / #W -
      (#(W ∩ outcome m u v (-1)) : ℚ) / #W ∧
    -1 ≤ index m u v w ∧ index m u v w ≤ 1 := by
  exact TupleAgreement.conditional m u v w h

theorem centered {X A B : Type} [Fintype X] (m : ℕ) (u : X → A) (v : X → B) :
    ∑ π : Equiv.Perm X, raw m u (v ∘ π) = 0 := by
  exact TupleAgreement.centered m u v

theorem chance {X A B : Type} [Fintype X] (m : ℕ) (u : X → A) (v : X → B)
    {w : Mode} (hw : w ≠ .joint) :
    ∑ π : Equiv.Perm X, index m u (v ∘ π) w = 0 := by
  exact TupleAgreement.chance m u v hw

theorem singletonLaw {X : Type} [Fintype X] {m : ℕ} (hm : 1 ≤ m)
    (hn : m + 2 ≤ Fintype.card X) (s t : X) :
    (window m (exception s) (exception t) .joint).Nonempty ∧
      index m (exception s) (exception t) .joint = if s = t then 1 else -1 := by
  exact TupleAgreement.singletonLaw hm hn s t

theorem bias {X : Type} [Fintype X] {m : ℕ} (hm : 1 ≤ m)
    (hn : m + 2 ≤ Fintype.card X) (s : X) :
    (∑ t : X, index m (exception s) (exception t) .joint) / Fintype.card X =
      2 / (Fintype.card X : ℚ) - 1 := by
  exact TupleAgreement.bias hm hn s

theorem detects {X A : Type} [Fintype X] {m : ℕ} (hm : 1 ≤ m)
    (hn : m + 2 ≤ Fintype.card X) (u : X → A) (s t : X) :
    (∃ p : Panel X m, left p = s ∧ right p = t ∧ vote u p = 1) ↔ mate u s ∧ u s ≠ u t := by
  exact TupleAgreement.detects hm hn u s t

theorem extremum {X A B : Type} [Fintype X] {m : ℕ} (hm : 1 ≤ m)
    (hn : m + 2 ≤ Fintype.card X) {u : X → A} {v : X → B} (hu : proper u) (hv : proper v)
    {σ : ℚ} (hσ : σ = 1 ∨ σ = -1) :
    index m u v .larger = σ ↔ ∀ p : Panel X m, vote u p = σ * vote v p := by
  exact TupleAgreement.extremum hm hn hu hv hσ

theorem identity {X A B : Type} [Fintype X] {m : ℕ} (hm : 1 ≤ m)
    (hn : m + 2 ≤ Fintype.card X) {u : X → A} {v : X → B} (hu : proper u) (hv : proper v) :
    index m u v .larger = 1 ↔ same u v := by
  exact TupleAgreement.identity hm hn hu hv

theorem opposite {X A B : Type} [Fintype X] {m : ℕ} (hm : 1 ≤ m)
    (hn : m + 2 ≤ Fintype.card X) {u : X → A} {v : X → B} (hu : proper u) (hv : proper v) :
    index m u v .larger = -1 ↔
      ∃ S : Finset X, oneBlock u S ∧ oneBlock v Sᶜ ∧ #S ≤ m ∧ #Sᶜ ≤ m := by
  exact TupleAgreement.opposite hm hn hu hv

theorem kernel {X A I : Type} [Fintype X] [Fintype I] {m : ℕ} (hm : 1 ≤ m)
    (hn : m + 2 ≤ Fintype.card X) (u : I → X → A) (h : ∀ i, proper (u i)) (w : I → ℚ) :
    0 ≤ ∑ i : I, ∑ j : I, w i * w j * index m (u i) (u j) .larger := by
  exact TupleAgreement.kernel hm hn u h w

theorem blockLaw {X B : Type} [Fintype X] {m : ℕ} (hm : 1 ≤ m)
    (hn : m + 2 ≤ Fintype.card X) {v : X → B} {S : Finset X} (hv : oneBlock v S)
    (hr : 2 ≤ #S) (hr' : #S < Fintype.card X) (s : X) :
    (window m (exception s) v .joint).Nonempty ∧
      index m (exception s) v .joint = if s ∈ S then -1 else 1 := by
  exact TupleAgreement.blockLaw hm hn hv hr hr' s

theorem blockBias {X B : Type} [Fintype X] {m : ℕ} (hm : 1 ≤ m)
    (hn : m + 2 ≤ Fintype.card X) {v : X → B} {S : Finset X} (hv : oneBlock v S)
    (hr : 2 ≤ #S) (hr' : #S < Fintype.card X) :
    (∑ s : X, index m (exception s) v .joint) / Fintype.card X =
      1 - 2 * (#S:ℚ) / (Fintype.card X : ℚ) := by
  exact TupleAgreement.blockBias hm hn hv hr hr'

theorem meanSupport {X A B : Type} [Fintype X] (m : ℕ) (u : X → A) (v : X → B) :
    (Fintype.card (Panel X m):ℚ) *
        (∑ π : Equiv.Perm X, (#(window m u (v ∘ π) .joint):ℚ)) =
      (Fintype.card (Equiv.Perm X):ℚ) * #(active m u) * #(active m v) := by
  exact TupleAgreement.meanSupport m u v

theorem biasBound {X A B : Type} [Fintype X] {m : ℕ} (hm : 1 ≤ m)
    (hn : m + 2 ≤ Fintype.card X) {u : X → A} {v : X → B} (hu : proper u) (hv : proper v) :
    let H := (univ : Finset (Equiv.Perm X)).filter fun π : Equiv.Perm X => (window m u (v ∘ π) .joint).Nonempty
    let μ := (∑ π ∈ H, index m u (v ∘ π) .joint) / (#H:ℚ)
    let t := (↑(max #(active m u) #(active m v)):ℚ) / Fintype.card (Panel X m)
    H.Nonempty ∧ t - 1 ≤ μ ∧ μ ≤ 1 - t := by
  exact TupleAgreement.biasBound hm hn hu hv

end TupleAgreementChallenge
