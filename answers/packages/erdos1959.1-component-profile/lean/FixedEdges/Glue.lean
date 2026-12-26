module

public import FixedEdges.Slots

/-! At a fixed placement the internal connected graphs may be chosen independently. -/

public noncomputable section
open SimpleGraph Finset
open scoped Classical

namespace FixedEdges

variable {I : Type} {k e : I → ℕ} {n : ℕ} {G : SimpleGraph (Fin n)}
variable {θ : Place k n}

abbrev Chain (k e : I → ℕ) :=
  (i : I) → {H : SimpleGraph (Fin (k i)) // H.Connected ∧ H.edgeSet.ncard = e i}

private def glue (θ : Place k n) (D : Chain k e) : SimpleGraph (Fin n) where
  Adj x y := ∃ (i : I) (a b : Fin (k i)), θ ⟨i, a⟩ = x ∧ θ ⟨i, b⟩ = y ∧ (D i).val.Adj a b
  symm := by
    constructor
    rintro x y ⟨i, a, b, rfl, rfl, h⟩
    exact ⟨i, b, a, rfl, rfl, h.symm⟩
  loopless := by
    constructor
    rintro _ ⟨i, a, b, rfl, hx, h⟩
    have : b = a := by simpa using θ.injective hx
    exact h.ne this.symm

variable {D : Chain k e}

private lemma glue_adj (i : I) (a b : Fin (k i)) :
    (glue θ D).Adj (θ ⟨i, a⟩) (θ ⟨i, b⟩) ↔ (D i).val.Adj a b := by
  constructor
  · rintro ⟨j, x, y, ha, hb, h⟩
    have hx := θ.injective ha
    cases hx
    have hy := θ.injective hb
    have he : y = b := by simpa using hy
    exact he ▸ h
  · exact fun h => ⟨i, a, b, rfl, rfl, h⟩

private lemma glue_piece (θ : Place k n) (D : Chain k e) (i : I) :
    piece (glue θ D) θ i = (D i).val := by
  ext a b
  exact glue_adj i a b

private lemma glue_reachable {u v : Fin n} (h : (glue θ D).Reachable u v) :
    (θ.symm u).1 = (θ.symm v).1 := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ hx ih =>
    apply ih.trans
    obtain ⟨i, a, b, ha, hb, _⟩ := hx
    rw [← ha, ← hb, θ.symm_apply_apply, θ.symm_apply_apply]

private lemma glue_split (θ : Place k n) (D : Chain k e) : Split (glue θ D) e θ := by
  constructor
  · rintro ⟨i, a⟩ ⟨j, b⟩
    constructor
    · intro h
      simpa only [Equiv.symm_apply_apply] using glue_reachable h
    · intro he
      change i = j at he
      subst j
      let f : (D i).val →g glue θ D :=
        ⟨fun x => θ ⟨i, x⟩, fun {x y} h => (glue_adj i x y).mpr h⟩
      exact ((D i).property.1.preconnected a b).map f
  · intro i
    rw [glue_piece]
    exact (D i).property.2

private lemma glue_back (hk : ∀ i, 0 < k i) (hs : Split G e θ) :
    glue θ (e := e) (fun i => ⟨piece G θ i, split_connected hk hs i, hs.2 i⟩) = G := by
  ext x y
  constructor
  · rintro ⟨i, a, b, rfl, rfl, h⟩
    exact h
  · intro h
    obtain ⟨⟨i, a⟩, rfl⟩ := θ.surjective x
    obtain ⟨⟨j, b⟩, rfl⟩ := θ.surjective y
    have he : i = j := (hs.1 _ _).mp h.reachable
    subst j
    exact ⟨i, a, b, rfl, rfl, h⟩

private def glueEquiv (hk : ∀ i, 0 < k i) (e : I → ℕ) (θ : Place k n) :
    Chain k e ≃ {G // Split G e θ} where
  toFun D := ⟨glue θ D, glue_split θ D⟩
  invFun H i := ⟨piece H.val θ i, split_connected hk H.property i, H.property.2 i⟩
  left_inv D := by
    funext i
    exact Subtype.ext (glue_piece θ D i)
  right_inv H := Subtype.ext (glue_back hk H.property)

lemma graphs_per_place [Fintype I] (hk : ∀ i, 0 < k i) (e : I → ℕ) (θ : Place k n) :
    Nat.card {G // Split G e θ} = ∏ i, connectedCount (k i) (e i) := by
  rw [← Nat.card_congr (glueEquiv hk e θ), Nat.card_pi]
  rfl

end FixedEdges
