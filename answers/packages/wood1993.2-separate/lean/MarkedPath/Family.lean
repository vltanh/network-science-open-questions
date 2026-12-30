module

public import MarkedPath.Vertex

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace MarkedPath
open Node

variable {V : Type}

variable {H : Core V} {i : Node V} {F : Family V}

theorem crossingBound (p : pack H i F) (D : Node V → Prop) (A : Finset (Edge V))
    (hi : D i) (ht : ¬D T)
    (barrier : ∀ c d, link H c d → D c → ¬ D d → (c,d) ∈ A) :
    F.card ≤ A.card ∧ (A.card ≤ F.card → A ⊆ F.biUnion (used i)) := by
  have cross (l) (v : Node V) (h : Steps (link H) v l T) (hv : D v) :
      ∃ e, e ∈ A ∧ e ∈ used v l := by
    induction l generalizing v with
    | nil => exact (ht ((show v = T from h) ▸ hv)).elim
    | cons y l ih =>
      rw [Steps] at h
      by_cases hy : D y
      · obtain ⟨e,he,hu⟩ := ih y h.2 hy
        exact ⟨e,he,mem_insert_of_mem hu⟩
      · exact ⟨(v,y),barrier _ _ h.1 hv hy,mem_insert_self _ _⟩
  let Z := fun l => ∃ e, e ∈ A ∧ e ∈ used i l
  let f := fun l => if h : Z l then h.choose else (S,T)
  have mem (l) (hl : l ∈ F) : f l ∈ A ∧ f l ∈ used i l := by
    have h : Z l := cross l i (p.1 _ hl).1 hi
    unfold f
    rw [dite_eq_left h]
    exact h.choose_spec
  have inj : Set.InjOn f ↑F := by
    intro l hl r hr he
    by_contra hn
    exact disjoint_left.mp (p.2 _ hl _ hr hn) (mem _ hl).2 (he.symm ▸ (mem _ hr).2)
  have sub : F.image f ⊆ A := image_subset_iff.mpr (fun l hl => (mem l hl).1)
  have sz := card_image_of_injOn inj
  refine ⟨sz ▸ card_le_card sub, fun h => ?_⟩
  rw [← eq_of_subset_of_card_le sub (by omega)]
  intro e he
  obtain ⟨l,hl,rfl⟩ := mem_image.mp he
  exact mem_biUnion.mpr ⟨l,hl,(mem _ hl).2⟩

theorem atMost (p : pack H i F) (hi : i ≠ T) : F.card ≤ 3 := by
  have h := crossingBound p (· ≠ T) (exits H) hi (by simp) (by
    intro a b l _ h
    have e : b = T := by simpa using h
    subst b
    cases a <;> simp [link,exits] at l ⊢
    exact l)
  simpa [exits] using h.1

/-- Only the gate can supply a positive violated inequality. See `lem:source`. -/
theorem source (V : Type) (H : Core V) (i : Node V) (F : Family V) (m : Bool)
    (h : hit H i F m) : i = U ∧ F.card = 3 := by
  obtain ⟨hi,p,lb,_,_,cost⟩ := h
  have k : F.card = 3 := by have := atMost p hi;omega
  refine ⟨?_,k⟩
  cases i with
  | T => contradiction
  | U => rfl
  | O x =>
    have h := crossingBound p (fun i => ∃ y, i = O y) {(O H.d,T)} ⟨x,rfl⟩
      (by simp) (by
        rintro _ d l ⟨y,rfl⟩ n
        cases d <;> simp [link] at n l ⊢
        exact l)
    simp [k] at h
  | K =>
    have h := crossingBound p (· = K) {(K,U)} rfl (by simp) (by
      rintro _ d l rfl _
      cases d <;> simp [link] at l ⊢)
    simp [k] at h
  | W =>
    have h := crossingBound p (· = W) {(W,T)} rfl (by simp) (by
      rintro _ d l rfl _
      cases d <;> simp [link] at l ⊢)
    simp [k] at h
  | S =>
    have h := crossingBound p (fun i => i = S ∨ i = O H.z) (marks H) (.inl rfl)
      (by simp) (by
        rintro _ d l (rfl|rfl) n <;> cases d <;>
          simp [link,marks,aug,H.out,H.az.symm] at l n ⊢
        · contradiction
        · exact H.dz l.symm
        · exact l)
    have sub := h.2 (by simp [marks,k])
    have bound := sum_le_sum_of_subset_of_nonneg (f := (test H).b) sub (by
      intro e _ _
      simp [test]
      split <;> norm_num)
    unfold price at cost
    have bad := bound.trans_lt cost
    norm_num [test,marks,k] at bad

end MarkedPath
