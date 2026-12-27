module

public import SparseColours.Chain

/-! Low-degree moment support and extension after identifying the attachments of a finite motif. -/

@[expose] public section

namespace SparseColours

open scoped BigOperators Classical

noncomputable section

theorem low_moment {V : Type*} [Fintype V] (q : ℕ) [NeZero q] (r : ℕ)
    (x : Multiset (Pair V)) (vs : List V) (h : ℕ → ℝ) (hz : ∀ d, q ≤ d → h d = 0) :
    (vs.map (fun v => h (star x v).card)).prod * feasible q r x =
      (vs.map (fun v => h (star x v).card)).prod * feasible q r (prune vs x) := by
  by_cases h0 : (vs.map (fun v => h (star x v).card)).prod = 0
  · simp only [h0, zero_mul]
  have peel : ∀ y : Multiset (Pair V), y ≤ x → peelable q vs y := by
    induction vs with
    | nil => intro y hy; exact trivial
    | cons v vs ih =>
      intro y hy
      rw [List.map_cons, List.prod_cons, ← ne_eq, mul_ne_zero_iff] at h0
      rw [peelable]
      refine ⟨?_, ih h0.2 (dropAt y v) ((Multiset.filter_le _ _).trans hy)⟩
      have hc : (star x v).card < q := lt_of_not_ge (fun hge => h0.1 (hz _ hge))
      exact lt_of_le_of_lt (Multiset.card_le_card (Multiset.filter_le_filter _ hy)) hc
  unfold feasible
  rw [peel_all q (peel x le_rfl) le_rfl]

theorem peel_join {V : Type*} [Fintype V] {q : ℕ}
    {x y : Multiset (Pair V)} {vs : List V} (hs : peelable q vs x) (hy : y ≤ x)
    (ws : List V) (ht : ∀ z : Multiset (Pair V), z ≤ x → peelable q ws z) :
    peelable q (vs ++ ws) y := by
  induction vs generalizing x y with
  | nil => exact ht y hy
  | cons v vs ih =>
    rw [peelable] at hs
    rw [List.cons_append, peelable]
    exact ⟨lt_of_le_of_lt (Multiset.card_le_card (Multiset.filter_le_filter _ hy)) hs.1,
      ih hs.2 (Multiset.filter_le_filter _ hy) (fun z hz => ht z (hz.trans (Multiset.filter_le _ x)))⟩

/-- Overlapping peeling orders can be concatenated on the support of a product of weights. -/
theorem block_moment {V : Type*} [Fintype V] (q : ℕ) [NeZero q] (r : ℕ)
    (x : Multiset (Pair V)) (blocks : List (List V)) (h : List V → ℝ)
    (hz : ∀ vs, h vs ≠ 0 → peelable q vs x) :
    (blocks.map h).prod * feasible q r x =
      (blocks.map h).prod * feasible q r (prune blocks.flatten x) := by
  by_cases h0 : (blocks.map h).prod = 0
  · simp only [h0, zero_mul]
  have peel : ∀ y : Multiset (Pair V), y ≤ x → peelable q blocks.flatten y := by
    induction blocks with
    | nil => intro y hy; exact trivial
    | cons vs blocks ih =>
      intro y hy
      rw [List.map_cons, List.prod_cons, ← ne_eq, mul_ne_zero_iff] at h0
      rw [List.flatten_cons]
      exact peel_join (hz vs h0.1) hy _ (ih h0.2)
  unfold feasible
  rw [peel_all q (peel x le_rfl) le_rfl]

theorem avoid_one (q : ℕ) (ban : Fin q → Option (Fin q))
    (ha : ∀ d, ∃ i, ban i ≠ some d) :
    ∃ f : Fin q → Fin q, Function.Injective f ∧ ∀ i, ban i ≠ some (f i) := by
  let fs := Finset.univ.filter (fun f : Fin q → Fin q => Function.Injective f)
  have hf : fs.Nonempty := ⟨id, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.injective_id⟩⟩
  let bad (f : Fin q → Fin q) := Finset.univ.filter (fun i => ban i = some (f i))
  obtain ⟨f, hm, optimal⟩ := Finset.exists_min_image fs (fun f => (bad f).card) hf
  have inj : Function.Injective f := (Finset.mem_filter.mp hm).2
  refine ⟨f, inj, ?_⟩
  intro i hi
  obtain ⟨j,hj⟩ := ha (f i)
  have hne : i ≠ j := fun e => hj (e ▸ hi)
  let g := f ∘ (Equiv.swap i j)
  have gm : g ∈ fs :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, inj.comp (Equiv.swap i j).injective⟩
  have bi : ban i ≠ some (g i) := by
    simp [g, hi, inj.ne hne]
  have bj : ban j ≠ some (g j) := by simpa [g] using hj
  apply not_lt.mpr (optimal g gm)
  apply Finset.card_lt_card
  refine ⟨?_, ?_⟩
  · intro k hk
    have he := (Finset.mem_filter.mp hk).2
    have ki : k ≠ i := by intro e; subst k; exact bi he
    have kj : k ≠ j := by intro e; subst k; exact bj he
    rw [show g k = f k from congrArg f (Equiv.swap_apply_of_ne_of_ne ki kj)] at he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
  · intro sub
    exact bi (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))).2

theorem lift_motif {V : Type*} (q : ℕ) (S : Finset V) (edge : V → V → Prop)
    (sym : ∀ {v w}, edge v w → edge w v) (a b : V → Fin q) (ban : Fin q → Option (Fin q))
    (inside : ∀ v ∈ S, ∀ w ∈ S, edge v w → a v ≠ a w)
    (outside : ∀ v ∉ S, ∀ w ∉ S, edge v w → b v ≠ b w)
    (attach : ∀ v ∈ S, ∀ w ∉ S, edge v w → ban (a v) = some (b w))
    (ha : ∀ d, ∃ i, ban i ≠ some d) :
    ∃ c : V → Fin q, (∀ w ∉ S, c w = b w) ∧ ∀ v w, edge v w → c v ≠ c w := by
  obtain ⟨f, inj, proper⟩ := avoid_one q ban ha
  have cross (v : V) (hv : v ∈ S) (w : V) (hw : w ∉ S) (e : edge v w) :
      f (a v) ≠ b w := fun he =>
    proper (a v) ((attach v hv w hw e).trans (congrArg some he.symm))
  refine ⟨fun v => if v ∈ S then f (a v) else b v, ?_, ?_⟩
  · intro v hv; exact ite_eq_right hv
  · intro v w e
    dsimp only
    split_ifs with hv hw hw
    · exact inj.ne (inside v hv w hw e)
    · exact cross v hv w hw e
    · exact (cross w hw v hv (sym e)).symm
    · exact outside v hv w hw e

end

end SparseColours
