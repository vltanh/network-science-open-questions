module

public import BalancedExchange.Spread

@[expose] public section
open Finset
namespace BalancedExchange

open Sum
variable {q m n h p t : ℕ} {hm : 0 < m} {x : Layout q m n}

theorem label_exits (loads : ExactLoads x hm p h) (height : h < n)
    (cap : 2*p ≤ m) (hp : 0 < p) (hn : 2 ≤ n) (ok : obeys x) (all : ∀ i, merged x i) :
    2*q + min m (h*p) ≤ changed (separate q m n) x := by
  let U := (univ : Finset (Fin (min m (h*p)))).image (initialIndex m h p)
  have inj : Function.Injective (initialIndex m h p) := by
    intro a b e
    exact Fin.ext (congrArg (fun x : Fin m => x.val) e)
  have sub : (univ : Finset (Couple q)).disjSum U ⊆ oldDepartures x := by
    intro l hl
    rcases l with (⟨i, _|_⟩ | i)
    · exact first_departure hn ok all i
    · exact second_departure ok all i
    · have mem : i ∈ U := by simpa using hl
      obtain ⟨a, _, rfl⟩ := mem_image.mp mem
      obtain ⟨t, less, hi⟩ := band_cover (hm := hm) hp a
      obtain ⟨v, _, eq, diff⟩ := row_exit loads height cap less hi
      exact mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, diff⟩, eq⟩
  have bound := card_le_card sub
  rw [card_disjSum, card_univ, show #U = min m (h*p) by
    rw [show U = _ from rfl, card_image_of_injective _ inj, card_fin]] at bound
  simpa only [oldDepartures, changed, Couple, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Nat.mul_comm q 2] using bound

/-- A periodic choice of deficient rows forces both a large edit
    count and many different departing labels. See `thm:layers`. -/
theorem forced_rows (hq : 0 < q) (hm : 0 < m) (hn : 3 ≤ n) (hp : 0 < p) (cap : 2*p ≤ m)
    (hh : 0 < h) (height : h < n) (room : q*(h+1)+p ≤ q*n) :
    ∃ w : Workers q m n ⊕ Couple q → Workers q m n ⊕ Couple q → ℝ,
      (∀ u v, w u v = w v u) ∧ FourPoint (fun u v : Workers q m n => w (.inl u) (.inl v)) ∧
      StrongTriangle (fun u v : Workers q m n => w (.inl u) (.inl v)) ∧
      Balanced (separate q m n) n ∧ Pairwise w (separate q m n) n ∧
      (∃ y : Layout q m n, Balanced y n ∧ cut w y < cut w (separate q m n)) ∧
      ∀ x : Layout q m n, Balanced x n → cut w x < cut w (separate q m n) →
        cut w (separate q m n) - cut w x = 1 ∧ h*p ≤ edits (separate q m n) x ∧
        2*q + min m (h*p) ≤ changed (separate q m n) x := by
  obtain ⟨w, sym, four, strong, imp, best⟩ := linked_pairs hq hm hn (levels_lam q n hm p h)
    (rows_fit height)
  have both (x : Layout q m n) (hx : Balanced x n) (lt : cut w x < cut w (separate q m n)) :
      cut w (separate q m n) - cut w x = 1 ∧ h*p ≤ edits (separate q m n) x ∧
        2*q + min m (h*p) ≤ changed (separate q m n) x := by
    obtain ⟨gain, ok, all, fill⟩ := best x hx lt
    have loads : ExactLoads x hm p h := by
      intro t le
      have bound := Nat.mul_le_mul_left q (Nat.add_le_add_right le 1)
      exact fill _ (level_mem _ _ _ _ le) (level_free q n hm p t) _ (level_size cap (by omega) (by omega))
    exact ⟨gain, layer_edits loads height cap, label_exits loads height cap hp (by omega) ok all⟩
  refine ⟨w, sym, four, strong, separate_balanced q m (by omega), ?_, imp, both⟩
  intro t ht change
  by_contra! better
  have := (both t ht better).2.2
  have := Nat.mul_pos hh hp
  omega

end BalancedExchange
