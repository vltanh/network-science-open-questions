module

public import LevelGrowth.Marked

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace LevelGrowth

variable {α σ : Type}

namespace Marker

variable {q r : ℕ}

def ordinary (s : Finset (List (Letter q r))) : Finset (List (Letter q r)) :=
  (univ ×ˢ s).image (fun p : Fin q × List (Letter q r) => Sum.inl p.1 :: p.2)

private theorem ordinary_card (s : Finset (List (Letter q r))) :
    (ordinary s).card = q * s.card := by
  unfold ordinary
  rw [card_image_of_injective, card_product, card_univ, Fintype.card_fin]
  rintro ⟨a, x⟩ ⟨b, y⟩ h
  obtain ⟨h₁, h₂⟩ := List.cons.inj h
  exact Prod.ext (Sum.inl.inj h₁) h₂

def levels (q : ℕ) (b : ℕ → ℕ) : ℕ → Finset (List (Letter q (b 0)))
  | 0 => {[]}
  | n + 1 => ordinary (levels q b n) ∪ marked q b n

variable (q : ℕ) (b : ℕ → ℕ)

private theorem step (n : ℕ) (x : List (Letter q (b 0))) (hx : x ∈ levels q b (n + 1)) :
    (∃ a : Fin q, ∃ w ∈ levels q b n, x = Sum.inl a :: w) ∨ x ∈ marked q b n := by
  rw [levels] at hx
  rcases mem_union.mp hx with h | h
  · obtain ⟨⟨a, w⟩, hm, rfl⟩ := mem_image.mp h
    exact Or.inl ⟨a, w, (mem_product.mp hm).2, rfl⟩
  · exact Or.inr h

theorem prepend (n : ℕ) (w : List (Letter q (b 0))) (hw : w ∈ levels q b n) (a : Fin q) :
    Sum.inl a :: w ∈ levels q b (n + 1) := by
  rw [levels]
  exact mem_union_left _ (mem_image.mpr ⟨(a, w), mem_product.mpr ⟨mem_univ _, hw⟩, rfl⟩)

private theorem plain (t : List (Fin q)) : t.map Sum.inl ∈ levels q b t.length := by
  induction t with
  | nil => simp [levels]
  | cons a t ih => exact prepend q b _ _ ih a

theorem size (n : ℕ) (w : List (Letter q (b 0))) (hw : w ∈ levels q b n) :
    w.length = n := by
  induction n generalizing w with
  | zero =>
    simp [levels] at hw
    simp [hw]
  | succ n ih =>
    rcases step q b n w hw with ⟨_, x, hx, rfl⟩ | hm
    · simp [ih x hx]
    · obtain ⟨_, t, ht, rfl⟩ := marked_form q b n w hm
      simp [ht]

theorem parent (n : ℕ) (a : Letter q (b 0)) (w : List (Letter q (b 0)))
    (h : a :: w ∈ levels q b (n + 1)) : w ∈ levels q b n := by
  rcases step q b n _ h with ⟨_, x, hx, he⟩ | hm
  · rw [(List.cons.inj he).2]
    exact hx
  · obtain ⟨_, t, ht, he⟩ := marked_form q b n _ hm
    rw [(List.cons.inj he).2, ← ht]
    exact plain q b t

theorem trim (n : ℕ) (a : Letter q (b 0)) (w : List (Letter q (b 0)))
    (h : w ++ [a] ∈ levels q b (n + 1)) : w ∈ levels q b n := by
  induction n generalizing w with
  | zero =>
    have he := size q b _ _ h
    simp at he
    simp [levels, he]
  | succ n ih =>
    rcases step q b (n + 1) _ h with ⟨i, x, hx, he⟩ | hm
    · cases w with
      | nil =>
        have hh := size q b _ _ h
        simp at hh
      | cons c w =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj he
        exact prepend q b _ _ (ih w hx) i
    · rw [levels]
      exact mem_union_right _ (marked_trim q b n w a hm)

theorem count (hb : ∀ n, b (n + 1) ≤ q * b n) (n : ℕ) :
    (levels q b (n + 1)).card = q * (levels q b n).card + b n := by
  rw [levels, card_union_of_disjoint, ordinary_card, marked_card q b hb]
  apply disjoint_left.mpr
  rintro _ hx hm
  obtain ⟨⟨a, x⟩, _, rfl⟩ := mem_image.mp hx
  obtain ⟨j, _, _, he⟩ := marked_form q b n _ hm
  cases (List.cons.inj he).1

end Marker

/-- The initial marker gives the prescribed excess in each level. See `thm:marker`. -/
theorem marker (q : ℕ) (b : ℕ → ℕ) (hb : ∀ n, b (n + 1) ≤ q * b n) :
    ∃ c, Realizes q c ∧ c 0 = 1 ∧ ∀ n, c (n + 1) = q * c n + b n := by
  let T : WordTree (Marker.Letter q (b 0)) :=
    ⟨Marker.levels q b, rfl, Marker.size q b, Marker.parent q b, Marker.trim q b⟩
  refine ⟨fun n => (T.level n).card, ?_, ?_, Marker.count q b hb⟩
  · exact ⟨_, inferInstance, T, subCayley T, ⟨⟨Sum.inl, Sum.inl_injective⟩,
      Marker.prepend q b⟩, fun _ => rfl⟩
  · simp [T, Marker.levels]

end LevelGrowth
