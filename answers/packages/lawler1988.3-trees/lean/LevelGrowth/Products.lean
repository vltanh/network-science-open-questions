module

public import LevelGrowth.Exact

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace LevelGrowth

variable {α σ : Type}

namespace Pair

variable (T : WordTree α) (U : WordTree σ)

def levels (n : ℕ) : Finset (List (α × σ)) :=
  ((T.level n) ×ˢ (U.level n)).image fun p => p.1.zip p.2

private theorem len {n : ℕ} {x : List α} {y : List σ}
    (h : (x, y) ∈ (T.level n) ×ˢ (U.level n)) : x.length = y.length :=
  (T.size _ _ (mem_product.mp h).1).trans (U.size _ _ (mem_product.mp h).2).symm

theorem count (n : ℕ) : (levels T U n).card = (T.level n).card * (U.level n).card := by
  rw [levels, card_image_iff.mpr, card_product]
  rintro ⟨x, y⟩ h ⟨u, v⟩ k he
  have hx : x.zip y = u.zip v := he
  apply Prod.ext
  · exact (List.map_fst_zip (len T U h).le).symm.trans
      ((congrArg (List.map Prod.fst) hx).trans (List.map_fst_zip (len T U k).le))
  · exact (List.map_snd_zip (len T U h).ge).symm.trans
      ((congrArg (List.map Prod.snd) hx).trans (List.map_snd_zip (len T U k).ge))

theorem mem (n : ℕ) (w : List (α × σ)) :
    w ∈ levels T U n ↔ w.map Prod.fst ∈ T.level n ∧ w.map Prod.snd ∈ U.level n := by
  constructor
  · intro hw
    obtain ⟨⟨x, y⟩, h, rfl⟩ := mem_image.mp hw
    change (x.zip y).map Prod.fst ∈ _ ∧ (x.zip y).map Prod.snd ∈ _
    rw [List.map_fst_zip (len T U h).le, List.map_snd_zip (len T U h).ge]
    exact mem_product.mp h
  · intro h
    exact mem_image.mpr ⟨(_, _), mem_product.mpr h, (List.zip_of_prod rfl rfl).symm⟩

def tree : WordTree (α × σ) where
  level := levels T U
  root := by simp [levels, T.root, U.root]
  size n w h := by simpa using T.size n _ ((mem T U n w).mp h).1
  parent n a w h := by
    obtain ⟨hx, hy⟩ := (mem T U _ _).mp h
    exact (mem T U _ _).mpr ⟨T.parent n a.1 _ hx, U.parent n a.2 _ hy⟩
  trim n a w h := by
    obtain ⟨hx, hy⟩ := (mem T U _ _).mp h
    simp only [List.map_append, List.map_singleton] at hx hy
    exact (mem T U _ _).mpr ⟨T.trim n a.1 _ hx, U.trim n a.2 _ hy⟩

theorem fertile {q r : ℕ} (ht : T.Fertile q) (hu : U.Fertile r) :
    (tree T U).Fertile (q * r) := by
  obtain ⟨i, hi⟩ := ht
  obtain ⟨j, hj⟩ := hu
  let e : Fin (q * r) ≃ Fin q × Fin r := finProdFinEquiv.symm
  let f (a : Fin (q * r)) := (i (e a).1, j (e a).2)
  have hf : Function.Injective f := by
    intro a b h
    apply e.injective
    exact Prod.ext (i.injective (congrArg Prod.fst h)) (j.injective (congrArg Prod.snd h))
  refine ⟨⟨f, hf⟩, ?_⟩
  intro n w hw a
  obtain ⟨hx, hy⟩ := (mem T U n w).mp hw
  exact (mem T U _ _).mpr ⟨hi n _ hx (e a).1, hj n _ hy (e a).2⟩

end Pair

/-- Synchronizing equal-length words multiplies the counts. See `lem:product`. -/
theorem product (q r : ℕ) (c d : ℕ → ℕ) (hc : Realizes q c) (hd : Realizes r d) :
    Realizes (q * r) (fun n => c n * d n) := by
  obtain ⟨α, ha, T, _, ht, he⟩ := hc
  obtain ⟨σ, hs, U, _, hu, hg⟩ := hd
  refine ⟨α × σ, inferInstance, Pair.tree T U, subCayley _, Pair.fertile T U ht hu, ?_⟩
  intro n
  exact (Pair.count T U n).trans (congrArg₂ (· * ·) (he n) (hg n))

end LevelGrowth
