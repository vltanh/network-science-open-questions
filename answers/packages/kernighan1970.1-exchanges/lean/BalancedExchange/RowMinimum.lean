module

public import BalancedExchange.Obligations

@[expose] public section
open Finset
namespace BalancedExchange

open Sum
variable {q m n : ℕ} {x y : Layout q m n} {i j : Fin q}

def EvenRows (L : Finset (Finset (Workers q m n))) : Prop :=
  ∀ S ∈ L, ∀ i j : Fin m, #(S ∩ ordinary_row q n i) ≤ #(S ∩ ordinary_row q n j) + 1

def pairedLabels (q m : ℕ) : Finset (RowLabels q m) :=
  univ.image Sum.inl

theorem rows_out {l : RowLabels q m} (h : l ∉ pairedLabels q m) : ∃ i, l = inr i := by
  cases l with
  | inr i => exact ⟨i, rfl⟩
  | inl i => exact (h (mem_image_of_mem _ (mem_univ i))).elim

theorem rows_even {L : Finset (Finset (Workers q m n))} (rows : EvenRows L) :
    ∀ S ∈ L, Equitable (pool (pairedLabels q m) (separate q m n ∘ inl)) S := by
  intro S hs i j
  obtain ⟨a, ha⟩ := rows_out i.property
  obtain ⟨b, hb⟩ := rows_out j.property
  rw [countAt, countAt, pool_block, pool_block, ha, hb, separate_row, separate_row]
  exact_mod_cast rows S hs a b

theorem energy_labels {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B]
    (σ : Equiv.Perm B) (L : Finset (Finset V)) (p : V → B) :
    energy L (fun _ => 1) (σ ∘ p) = energy L (fun _ => 1) p := by
  refine sum_congr rfl fun S _ => ?_
  have eq (i : B) : block (σ ∘ p) i = block p (σ.symm i) := by
    ext v
    simp [in_block, Equiv.eq_symm_apply]
  simp only [square, eq]
  rw [Equiv.sum_comp σ.symm (fun i => (↑(#(S ∩ block p i)) : ℝ)^2)]

theorem no_merge {L : Finset (Finset (Workers q m n))}
    (hn : 2 ≤ n) (hm : 0 < m) (rows : EvenRows L) (ok : obeys x) (bal : Balanced x n)
    (single : ∀ i, ¬merged x i) : profile L (separate q m n) ≤ profile L x := by
  obtain ⟨σ, eq⟩ := (same_groups (inl (β := Fin m)) (x ∘ inr)).mp
    (fun a b => by rw [(separate_inj ok single).eq_iff, inl.injEq])
  let U := pairedLabels q m
  let p := separate q m n ∘ inl
  let t := σ ∘ (x ∘ inl)
  have fixed (i : RowLabels q m) (hi : i ∈ U) : block p i = block t i := by
    obtain ⟨e, _, rfl⟩ := mem_image.mp hi
    have he : inl e = σ (x (inr e)) := congrFun eq e
    change holders q m n e = _
    rw [← single_holders hn ok bal single e, he]
    ext v
    simp [in_block, t]
  let j : Fin m := ⟨0, hm⟩
  have outside : inr j ∉ U := by simp [U, pairedLabels]
  let : Nonempty {i : RowLabels q m // i ∉ U} := ⟨⟨inr j, outside⟩⟩
  have cmp := good_pool (c := fun _ => 1) (fun _ _ => zero_lt_one)
    (same_blanks fixed) (rows_even rows)
  have diff := pool_saving fixed L (fun _ => 1)
  rw [show t = _ from rfl, energy_labels] at diff
  exact sub_nonpos.mp (diff.trans_le (sub_nonpos.mpr cmp))

end BalancedExchange
