module

public import CliqueSubdivisions.InsertionLimit

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions

namespace Insertion

variable {n m D : ℕ}

def previous {α : Type} (zero : α) (f : Fin (m+1) → α) (i : Fin (m+1)) :=
  if h : i = 0 then zero else f (i.pred h).castSucc

lemma previous_subset {U : Fin (m+1) → Finset (Fin n)} (hu : Monotone U) (i : Fin (m+1)) :
    previous ∅ U i ⊆ U i := by
  unfold previous
  split
  · exact empty_subset _
  next hi =>
    apply hu
    rw [Fin.le_def, Fin.val_castSucc, Fin.val_pred]
    omega

lemma subset_previous {U : Fin (m+1) → Finset (Fin n)} (hu : Monotone U)
    {j i : Fin (m+1)} (hji : j < i) : U j ⊆ previous ∅ U i := by
  have hi : i ≠ 0 := (lt_of_le_of_lt (Fin.zero_le j) hji).ne'
  rw [previous, dite_eq_right hi]
  apply hu
  rw [Fin.le_def, Fin.val_castSucc, Fin.val_pred]
  omega

def conflicts (C : Fin (m+1) → Fin n → Fin n → Prop) (x y : Fin n) : Prop := ∃ j, C j x y

lemma track_of_ok {U B : Fin (m+1) → Finset (Fin n)}
    {C : Fin (m+1) → Fin n → Fin n → Prop} {A : Finset (Fin n)}
    (hu : Monotone U) (i : Fin (m+1))
    (ha : insertOK D (previous ∅ U i) (U i) (U (Fin.last m)) (univ.biUnion B) (conflicts C) A) :
    insertTrack D i U B C A := by
  obtain ⟨hv,hi,_,hb,hc⟩ := ha
  intro j
  refine ⟨⟨?_, ?_⟩, disjoint_left.mpr ?_, ?_⟩
  · intro hj
    by_contra! hji
    exact hv.not_ge (hj.trans (card_le_card (inter_subset_inter_left (subset_previous hu hji))))
  · intro hij
    exact hi.ge.trans (card_le_card (inter_subset_inter_left (hu hij)))
  · intro x hx h
    exact disjoint_left.mp hb hx (mem_biUnion.mpr ⟨j,mem_univ _,h⟩)
  intro x hx y hy hxy h
  exact hc hx hy hxy ⟨j,h⟩

def cap (m n D : ℕ) (ε : ℝ) :=
  (m+1) * ⌊ε * width n D⌋₊

lemma union_cap (hn : 0 < n) {ε : ℝ} {B : Fin (m+1) → Finset (Fin n)}
    (hb : ∀ j, (B j).card / width n D ≤ ε) :
    (univ.biUnion B).card ≤ cap m n D ε := by
  have hv (j : Fin (m+1)) (_ : j ∈ univ) : (B j).card ≤ ⌊ε * width n D⌋₊ :=
    Nat.le_floor ((div_le_iff₀ (width_pos hn D)).mp (hb j))
  simpa only [card_univ, Fintype.card_fin, cap] using card_biUnion_le_card_mul univ B _ hv

lemma conflict_cap (hn : 0 < n) {ε : ℝ} {C : Fin (m+1) → Fin n → Fin n → Prop}
    (hc : ∀ j x, (univ.filter (C j x)).card / width n D ≤ ε) (x : Fin n) :
    (univ.filter (conflicts C x)).card ≤ cap m n D ε := by
  have he : univ.filter (conflicts C x) = univ.biUnion (fun j => univ.filter (C j x)) := by
    ext y
    simp [conflicts]
  rw [he]
  exact union_cap hn (fun j => hc j x)

lemma cap_zero (m D : ℕ) {N : ℕ → ℕ} (hN : ∀ k, 0 < N k)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (hp : ∀ k, 0 < ε k) :
    Tendsto (fun k => cap m (N k) D (ε k) / width (N k) D) atTop (𝓝 0) := by
  have hu := hε.const_mul ((m+1:ℕ):ℝ)
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun k => div_nonneg (Nat.cast_nonneg _) (width_pos (hN k) D).le) ?_
  intro k
  have hw := width_pos (hN k) D
  dsimp only
  rw [cap, Nat.cast_mul, div_le_iff₀ hw, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (mul_pos (hp k) hw).le) (Nat.cast_nonneg _)

lemma previous_limit {N : ℕ → ℕ} (D : ℕ) {U : ∀ k, Fin (m+1) → Finset (Fin (N k))}
    {r : Fin (m+1) → ℝ} (hU : ∀ j, Tendsto (fun k => (U k j).card / width (N k) D)
      atTop (𝓝 (r j))) (i : Fin (m+1)) :
    Tendsto (fun k => (previous ∅ (U k) i).card / width (N k) D) atTop
      (𝓝 (previous 0 r i)) := by
  by_cases hi : i = 0
  · simp [previous, hi]
  simpa only [previous, dite_eq_right hi] using hU (i.pred hi).castSucc

end Insertion

end CliqueSubdivisions
