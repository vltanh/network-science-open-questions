module

public import PottsCover.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PottsCover

variable {V : Type}

variable (G : SimpleGraph V) (g : ℝ) {C S D : Finset V} {u v : V}

lemma edge_symm (x y : V) : edge G x y = edge G y x := by
  simp only [edge, G.adj_comm (u := x) (v := y)]

@[simp] lemma edge_diag (x : V) : edge G x x = 0 := by
  simp [edge]

lemma edge_nonneg (x y : V) : 0 ≤ edge G x y := by
  unfold edge
  split <;> norm_num

lemma deg_mono (h : S ⊆ D) (v : V) : deg G S v ≤ deg G D v :=
  sum_le_sum_of_subset_of_nonneg h fun y _ _ => edge_nonneg G v y

lemma deg_nat (C : Finset V) (v : V) : deg G C v = ((C.filter (G.Adj v)).card : ℝ) := by
  simpa only [deg, edge] using (sum_boole (R := ℝ) (G.Adj v) C)

lemma arcs_symm (S D : Finset V) : arcs G S D = arcs G D S := by
  unfold arcs deg
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => edge_symm G u v

/-- The surplus of a block counts its quality twice. See `lem:accounting`. -/
theorem accounting {V : Type} (G : SimpleGraph V) (g : ℝ) (C : Finset V) :
    (∑ v ∈ C, slack G g C v) = 2 * score G g C := by
  unfold slack score arcs
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

lemma card_diff (h : S ⊆ C) : ((C \ S).card : ℝ) = C.card - (S.card : ℝ) := by
  rw [card_sdiff_of_subset h, Nat.cast_sub (card_le_card h)]

lemma offer_split (h : S ⊆ C) :
    offer G g S (C \ S) =
    (∑ v ∈ S, slack G g C v) - 2 * score G g S := by
  simp only [offer, arcs, slack, score, deg, card_diff h, sum_sdiff_eq_sub h,
    sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

@[simp] lemma score_single (x : V) : score G g {x} = 0 := by
  simp [score, arcs, deg]

lemma offer_one (hv : v ∈ C) : offer G g {v} (C \ {v}) = slack G g C v := by
  rw [offer_split G g (singleton_subset_iff.mpr hv)]
  simp

lemma score_pair (h : G.Adj u v) : score G g {u,v} = 1-g := by
  simp only [score, arcs, deg, card_pair h.ne, sum_pair h.ne, edge_diag]
  simp [edge, h, h.symm]
  ring

/-- Cuts of single vertices and adjacent pairs bound the surplus. See `lem:cuts`. -/
theorem inequalities {V : Type} (G : SimpleGraph V) (g : ℝ) (C : Finset V)
    (hd : Dense G g C) :
    (∀ v ∈ C, 0 ≤ slack G g C v) ∧
    ∀ u ∈ C, ∀ v ∈ C, G.Adj u v → 2 * (1-g) ≤ slack G g C u + slack G g C v := by
  constructor
  · intro v hv
    rw [← offer_one G g hv]
    exact hd _ (singleton_subset_iff.mpr hv)
  · intro u hu v hv huv
    have sub : ({u,v} : Finset V) ⊆ C :=
      insert_subset_iff.mpr ⟨hu, singleton_subset_iff.mpr hv⟩
    have h := hd _ sub
    rw [offer_split G g sub, score_pair G g huv, sum_pair huv.ne] at h
    exact sub_nonneg.mp h

lemma add_vertex (hv : v ∉ S) :
    arcs G (insert v S) (insert v S) = arcs G S S + 2 * deg G S v := by
  simp only [arcs, deg, sum_insert hv, edge_diag, zero_add, sum_add_distrib]
  have := sum_congr (s₁ := S) rfl (fun u _ => edge_symm G u v)
  rw [this]
  ring

lemma grow (hg : 0 < g) (hd : Dense G g C) (hs : S ⊆ C)
    (hne : S.Nonempty) (hne' : S ≠ C) : ∃ v ∈ C \ S, 1 ≤ deg G S v := by
  have hdif : (C \ S).Nonempty :=
    sdiff_nonempty.mpr (fun h => hne' (Subset.antisymm hs h))
  have h := hd S hs
  unfold offer at h
  rw [arcs_symm] at h
  have hp : 0 < g * S.card * (C \ S).card :=
    mul_pos (mul_pos hg (Nat.cast_pos.mpr (card_pos.mpr hne)))
      (Nat.cast_pos.mpr (card_pos.mpr hdif))
  by_contra! hh
  have hz : arcs G (C \ S) S = 0 := by
    refine sum_eq_zero fun v hv => ?_
    have hv' := hh v hv
    rw [deg_nat] at hv' ⊢
    have : (S.filter (G.Adj v)).card < 1 := by exact_mod_cast hv'
    rw [Nat.lt_one_iff.mp this, Nat.cast_zero]
  linarith

lemma span_step (hg : 0 < g) (hd : Dense G g C) (n : ℕ) (hs : S ⊆ C)
    (hne : S.Nonempty) (hsize : S.card + n = C.card) :
    arcs G S S + 2 * n ≤ arcs G C C := by
  induction n generalizing S with
  | zero =>
    have heq := eq_of_subset_of_card_le hs (by omega)
    simp [heq]
  | succ n ih =>
    obtain ⟨v, hv, hdv⟩ := grow G g hg hd hs hne (by intro he; rw [he] at hsize; omega)
    obtain ⟨hvC, hvS⟩ := mem_sdiff.mp hv
    have h := ih (S := insert v S) (insert_subset_iff.mpr ⟨hvC, hs⟩)
      (insert_nonempty _ _) (by rw [card_insert_of_notMem hvS]; omega)
    rw [add_vertex G hvS] at h
    push_cast
    linarith

/-- A block with positive cut density has at least its order minus one edges. See `lem:spanning`. -/
theorem spanning {V : Type} (G : SimpleGraph V) (g : ℝ) (C : Finset V)
    (hg : 0 < g) (hd : Dense G g C) :
    2 * (C.card - (1 : ℝ)) ≤ arcs G C C := by
  by_cases he : C.Nonempty
  · obtain ⟨v, hv⟩ := he
    have hpos := card_pos.mpr (show C.Nonempty from ⟨v,hv⟩)
    have h := span_step G g hg hd (C.card-1) (singleton_subset_iff.mpr hv)
      (singleton_nonempty v) (by rw [card_singleton]; omega)
    rw [Nat.cast_sub hpos] at h
    simpa [arcs, deg] using h
  · rw [not_nonempty_iff_eq_empty.mp he]
    norm_num [arcs]

end PottsCover
