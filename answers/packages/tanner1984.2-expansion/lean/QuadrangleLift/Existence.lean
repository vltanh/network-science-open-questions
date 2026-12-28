module

public import QuadrangleLift.Bounds
public import QuadrangleLift.Rectangle

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace QuadrangleLift

variable {d h : ℕ}

private def transpose (P : Mix d h) : Mix d h := fun ij => (P ij.swap).symm

private lemma flip_lift (P : Mix d h) : lift (transpose P) = flip (lift P) := by
  funext x y
  exact propext (((P (y.1, x.1)).symm_apply_eq).trans eq_comm)

private lemma neighbors_one (P : Mix d h) (x : Port d h) :
    (neighbors (lift P) {x}).card = d := by
  let f (j : Fin d) : Port d h := (j, P (x.1, j) x.2)
  have hi : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have he : neighbors (lift P) {x} = univ.image f := by
    ext y
    obtain ⟨j, z⟩ := y
    simp [neighbors, lift, f]
  rw [he, card_image_of_injective _ hi, card_univ, Fintype.card_fin]

private lemma regular_lift (P : Mix d h) : Uniform (lift P) d :=
  ⟨neighbors_one P, by rw [← flip_lift]; exact neighbors_one _⟩

private def loss (d h a t : ℕ) : Finset (Mix d h) :=
  ((univ : Finset (Port d h)).powersetCard t).biUnion fun S =>
    ((univ : Finset (Port d h)).powersetCard (a * t)).biUnion fun Y => trapped S Y

private def bad (d h a T : ℕ) : Finset (Mix d h) :=
  (range T).biUnion fun k => loss d h a (k + 1)

private lemma safe (P : Mix d h) (a T : ℕ) (hT : a * T ≤ d * h) (hP : P ∉ bad d h a T) :
    Above (lift P) T a := by
  intro S hS hst
  by_contra! hbad
  obtain ⟨Y, hY, hU, hy⟩ := exists_subsuperset_card_eq (subset_univ _) hbad
    (by simpa [Port] using (Nat.mul_le_mul_left a hst).trans hT)
  apply hP
  have hpos := card_pos.mpr hS
  refine mem_biUnion.mpr ⟨S.card - 1, mem_range.mpr (by omega), ?_⟩
  rw [Nat.sub_add_cancel hpos]
  exact mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩,
    mem_biUnion.mpr ⟨Y, mem_powersetCard.mpr ⟨hU, hy⟩, mem_filter.mpr ⟨mem_univ _, hY⟩⟩⟩

private lemma union_sum {α β : Type} [DecidableEq β] (s : Finset α) (f : α → Finset β) :
    ((s.biUnion f).card : ℝ) ≤ ∑ x ∈ s, ((f x).card : ℝ) := by
  rw [← Nat.cast_sum]
  exact_mod_cast card_biUnion_le

private lemma union_bound {α β : Type} [DecidableEq β] (s : Finset α) (f : α → Finset β)
    (R : ℝ) (hf : ∀ x ∈ s, ((f x).card : ℝ) ≤ R) :
    ((s.biUnion f).card : ℝ) ≤ s.card * R := by
  refine le_trans (union_sum _ _) ?_
  simpa using sum_le_sum hf

private lemma loss_count (d h a b t T : ℕ) (hd : 0 < d) (hh : 0 < h)
    (hab : d = a + b) (ht : t ≤ T)
    (hc : 4 * (d * h) * 3 ^ a * (a * T) ^ b ≤ (d * h) ^ b) :
    ((loss d h a t).card : ℝ) ≤ (Fintype.card (Mix d h) : ℝ) * (1 / 4 : ℝ) ^ t := by
  let n := d * h
  let M : ℝ := Fintype.card (Mix d h)
  let z := ((a * t : ℕ) : ℝ) / n
  let C k := (univ : Finset (Port d h)).powersetCard k
  have hC (k : ℕ) : (C k).card = n.choose k := by simp [C, n, Port]
  calc
    _ ≤ ((C t).card : ℝ) * (((C (a * t)).card : ℝ) * (M * z ^ (d * t))) := by
      apply union_bound
      intro S hS
      apply union_bound
      intro Y hY
      have hr := rectangle d h hd hh S Y
      rw [(mem_powersetCard.mp hS).2, (mem_powersetCard.mp hY).2] at hr
      simpa only [z, n, Nat.cast_mul] using hr
    _ = M * ((n.choose t : ℝ) * n.choose (a * t) * z ^ (d * t)) := by rw [hC, hC]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (term n d a b t T (Nat.mul_pos hd hh) hab ht hc)
      (by unfold M; positivity)

private lemma geometric (T : ℕ) : (∑ i ∈ range T, (1 / 4 : ℝ) ^ (i + 1)) ≤ 1 / 3 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ']
    simp only [pow_succ (1 / 4 : ℝ) (_ + 1), ← sum_mul, zero_add, pow_one]
    linarith

private lemma bad_count (d h a b T : ℕ) (hd : 0 < d) (hh : 0 < h)
    (hab : d = a + b) (hc : 4 * (d * h) * 3 ^ a * (a * T) ^ b ≤ (d * h) ^ b) :
    ((bad d h a T).card : ℝ) ≤ (Fintype.card (Mix d h) : ℝ) * (1 / 3) := by
  apply le_trans (union_sum _ _)
  refine le_trans (sum_le_sum (g := fun i => (Fintype.card (Mix d h) : ℝ) *
      (1 / 4 : ℝ) ^ (i + 1)) ?_) ?_
  · exact fun i hi => loss_count d h a b (i + 1) T hd hh hab (mem_range.mp hi) hc
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (geometric T) (by positivity)

/-- An integer criterion for a lift expanding in both directions. See `thm:existence`. -/
theorem existence (d h a b T : ℕ) (hd : 0 < d) (hh : 0 < h)
    (hab : d = a + b) (hT : a * T ≤ d * h)
    (hc : 4 * (d * h) * 3 ^ a * (a * T) ^ b ≤ (d * h) ^ b) :
    ∃ P : Mix d h, Uniform (lift P) d ∧ Above (lift P) T a ∧ Above (flip (lift P)) T a := by
  let B := bad d h a T
  have hm : 0 < (Fintype.card (Mix d h) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hU : (B ∪ B.image transpose).card < (univ : Finset (Mix d h)).card := by
    rw [card_univ]
    apply lt_of_le_of_lt (card_union_le _ _)
    apply lt_of_le_of_lt (Nat.add_le_add_left card_image_le _)
    have hc' : (B.card : ℝ) ≤ (Fintype.card (Mix d h) : ℝ) * (1 / 3) :=
      bad_count d h a b T hd hh hab hc
    exact_mod_cast (show (B.card : ℝ) + B.card < Fintype.card (Mix d h) by linarith)
  obtain ⟨P, _, hP⟩ := exists_mem_notMem_of_card_lt_card hU
  refine ⟨P, regular_lift P, safe _ _ _ hT (fun h => hP (mem_union_left _ h)), ?_⟩
  rw [← flip_lift]
  apply safe _ _ _ hT
  exact fun h => hP (mem_union_right _ (mem_image.mpr ⟨transpose P, h, rfl⟩))

end QuadrangleLift
