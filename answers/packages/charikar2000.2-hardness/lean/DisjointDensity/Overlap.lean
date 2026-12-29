module

public import DisjointDensity.Transference

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

variable {V : Type} [Fintype V] {G : Arc V}

omit [Fintype V] in
private theorem adj_sym (h : Simple G) (i j : V) :
    adjacency G i j = adjacency G j i := by
  have he : G i j ↔ G j i := ⟨h.2 i j, h.2 j i⟩
  simp [adjacency, he]

private theorem adj_sum {D : ℕ} (hd : Regular G D) (i : V) :
    ∑ j, adjacency G i j = (D:ℝ) := by
  simp [adjacency, hd i]

private theorem form_center {D : ℕ} (hg : Simple G) (hd : Regular G D)
    (f g : V → ℝ) :
    form (adjacency G) (centered f) g =
      form (adjacency G) f g - avg f * D * ∑ i, g i := by
  rw [form_flip (adj_sym hg), form_flip (adj_sym hg) f, form_action, form_action]
  simp only [action, centered, mul_sub, sum_sub_distrib, ← sum_mul, adj_sum hd]
  ring

private theorem polarization {H : Kernel V} (hs : ∀ i j, H i j = H j i)
    (u v : V → ℝ) (a b : ℝ) :
    let x := fun i => a * u i + b * v i
    let y := fun i => a * u i - b * v i
    form H x x - form H y y = 4 * (a*b) * form H u v := by
  suffices h : form H (fun i => a * u i + b * v i) (fun i => a * u i + b * v i) -
      form H (fun i => a * u i - b * v i) (fun i => a * u i - b * v i) =
      2 * (a*b) * (form H u v + form H v u) by
    rw [form_flip hs v] at h
    dsimp
    linarith
  simp only [form, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem parallelogram (u v : V → ℝ) (a b : ℝ) :
    (length₂ (fun i => a * u i + b * v i))^2 + (length₂ (fun i => a * u i - b * v i))^2 =
    2 * (a^2 * (length₂ u)^2 + b^2 * (length₂ v)^2) := by
  simp only [length₂_sq, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

private theorem cross_bound {Λ : ℝ} (hg : Simple G) (hp : 0 ≤ Λ)
    (hl : SpectralBound G Λ) (u v : V → ℝ)
    (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hs : length₂ u ≤ b) (ht : length₂ v ≤ a) :
    form (adjacency G) u v ≤ Λ * (a*b) := by
  let x := fun i => a * u i + b * v i
  let y := fun i => a * u i - b * v i
  have hx := (abs_le.mp (hl x (by simp [x, sum_add_distrib, ← mul_sum, hu, hv]))).2
  have hy := (abs_le.mp (hl y (by simp [y, sum_sub_distrib, ← mul_sum, hu, hv]))).1
  have hh : 4 * (a*b) * form (adjacency G) u v ≤
      Λ * ((length₂ x)^2 + (length₂ y)^2) := by
    rw [← polarization (adj_sym hg) u v a b, mul_add]
    exact sub_le_iff_le_add.mpr (by linarith only [hx,hy])
  unfold x y at hh
  rw [parallelogram] at hh
  apply le_of_mul_le_mul_left _ (show 0 < 4 * (a*b) by positivity)
  apply hh.trans
  have hs' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (length₂_nonneg _) hs 2)
    (sq_nonneg a)
  have ht' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (length₂_nonneg _) ht 2)
    (sq_nonneg b)
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hs' ht') hp]

/-- Spectral control of an arbitrary rectangle. See `lem:mixBound`. -/
theorem mixBound (V : Type) [Fintype V] [Nonempty V] (G : Arc V)
    (D : ℕ) (Λ : ℝ) (hg : Simple G) (hd : Regular G D) (hp : 0 ≤ Λ)
    (hl : SpectralBound G Λ) (S T : Finset V) :
    (edges G S T : ℝ) ≤ (Λ + D * scale S T / Fintype.card V) * scale S T := by
  by_cases hs : S = ∅
  · simp [hs, edges, scale]
  by_cases ht : T = ∅
  · simp [ht, edges, scale]
  have h : form (adjacency G) (centered (mark S)) (centered (mark T)) ≤
      Λ * scale S T := by
    rw [scale, Real.sqrt_mul (Nat.cast_nonneg _), mul_comm (Real.sqrt #S)]
    apply cross_bound hg hp hl _ _ (centered_sum _) (centered_sum _)
    · exact Real.sqrt_pos.mpr (by exact_mod_cast card_pos.mpr (ne_empty_iff_nonempty.mp ht))
    · exact Real.sqrt_pos.mpr (by exact_mod_cast card_pos.mpr (ne_empty_iff_nonempty.mp hs))
    · exact (centered_norm _).trans_eq (length₂_mark _)
    · exact (centered_norm _).trans_eq (length₂_mark _)
  rw [form_center hg hd, centered_sum, mul_zero, sub_zero, form_flip (adj_sym hg),
    form_center hg hd, form_flip (adj_sym hg), form_mark, rect_adj, avg, sum_mark, sum_mark] at h
  rw [add_mul, div_mul_eq_mul_div, mul_assoc (D:ℝ), ← sq, scale, Real.sq_sqrt (by positivity)]
  unfold scale at h
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]


private theorem remove_common {D : ℕ} (hd : Regular G D) {u : ℝ} (hu : 0 ≤ u)
    (hub : Upper G u) (S T : Finset V) :
    (edges G S T : ℝ) ≤ u * scale S T + D * #(S ∩ T) := by
  have hlim := hub (S \ T) T sdiff_disjoint
  have hsc : scale (S \ T) T ≤ scale S T := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by positivity)
  have hrem : rectangle (adjacency G) (S ∩ T) T ≤ (D:ℝ) * #(S ∩ T) := by
    calc
      _ ≤ ∑ i ∈ S ∩ T, ∑ j, adjacency G i j := by
        refine sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (subset_univ T) ?_
        intro j _ _
        simp [adjacency]
        split <;> norm_num
      _ = _ := by simp [adj_sum hd, mul_comm]
  rw [← rect_adj] at hlim ⊢
  refine le_trans (le_of_eq ?_) (add_le_add
    (hlim.trans (mul_le_mul_of_nonneg_left hsc hu)) hrem)
  rw [← sdiff_inter_self_left S T]
  exact (sum_sdiff (inter_subset_left (s₁ := S) (s₂ := T))).symm

/-- Small rectangles are controlled by mixing, large ones by deleting common vertices.
See `thm:overlap`. -/
theorem overlap (V : Type) [Fintype V] [Nonempty V] (G : Arc V) (D : ℕ)
    (Λ u α β : ℝ) (hg : Simple G) (hd : Regular G D) (hp : 0 ≤ Λ)
    (hl : SpectralBound G Λ) (hu : 0 ≤ u) (hub : Upper G u)
    (ha : 0 < α) (hb : 0 ≤ β) (S T : Finset V)
    (hk : (#(S ∩ T) : ℝ) ≤ β * Fintype.card V) :
    (edges G S T : ℝ) ≤ max (Λ + D * α) (u + D * β / α) * scale S T := by
  have hs : 0 ≤ scale S T := Real.sqrt_nonneg _
  have hn : 0 < (Fintype.card V : ℝ) := by positivity
  rw [max_mul_of_nonneg _ _ hs]
  rcases le_total (scale S T) (α * Fintype.card V) with h | h
  · apply le_max_of_le_left
    refine (mixBound V G D Λ hg hd hp hl S T).trans ?_
    apply mul_le_mul_of_nonneg_right _ hs
    apply add_le_add_right
    rw [div_le_iff₀ hn, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · apply le_max_of_le_right
    refine (remove_common hd hu hub S T).trans ?_
    rw [add_mul]
    apply add_le_add_right
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_left hk (show 0 ≤ D * α by positivity),
      mul_le_mul_of_nonneg_left h (show 0 ≤ D * β by positivity)]

/-- Enlarging one side realizes any prescribed intersection up to half the order.
See `lem:enlarge`. -/
theorem enlarge (V : Type) [Fintype V] (G : Arc V) (S : Finset V)
    (hs : 2 * #S = Fintype.card V) (k : ℕ) (hk : 2 * k ≤ Fintype.card V) :
    ∃ T : Finset V, #(S ∩ T) = k ∧ edges G S Sᶜ ≤ edges G S T ∧
      2 * scale S T ≤ (Fintype.card V : ℝ) + k := by
  obtain ⟨U,hU,hk'⟩ := exists_subset_card_eq (show k ≤ #S by omega)
  have hsep : Disjoint Sᶜ U := disjoint_compl_left.mono_right hU
  refine ⟨Sᶜ ∪ U, ?_, ?_, ?_⟩
  · rw [inter_union_distrib_left, inter_compl, empty_union, inter_eq_right.mpr hU, hk']
  · apply card_le_card
    exact filter_subset_filter _ (product_subset_product (Subset.refl _) subset_union_left)
  · have h : #(Sᶜ ∪ U) = #S + k := by
      rw [card_union_of_disjoint hsep, card_compl, hk']
      omega
    have hn : (Fintype.card V : ℝ) = 2 * #S := by exact_mod_cast hs.symm
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, scale, Real.sq_sqrt (by positivity), h, hn]
    push_cast
    nlinarith [sq_nonneg (k : ℝ)]

end DisjointDensity
