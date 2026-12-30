module

public import MayerRatios.GraftLabels

@[expose] public section

namespace MayerRatios.Graft

open Filter Topology Finset MeasureTheory MayerRatios.Tree
open scoped Classical
noncomputable section

variable {ι : Type} {d : ℕ} {f : Space d → ℝ}

lemma inject_sum {α β : Type} [Fintype α] [Fintype β] (g : α → β)
    (hg : Function.Injective g) (u : α → ℝ) (v : β → ℝ) (hv : ∀ j, 0 ≤ v j)
    (h : ∀ i, u i ≤ v (g i)) : ∑ i, u i ≤ ∑ j, v j := by
  refine (sum_le_sum fun i _ => h i).trans ?_
  rw [← sum_image (f := v) hg.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hv j)

variable [Fintype ι] {n k : ℕ}

/-- For a fixed draw, join at a deepest vertex of highest priority. -/
def join (z : ι → Draw d) (p : Split ι k) : Tree ι :=
  glue p.1.val p.2.1 p.2.2 (Classical.choose (last_exists p.1.val p.2.2 z))

lemma join_weight (z : ι → Draw d) (p : Split ι k) :
    (join z p).weight f z = cost f p z :=
  weight_eq _ _ _ _ (Classical.choose_spec (last_exists p.1.val p.2.2 z))

lemma join_order (z : ι → Draw d) (p : Split ι k) (i : ι) (hi : i ∈ p.1.val)
    (j : ι) (hj : j ∉ p.1.val) : (join z p).depth j < (join z p).depth i :=
  separated _ _ _ _ (Classical.choose_spec (last_exists p.1.val p.2.2 z))
    ⟨i,hi⟩ ⟨j,hj⟩

lemma labels_eq (z : ι → Draw d) {p q : Split ι k} (h : join z p = join z q) :
    p.1 = q.1 := by
  have hcard : p.1.val.card = q.1.val.card := (labels_card _).trans (labels_card _).symm
  apply Subtype.ext
  by_contra hn
  obtain ⟨i,hi,hi'⟩ := not_subset.mp (show ¬ p.1.val ⊆ q.1.val from
    fun h' => hn (eq_of_subset_of_card_le h' hcard.ge))
  obtain ⟨j,hj,hj'⟩ := not_subset.mp (show ¬ q.1.val ⊆ p.1.val from
    fun h' => hn (eq_of_subset_of_card_le h' hcard.le).symm)
  have hp := join_order z p i hi j hj'
  rw [h] at hp
  exact hp.not_ge (join_order z q j hj i hi').le

lemma join_injective (z : ι → Draw d) : Function.Injective (join (k := k) z) := by
  rintro ⟨U,a,b⟩ ⟨W,a',b'⟩ h
  have hu : U = W := labels_eq z h
  subst W
  obtain ⟨rfl,rfl⟩ := pieces_eq h
  rfl

lemma join_sum (hf : Repulsive f) (k : ℕ) (z : ι → Draw d) :
    ∑ p : Split ι k, cost f p z ≤ ∑ t : Tree ι, t.weight f z :=
  inject_sum (join z) (join_injective z) _ _ (fun t => (t.weight_range hf z).1)
    (fun p => (join_weight z p).ge)

lemma join_estimate (hf : Repulsive f) (hn : Fintype.card ι = n) (hk : k ≤ n) :
    rooted f k * rooted f (n-k) ≤ rooted f n := by
  have h := integral_mono
    (integrable_finsetSum univ (fun (p : Split ι k) _ => cost_int hf p))
    (integrable_finsetSum univ (fun (t : Tree ι) _ => t.weight_int hf)) (join_sum hf k)
  rw [integral_finsetSum _ (fun p _ => cost_int hf p),
    integral_finsetSum _ (fun t _ => Tree.weight_int t hf)] at h
  simp_rw [cost_amount hf] at h
  change (∑ p : Split ι k, amount f p) ≤ ∑ t : Tree ι, t.integralWeight f at h
  rw [split_total hf hn hk,Tree.sum_integral hf,hn] at h
  exact le_of_mul_le_mul_left h (by positivity)

end
end MayerRatios.Graft
