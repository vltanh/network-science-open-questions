module

public import DimerLimit.Limit

@[expose] public section

open Finset

namespace DimerLimit

open Filter Topology

noncomputable def sizeOfGraph (V : Type*) [Fintype V] := (Fintype.card V : ℝ)

noncomputable def perSite {V : Type*} [Fintype V] (G : Edges V)
    (b : Finset V → ℝ) (μ : ℝ) := grand G b μ / sizeOfGraph V

noncomputable def entropy {V : Type*} [Fintype V] (G : Edges V)
    (b : Finset V → ℝ) (j : ℕ) := canonical G b j / sizeOfGraph V

theorem size_positive (V : Type*) [Fintype V] [Nonempty V] : 0 < sizeOfGraph V := by
  unfold sizeOfGraph
  exact_mod_cast (Fintype.card_pos (α := V))

theorem card_degree {V : Type*} [Fintype V] [DecidableEq V] {G : Edges V}
    {a : ℕ} (g : Pairs G) (d : Degree G a) :
    (#G : ℝ) ≤ sizeOfGraph V * (2:ℝ)^a := by
  have sub : G ⊆ univ.biUnion (incident G) := by
    intro e he
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #e by rw [g e he]; decide)
    exact mem_biUnion.mpr ⟨v,mem_univ _,mem_filter.mpr ⟨he,hv⟩⟩
  have small := (card_le_card sub).trans card_biUnion_le
  calc
    _ ≤ ∑ v, (#(incident G v) : ℝ) := by exact_mod_cast small
    _ ≤ ∑ _ : V, (2:ℝ)^a := sum_le_sum fun v _ => by linarith [d v]
    _ = _ := by simp [sizeOfGraph]

theorem norm_loss {V : Type*} [Fintype V] (G : Edges V) (b : Finset V → ℝ)
    (j : ℕ) (μ : ℝ) :
    perSite G b μ - (j / sizeOfGraph V) * μ - entropy G b j =
      (loss G b j μ - canonical G b j) / sizeOfGraph V := by
  simp only [perSite,loss,entropy,sub_div,div_mul_eq_mul_div]

variable {I : Type*} [Fintype I] {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nonempty (V n)]
    {G : ∀ n, Edges (V n)} {c : ∀ n, Finset (V n) → I}
    {b : ∀ n, Finset (V n) → ℝ} {a : ℕ} {j : ℕ → ℕ} {B : ℝ}
    {P : ℝ → ℝ}

theorem common_tail (g : ∀ n, Pairs (G n)) (d : ∀ n, Degree (G n) a)
    (o : ∀ n, OrbitClasses (G n) (c n)) (f : ∀ n, ConstantOn (G n) (c n) (b n))
    (h : ∀ n, Box (G n) (b n) B) (pb : 0 ≤ B) (t : ∀ n, Saturated (G n) (j n)) :
    Tail (fun n => perSite (G n) (b n)) (fun n => entropy (G n) (b n) (j n))
      (fun n => j n / sizeOfGraph (V n)) := by
  obtain ⟨K,_,u⟩ := saturate I
  have r := (rate_limit a (Fintype.card I)).const_mul ((2:ℝ)^a)
  rw [mul_zero] at r
  intro ε hp
  obtain ⟨k,hk⟩ := (r.eventually (gt_mem_nhds hp)).exists
  refine ⟨(B + limitPrice a k (Fintype.card I))*K,?_⟩
  intro μ hμ n
  rw [norm_loss,div_le_iff₀ (size_positive _)]
  refine (u _ (G n) (c n) (b n) a (j n) k B μ (g n) (d n) (o n)
    (f n) (h n) pb (t n) hμ).2.trans ?_
  refine (mul_le_mul_of_nonneg_right (card_degree (g n) (d n)) (error_pos _ _ _).le).trans ?_
  rw [mul_assoc,mul_comm ε]
  exact mul_le_mul_of_nonneg_left hk.le (size_positive _).le

/-- Convergence of the finite-activity pressure determines the limiting
maximum dimer density and the entropy of maximum-cardinality matchings. -/
theorem thermodynamic_limit (g : ∀ n, Pairs (G n)) (d : ∀ n, Degree (G n) a)
    (o : ∀ n, OrbitClasses (G n) (c n)) (f : ∀ n, ConstantOn (G n) (c n) (b n))
    (h : ∀ n, Box (G n) (b n) B) (pb : 0 ≤ B) (t : ∀ n, Saturated (G n) (j n))
    (conv : ∀ μ, Tendsto (fun n => perSite (G n) (b n) μ) atTop (𝓝 (P μ))) :
    ∃ r : ℝ, Tendsto (fun n => j n / sizeOfGraph (V n)) atTop (𝓝 r) ∧
      BddBelow (Set.range (fun μ => P μ - r*μ)) ∧
      Tendsto (fun n => entropy (G n) (b n) (j n)) atTop (𝓝 (endpoint P r)) ∧
      Tendsto (fun μ => P μ - r*μ) atTop (𝓝 (endpoint P r)) := by
  have u := common_tail g d o f h pb t
  have l (μ : ℝ) (n : ℕ) : entropy (G n) (b n) (j n) ≤
      perSite (G n) (b n) μ - (j n / sizeOfGraph (V n))*μ := by
    apply sub_nonneg.mp
    rw [norm_loss]
    exact div_nonneg (sub_nonneg.mpr (grand_lower (t n).1 _ _)) (size_positive _).le
  obtain ⟨r,v⟩ := density_limit conv l u
  exact ⟨r,v,common_limit conv l u v⟩

theorem attained_limit (g : ∀ n, Pairs (G n)) (d : ∀ n, Degree (G n) a)
    (o : ∀ n, OrbitClasses (G n) (c n)) (f : ∀ n, ConstantOn (G n) (c n) (b n))
    (h : ∀ n, Box (G n) (b n) B) (pb : 0 ≤ B) (t : ∀ n, Saturated (G n) (j n))
    (conv : ∀ μ, Tendsto (fun n => perSite (G n) (b n) μ) atTop (𝓝 (P μ)))
    {r : ℝ} (attained : ∀ n, j n / sizeOfGraph (V n) = r) :
    Tendsto (fun n => entropy (G n) (b n) (j n)) atTop (𝓝 (endpoint P r)) := by
  obtain ⟨s,w,_,l,_⟩ := thermodynamic_limit g d o f h pb t conv
  have eq : s = r := tendsto_nhds_unique w (by simp only [attained]; exact tendsto_const_nhds)
  rw [← eq]
  exact l

end DimerLimit
