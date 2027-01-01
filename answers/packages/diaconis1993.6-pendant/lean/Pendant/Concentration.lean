module

public import Pendant.Blocked
public import Pendant.Weighted

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant

variable {V : Type} [Fintype V]

lemma vertex_nonneg (G : SimpleGraph V) (g : V → ℝ) : 0 ≤ vertexEnergy G g := by
  unfold vertexEnergy
  exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity)
    (by norm_num)

lemma complete_walk (hn : 0 < Fintype.card V) :
    Controls vertexCounting (vertexEnergy (⊤ : SimpleGraph V)) (Fintype.card V) := by
  intro g
  let z := (∑ i, g i) / (Fintype.card V : ℝ)
  have hp : (0:ℝ) < Fintype.card V := by exact_mod_cast hn
  have hz : ∑ i, (g i-z) = 0 := by
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ hp.ne').symm
  refine ⟨z,?_⟩
  rw [vertexCounting,← cliqueIdentity g z hz,vertexEnergy]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases he : i = j <;> simp [he]

omit [Fintype V] in
private lemma pair_sum_bound (S : Finset V) (g : V → ℝ) (z : ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, (g i - g j)^2) ≤ 2*S.card*∑ i ∈ S, (g i-z)^2 := by
  have he (i j : V) :
      (g i - g j)^2 = (g i-z)^2 + (g j-z)^2 - 2*(g i-z)*(g j-z) := by ring
  simp only [he,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_mul]
  linarith only [sq_nonneg ((∑ i ∈ S, g i) - S.card*z)]

lemma degree_subset (G : SimpleGraph V) (g : V → ℝ) (H : Finset V) (e z : ℝ)
    (hH : ∀ i ∈ H, e ≤ (G.degree i : ℝ)) :
    e*(∑ i ∈ H, (g i-z)^2) ≤ vertexCost G g z := by
  rw [mul_sum]
  exact (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hH i hi)
    (sq_nonneg (g i-z)))).trans (sum_le_univ_sum_of_nonneg fun _ => by positivity)

variable [DecidableEq V]

private def includeSet (H : Finset V) (B : Finset H) : Finset V :=
  B.map (Function.Embedding.subtype (· ∈ H))

private lemma restriction_sum (H : Finset V) (k : ℕ) (F : Finset V → ℝ) :
    (∑ B ∈ layer H k, F (includeSet H B)) = ∑ B ∈ (layer V k).filter (· ⊆ H), F B := by
  apply sum_nbij (includeSet H)
  · intro B hB
    rw [mem_filter,mem_layer,includeSet,card_map]
    exact ⟨mem_layer.mp hB,fun _ h => property_of_mem_map_subtype B h⟩
  · exact (map_injective _).injOn
  · intro A hA
    obtain ⟨ha,h⟩ := mem_filter.mp hA
    have he : includeSet H (A.subtype (· ∈ H)) = A := subtype_map_of_mem (fun _ hi => h hi)
    refine ⟨A.subtype (· ∈ H),?_,he⟩
    rw [mem_coe,mem_layer,← card_map (Function.Embedding.subtype (· ∈ H))]
    exact (congrArg card he).trans (mem_layer.mp ha)
  · exact fun _ _ => rfl

private lemma available_bound (G : SimpleGraph V) (H : Finset V)
    (f : Finset V → ℝ) (e γ : ℝ) (he : 0 < e) (hH : ∀ i ∈ H, e ≤ (G.degree i : ℝ))
    (hγ : 0 < γ) (hw : Controls (vertexCost G) (vertexEnergy G) γ)
    (B : Finset H) (g : V → ℝ) (hg : ∀ i ∉ includeSet H B, g i = f (insert i (includeSet H B))) :
    e*γ*availableFlow ⊤ (fun A => f (includeSet H A)) B ≤
      2*H.card*vertexEnergy G g := by
  obtain ⟨z,hz⟩ := hw g
  have hd := (mul_le_mul_of_nonneg_left (degree_subset G g H e z hH) hγ.le).trans hz
  have hf (i : H) (hi : i ∈ Bᶜ) : f (includeSet H (insert i B)) = g i := by
    have hi' : (i:V) ∉ includeSet H B :=
      fun h => mem_compl.mp hi ((mem_map' (Function.Embedding.subtype (· ∈ H))).mp h)
    rw [hg i hi',includeSet,map_insert]
    rfl
  have hcost : availableFlow ⊤ (fun A => f (includeSet H A)) B ≤
      2*H.card*∑ i ∈ H, (g i-z)^2 := by
    calc
      _ ≤ ∑ i ∈ Bᶜ, ∑ j ∈ Bᶜ, (g (i:V)-g (j:V))^2 := by
        apply sum_le_sum
        intro i hi
        apply sum_le_sum
        intro j hj
        simp only [hf i hi,hf j hj]
        split
        · exact le_rfl
        · exact sq_nonneg _
      _ ≤ 2*Bᶜ.card*∑ i ∈ Bᶜ, (g (i:V)-z)^2 :=
        pair_sum_bound _ (fun i : H => g i) _
      _ ≤ _ := by
        have hcard := card_le_univ Bᶜ
        rw [Fintype.card_coe] at hcard
        have hsub : (∑ i ∈ Bᶜ, (g (i:V)-z)^2) ≤ ∑ i ∈ H, (g i-z)^2 := by
          rw [← sum_attach H (fun i => (g i-z)^2)]
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
        exact mul_le_mul (by gcongr) hsub (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hcost (mul_pos he hγ).le,
    mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) H.card)]

/-- Concentration on configurations supported entirely on high-degree sites.
See `lem:concentration`. -/
theorem concentration {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (f : Finset V → ℝ) (H : Finset V) (e γ : ℝ)
    (hr : 0 < r) (hm : r < H.card) (he : 0 < e) (hH : ∀ i ∈ H, e ≤ (G.degree i : ℝ))
    (hγ : 0 < γ) (hw : Controls (vertexCost G) (vertexEnergy G) γ) :
    ∃ z : ℝ, e*γ*(∑ A ∈ (layer V r).filter (· ⊆ H), (f A-z)^2) ≤
      extensionConstant r * exclusionEnergy G r f := by
  have hc := countingComparison (⊤ : SimpleGraph H) r hr (by rwa [Fintype.card_coe])
  cases r with
  | zero => exact (Nat.not_lt_zero _ hr).elim
  | succ k =>
    obtain ⟨g,hg,hb⟩ := blocked G k f
    let F := fun A => f (includeSet H A)
    have hp : (0:ℝ) < H.card := by exact_mod_cast Nat.zero_lt_of_lt hm
    have hn : 0 < Fintype.card H := by rw [Fintype.card_coe]; exact Nat.zero_lt_of_lt hm
    obtain ⟨z,hz⟩ := (hc _).mp (complete_walk hn) F
    unfold exclusionCounting at hz
    rw [Fintype.card_coe,restriction_sum H (k+1) (fun A => (f A-z)^2)] at hz
    have h₁ : e*γ*(∑ B ∈ layer H k, availableFlow ⊤ F B) ≤
        2*H.card*(∑ B ∈ layer H k, vertexEnergy G (g (includeSet H B))) := by
      rw [mul_sum,mul_sum]
      exact sum_le_sum fun B _ => available_bound G H f e γ he hH hγ hw B _ (hg _)
    rw [available_sum,restriction_sum H k (fun B => vertexEnergy G (g B))] at h₁
    have h₂ : (∑ B ∈ (layer V k).filter (· ⊆ H), vertexEnergy G (g B)) ≤
        extensionConstant (k+1) * exclusionEnergy G (k+1) f := by
      rw [extensionConstant,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun B _ _ => vertex_nonneg G (g B))) hb
    refine ⟨z,?_⟩
    apply le_of_mul_le_mul_left _ hp
    linarith only [h₁,mul_le_mul_of_nonneg_left hz (mul_pos he hγ).le,
      mul_le_mul_of_nonneg_left h₂ hp.le]

end Pendant
