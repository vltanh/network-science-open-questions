module

public import MayerRatios.InitialPair

@[expose] public section

namespace MayerRatios

open MeasureTheory Filter Finset
open scoped Classical
noncomputable section

namespace Tree

variable {d : ℕ} {f : Space d → ℝ}

private lemma parent_not_self {ι : Type} (t : Tree ι) (i : ι) : t.parent i ≠ some i := by
  intro h
  have e := t.level_step i
  rw [h,level_some] at e
  omega

private lemma base_tree (ι : Type) [Fintype ι] [Subsingleton ι] :
    (univ : Finset (Tree ι)) = {rootStar ι} := by
  ext t
  simp only [mem_univ,mem_singleton,true_iff]
  apply parent_injective
  funext i
  change t.parent i = none
  cases e : t.parent i with
  | none => rfl
  | some j =>
    rw [Subsingleton.elim j i] at e
    exact (parent_not_self t i e).elim

lemma rooted_base (hf : Repulsive f) (n : ℕ) [Subsingleton (Fin n)] :
    rooted f n = 1 / n.factorial := by
  have := sample_prob (Fin n) hf
  have hw : (rootStar (Fin n)).weight f = fun _ => 1 := by
    funext z
    apply prod_eq_one
    intro i _
    apply prod_eq_one
    intro j _
    rw [Subsingleton.elim j i]
    simp [pair]
  rw [rooted,tsum_fintype,base_tree,sum_singleton,integralWeight,hw]
  simp

private def twoPath (i : Fin 2) : Tree (Fin 2) where
  parent j := if j = i then none else some i
  depth j := if j = i then 1 else 2
  step j := by by_cases h : j = i <;> simp [h]

private lemma twoPath_weight (i : Fin 2) (hf : Repulsive f) :
    (twoPath i).integralWeight f = 1 := by
  have := sample_prob (Fin 2) hf
  have hw : (twoPath i).weight f = fun _ => 1 := by
    funext z
    fin_cases i <;> simp [weight,Fin.prod_univ_two,pair,twoPath,tag]
  rw [integralWeight,hw]
  simp

private lemma two_parent (t : Tree (Fin 2)) (i j : Fin 2) (hne : i ≠ j) :
    t.parent i = none ∨ t.parent i = some j := by
  cases e : t.parent i with
  | none => exact .inl rfl
  | some k =>
    have h : k ≠ i := fun hk => parent_not_self t i (hk ▸ e)
    exact .inr (congrArg some (show k = j by omega))

private lemma two_trees :
    (univ : Finset (Tree (Fin 2))) = {rootStar (Fin 2),twoPath 0,twoPath 1} := by
  ext t
  simp only [mem_univ,mem_insert,mem_singleton,true_iff]
  rcases two_parent t 0 1 (by decide) with h0 | h0 <;>
    rcases two_parent t 1 0 (by decide) with h1 | h1
  · left
    apply parent_injective
    funext i
    fin_cases i <;> simp [h0,h1,rootStar]
  · right; left
    apply parent_injective
    funext i
    fin_cases i <;> simp [h0,h1,twoPath]
  · right; right
    apply parent_injective
    funext i
    fin_cases i <;> simp [h0,h1,twoPath]
  · have e0 := t.level_step 0
    have e1 := t.level_step 1
    rw [h0,level_some] at e0
    rw [h1,level_some] at e1
    omega

lemma rooted_two (hf : Repulsive f) :
    rooted f 2 = ((rootStar (Fin 2)).integralWeight f + 2) / 2 := by
  have h0 : rootStar (Fin 2) ≠ twoPath 0 := by
    intro h
    have he := congrArg (fun t => t.parent 1) h
    simp [rootStar,twoPath] at he
  have h1 : rootStar (Fin 2) ≠ twoPath 1 := by
    intro h
    have he := congrArg (fun t => t.parent 0) h
    simp [rootStar,twoPath] at he
  have hd : twoPath 0 ≠ twoPath 1 := by
    intro h
    have he := congrArg (fun t => t.parent 0) h
    simp [twoPath] at he
  rw [rooted,tsum_fintype,two_trees,sum_insert (by simp [h0,h1]),sum_insert (by simp [hd]),
    sum_singleton,twoPath_weight 0 hf,twoPath_weight 1 hf]
  norm_num [Nat.factorial]

end Tree

/-- The first nontrivial coefficient has an absolute gap from one. -/
theorem initialGrowth {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    rooted f 0 = 1 ∧ rooted f 1 = 1 ∧ 9/8 ≤ rooted f 2 := by
  rw [Tree.rooted_base hf 0, Tree.rooted_base hf 1, Tree.rooted_two hf]
  refine ⟨by norm_num, by norm_num, ?_⟩
  linarith [Tree.star_pair_lower ⟨0,hd⟩ hf]

end
end MayerRatios
