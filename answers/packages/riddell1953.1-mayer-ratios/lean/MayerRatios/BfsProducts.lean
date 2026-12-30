module

public import MayerRatios.BfsEdges

@[expose] public section

namespace MayerRatios.Tree

open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {d : ℕ} {p : ι → ℝ} {f : Space d → ℝ}

/-- Summing the parent displacements recovers the original pinned positions. -/
lemma point_increments (t : Tree ι) (x : ι → Space d) (p : ι → ℝ) (v : Option ι) :
    t.point (fun i => (t.increments x i, p i)) v = pinned x v := by
  let z : ι → Draw d := fun i => (t.increments x i,p i)
  suffices a : ∀ n w, t.level w = n → t.point z w = pinned x w from a _ _ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro (_|i) he
    · rfl
    · rw [level_some,t.level_step] at he
      rw [point_step,ih (t.level (t.parent i)) (by omega) (t.parent i) rfl]
      exact add_sub_cancel _ _

lemma pair_increments (t : Tree ι) (he : ∀ y, f (-y) = f y) (hp : Function.Injective p)
    (x : ι → Space d) (i j : ι) :
    t.pair f (fun k => (t.increments x k,p k)) i j =
      if t.extraPair p i j then 1 + bondFactor f x (Sym2.mk (some i) (some j)) else 1 := by
  have hd : ¬(i ≠ j ∧ t.depth i = t.depth j ∧ p i = p j) :=
    fun h => h.1 (hp h.2.2)
  simp only [pair,hd,ite_false,point_increments,tag,extraPair,bondFactor_mk he,sub_eq_add_neg]

variable [Fintype ι]

lemma mandatory_product (t : Tree ι) (he : ∀ y, f (-y) = f y) (x : ι → Space d) :
    (∏ e ∈ t.mandatory, bondFactor f x e) =
      (-1 : ℝ) ^ Fintype.card ι * ∏ i, f (t.increments x i) := by
  rw [mandatory,prod_image t.parentBond_inj.injOn]
  simp only [bondFactor_mk he,← neg_one_mul (f _),prod_mul_distrib,prod_const,card_univ]
  rfl

lemma optional_product (t : Tree ι) (he : ∀ y, f (-y) = f y) (hp : Function.Injective p)
    (x : ι → Space d) :
    (∏ e ∈ t.optional p, (1 + bondFactor f x e)) =
      t.weight f (fun i => (t.increments x i,p i)) := by
  unfold optional
  rw [prod_image,prod_filter,Fintype.prod_prod_type,weight]
  · apply prod_congr rfl
    intro i _
    apply prod_congr rfl
    intro j _
    simp only [pair_increments t he hp,extraPair]
    congr 1
  · rintro ⟨i,j⟩ h ⟨k,l⟩ h' e
    have hij : t.extraPair p i j := (mem_filter.mp h).2
    have hkl : t.extraPair p k l := (mem_filter.mp h').2
    rcases Sym2.eq_iff.mp e with ⟨a,b⟩ | ⟨a,b⟩
    · exact Prod.ext (Option.some.inj a) (Option.some.inj b)
    · cases Option.some.inj a
      cases Option.some.inj b
      exact (extraPair_asymm hij hkl).elim

/-- Every connected graph in this interval is dominated by the product on the parent edges. -/
lemma inInterval.abs_graphKernel_le {t : Tree ι} {G : SimpleGraph (Option ι)}
    (h : t.inInterval p G) (hf : Repulsive f) (x : ι → Space d) :
    |graphKernel f G x| ≤ ∏ i, f (t.increments x i) := by
  have hmain : |∏ e ∈ t.mandatory, bondFactor f x e| = ∏ i, f (t.increments x i) := by
    rw [t.mandatory_product hf.even,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact abs_of_nonneg (prod_nonneg fun i _ => hf.nonneg _)
  rw [graphKernel,← prod_sdiff h.1,abs_mul,← hmain]
  apply mul_le_of_le_one_left (abs_nonneg _)
  rw [abs_prod]
  apply prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro e _
  rw [bondFactor,abs_neg,abs_of_nonneg (hf.nonneg _)]
  exact hf.le_one _

end
end MayerRatios.Tree
