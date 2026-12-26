module

public import FactorObstructions.PairCuts

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

private lemma step_exists {I : Type*} [Fintype I] (a b : I → ℝ)
    (h : ∀ i, 0 ≤ b i ∧ (b i = 0 → a i ≤ 0)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, t * a i ≤ b i := by
  let F := insert (1 : ℝ) ((univ.filter fun i => 0 < a i).image fun i => b i / a i)
  obtain ⟨t,ht,hmin⟩ := exists_min_image F id (insert_nonempty _ _)
  have hp : 0 < t := by
    rcases mem_insert.mp ht with rfl|hi
    · exact zero_lt_one
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hi
    have ha := (mem_filter.mp hi').2
    exact div_pos ((h i).1.lt_of_ne fun he => not_le.mpr ha ((h i).2 he.symm)) ha
  refine ⟨t,hp,fun i => ?_⟩
  by_cases hi : 0 < a i
  · apply (le_div_iff₀ hi).mp
    exact hmin _ (mem_insert_of_mem (mem_image.mpr
      ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩))
  exact (mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_gt hi)).trans (h i).1

variable {d : ℝ} {z : E → ℝ}

lemma Down.step (hz : G.Down (G.full d) z) (hd : G.DegreeCap d) (h₄ : 4 ≤ d) :
    ∃ t : ℝ, 0 < t ∧ (∀ e, t * (-z e) ≤ 2) ∧ (∀ e, t * z e ≤ d - 2) ∧
      ∀ v, t * (∑ e ∈ G.star v, z e) ≤ 2 * (d - (G.star v).card) := by
  let a : E ⊕ E ⊕ V → ℝ := Sum.elim (fun e => -z e)
    (Sum.elim z (fun v => ∑ e ∈ G.star v, z e))
  let b : E ⊕ E ⊕ V → ℝ := Sum.elim (fun _ => 2)
    (Sum.elim (fun _ => d - 2) (fun v => 2 * (d - (G.star v).card)))
  have h (i) : 0 ≤ b i ∧ (b i = 0 → a i ≤ 0) := by
    rcases i with e|e|v <;> simp only [a,b,Sum.elim_inl,Sum.elim_inr]
    · constructor <;> intros <;> linarith
    · constructor <;> intros <;> linarith
    exact ⟨by linarith [hd v], fun he => hz.2 v (mem_full.mpr (by linarith))⟩
  obtain ⟨t,hp,ht⟩ := step_exists a b h
  exact ⟨t,hp,fun e => ht (.inl e),fun e => ht (.inr (.inl e)),
    fun v => ht (.inr (.inr v))⟩

omit [Fintype E] [Fintype V] in
lemma affine_sum (ht : 0 < d) (z : E → ℝ) (t : ℝ) (M : Finset E) :
    d * (∑ e ∈ M, (2 + t * z e) / d) = 2 * M.card + t * ∑ e ∈ M, z e := by
  simp only [mul_sum,mul_div_cancel₀ _ ht.ne',sum_add_distrib,sum_const,nsmul_eq_mul]
  ring

lemma Down.relax (hz : G.Down (G.full d) z) (hd : G.DegreeCap d) (h₄ : 4 ≤ d)
    (hg : G.Bridgeless) :
    ∃ t : ℝ, 0 < t ∧ G.Relax 1 3 (fun e => (2 + t * z e) / d) := by
  obtain ⟨t,hp,hl,hu,hv⟩ := hz.step hd h₄
  have h₀ : 0 < d := by linarith
  have hpair : G.paired (fun e => (2 + t * z e) / d) :=
    fun S a b hn hc => by simp only [hz.1 _ _ _ hn hc]
  refine ⟨t,hp,hpair.relax hg (fun e => ?_) (fun e => ?_) (fun v => ?_)⟩
  · exact div_nonneg (by linarith [hl e]) h₀.le
  · exact (div_le_iff₀ h₀).mpr (by linarith [hu e])
  apply le_of_mul_le_mul_left _ h₀
  rw [affine_sum h₀]
  linarith [hv v]

lemma BaselineOptimal.direction (hb : G.BaselineOptimal d w) (gl : G.Loopless)
    (hg : G.Bridgeless) (hd : G.DegreeCap d) (h₄ : 4 ≤ d) (hz : G.Down (G.full d) z) :
    weight w z ≤ 0 := by
  obtain ⟨t,hp,hy⟩ := hz.relax hd h₄ hg
  have h := (rigidity gl hg hd h₄ w).mp hb _ hy
  have h₀ : 0 < d := by linarith
  have he : d * weight w (fun e => (2 + t * z e) / d) =
      2 * (∑ e, w e) + t * weight w z := by
    simp only [weight,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [mul_left_comm,mul_div_cancel₀ _ h₀.ne']
    ring
  rw [he] at h
  exact le_of_mul_le_mul_left (by linarith : t * weight w z ≤ t * 0) hp

end FactorObstructions.Graph
