module

public import Pendant.RayleighGap

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant.FiniteChain

variable {X Y : Type} (S : Finset X) (q : X → Finset Y) (step : X → Y → X)

def flux (F : X → X → ℝ) := ∑ x ∈ S, ∑ i ∈ q x, F x (step x i)

def balanced := ∀ F : X → X → ℝ, flux S q step F = flux S q step (fun x y => F y x)

variable (w : X → ℝ) (P : (X → ℝ) → X → ℝ)

structure Proposals : Prop where
  size : ∀ i ∈ S, ((q i).card:ℝ) = w i
  positive : ∀ i ∈ S, 1 ≤ w i
  closed : ∀ i ∈ S, ∀ j ∈ q i, step i j ∈ S
  rule : ∀ f i, P f i = (∑ j ∈ q i, f (step i j)) / w i
  balance : balanced S q step

lemma law (h : Proposals S q step w P) : reversible S w P := by
  have hw (i) (hi : i ∈ S) := zero_lt_one.trans_le (h.positive i hi)
  refine ⟨fun i hi => ⟨hw i hi,?_⟩,?_,?_⟩
  · rw [h.rule,sum_const,nsmul_eq_mul,mul_one,h.size i hi,div_self (hw i hi).ne']
  · intro f hf i hi
    rw [h.rule]
    exact div_nonneg (sum_nonneg fun j hj => hf _ (h.closed i hi j hj)) (hw i hi).le
  · intro f g
    have ht (u v : X → ℝ) : (∑ x ∈ S, w x*v x*P u x) =
        flux S q step (fun x y => v x*u y) := by
      apply sum_congr rfl
      intro x hx
      rw [h.rule,← mul_sum]
      have := hw x hx
      field_simp
    rw [ht,ht,h.balance]
    unfold flux
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

def jumpEnergy (f : X → ℝ) := flux S q step (fun x y => (f x-f y)^2) / 2

lemma form_identity (h : Proposals S q step w P) (f : X → ℝ) :
    jumpEnergy S q step f = shifted S w P 0 f f := by
  have eq : shifted S w P 0 f f = flux S q step (fun x y => f x * (f x-f y)) := by
    apply sum_congr rfl
    intro x hx
    have := zero_lt_one.trans_le (h.positive x hx)
    rw [h.rule,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,h.size x hx]
    field_simp
    ring
  rw [eq,jumpEnergy,div_eq_iff (by norm_num : (2:ℝ) ≠ 0),mul_two]
  conv_rhs => rhs; rw [h.balance]
  unfold flux
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring

lemma sorted [Fintype X] (hn : S.Nontrivial) (h : Proposals S q step w P)
    (E : (X → ℝ) → ℝ) (hs : ∀ f, E f = jumpEnergy S q step f) :
    ∃ b : ℝ, 0 ≤ b ∧ second S w P (1-b) ∧ (∀ a, Controls (mass S w) E a ↔ a ≤ b) := by
  refine identify S w P hn h.positive (law S q step w P h) E ?_ ?_
    (fun f => (hs f).trans (form_identity S q step w P h f))
  · intro f
    rw [hs]
    exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  · rw [funext hs]
    exact (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun i _ =>
      ((continuous_apply x).sub (continuous_apply (step x i))).pow 2).div_const _

end Pendant.FiniteChain
