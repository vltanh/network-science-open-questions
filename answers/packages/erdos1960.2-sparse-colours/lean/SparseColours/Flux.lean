module

public import SparseColours.LeafErrors

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V] {q : ℕ} [NeZero q] {r m Γ : ℕ}
open Real (sqrt exp)
variable {β t T : ℝ}

open Filter Topology

lemma leaf_flux (F : Graph V → ℝ) (m : ℕ) :
    draws (fun x => leaves x * F x) (m+1) 0 =
      ((m:ℝ)+1)*draws (fun x => avg fun e => leaf x e * F (e ::ₘ x)) m 0 := by
  have hh (x : Graph V) : leaves x * F x = mark (fun y e => leaf y e * F (e ::ₘ y)) x := by
    rw [mul_comm,leaves,← mark_mul]
    exact mark_congr x fun y e he => by rw [he,mul_comm]
  simp only [hh,draws_mark]

lemma isolate_flux (hn : 2 ≤ Fintype.card V) (F : Graph V → ℝ) (m : ℕ) :
    draws (fun x => isolateFlux x * F x) m 0 =
      ((m:ℝ)+1)*draws (fun x => avg fun e => leaf x e * F x) m 0 := by
  rw [← draws_mul]
  refine draws_congr _ _ fun y hy => ?_
  simp only [avg_mul,mean_leaf hn,isolateFlux,hy,Multiset.card_zero,zero_add,mul_assoc]

def near (q : ℕ) [NeZero q] (r : ℕ) (β t : ℝ) (x : Graph V) :=
  if fluct β x ≤ t then risk q r x else 0

lemma near_nn (x : Graph V) : 0 ≤ near q r β t x := by
  unfold near
  split
  · exact risk_nn _
  exact le_rfl

lemma near_le (x : Graph V) : near q r β t x ≤ risk q r x := by
  unfold near
  split
  · exact le_rfl
  exact risk_nn _

lemma near_pay (x : Graph V) (F : Graph V → ℝ) (h : |F x-β| ≤ fluct β x) :
    (β-t)*near q r β t x ≤ F x*near q r β t x ∧
    F x*near q r β t x ≤ (β+t)*near q r β t x := by
  by_cases ht : fluct β x ≤ t
  · have hv := abs_le.mp (h.trans ht)
    exact ⟨mul_le_mul_of_nonneg_right (by linarith) (near_nn _),
      mul_le_mul_of_nonneg_right (by linarith) (near_nn _)⟩
  simp only [near,ite_eq_right ht,mul_zero,le_refl,and_self]


lemma near_isolate (q : ℕ) [NeZero q] (r : ℕ) (β t : ℝ) (x : Graph V) :
    (β-t)*near q r β t x ≤ isolateFlux x*near q r β t x ∧
    isolateFlux x*near q r β t x ≤ (β+t)*near q r β t x :=
  near_pay x _ (le_add_of_nonneg_right (abs_nonneg _))

lemma near_leaf (q : ℕ) [NeZero q] (r : ℕ) (β t : ℝ) (x : Graph V) :
    (β-t)*near q r β t x ≤ leaves x*near q r β t x ∧
    leaves x*near q r β t x ≤ (β+t)*near q r β t x :=
  near_pay x _ (le_add_of_nonneg_left (abs_nonneg _))

lemma near_sides (hq : 3 ≤ q) (r : ℕ) (hn : 2 ≤ Fintype.card V)
    (ht : t + lip Γ ≤ T) {x : Graph V} (hx : x.card ≤ Γ * Fintype.card V) (e : Pair V) :
    leaf x e * near q r β t x ≤ leaf x e * near q r β T (e ::ₘ x) ∧
    leaf x e * near q r β t (e ::ₘ x) ≤ leaf x e * near q r β T x := by
  by_cases hd : degree (incident e.val.1) x = 0
  · have hh := abs_le.mp (fluct_lip hn hx e β)
    have hr := risk_nn (q:=q) (r:=r) x
    simp only [leaf,untouched,ite_eq_left hd,one_mul,near,leaf_risk hq r _ _ hd]
    constructor <;> split_ifs <;> linarith
  simp only [leaf,untouched,ite_eq_right hd,zero_mul,le_refl,and_self]

def massNear (V : Type) [Fintype V] (q : ℕ) [NeZero q] (r : ℕ) (β : ℝ) (m : ℕ) (t : ℝ) :=
  draws (near q r β t) m (0 : Graph V)

lemma flux_step (hq : 3 ≤ q) (r : ℕ) (hn : 2 ≤ Fintype.card V)
    (ht : t + lip Γ ≤ T) (hm : m ≤ Γ * Fintype.card V) :
    (β-t)*massNear V q r β m t ≤ (β+T)*massNear V q r β (m+1) T ∧
    (β-t)*massNear V q r β (m+1) t ≤ (β+T)*massNear V q r β m T := by
  unfold massNear
  simp only [← draws_mul]
  constructor
  · refine (draws_le (fun x => (near_isolate q r β t x).1) m 0).trans (le_trans ?_
      (draws_le (fun x => (near_leaf q r β T x).2) (m+1) 0))
    rw [isolate_flux hn,leaf_flux]
    refine mul_le_mul_of_nonneg_left (by_length m ?_) (by positivity)
    exact fun x hx => avg_le fun e => (near_sides hq r hn ht (hx.le.trans hm) e).1
  · refine (draws_le (fun x => (near_leaf q r β t x).1) (m+1) 0).trans (le_trans ?_
      (draws_le (fun x => (near_isolate q r β T x).2) m 0))
    rw [isolate_flux hn,leaf_flux]
    refine mul_le_mul_of_nonneg_left (by_length m ?_) (by positivity)
    exact fun x hx => avg_le fun e => (near_sides hq r hn ht (hx.le.trans hm) e).2

end SparseColours.Occ
