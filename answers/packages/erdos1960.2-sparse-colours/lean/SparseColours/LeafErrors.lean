module

public import SparseColours.CrossMark

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V] {q : ℕ} [NeZero q] {r m Γ : ℕ}
open Real (sqrt exp)
variable {x : Graph V} {β : ℝ}

open Filter Topology

def singletonHit (u : V) (x : Graph V) := if degree (incident u) x = 1 then (1:ℝ) else 0

lemma singleton_bound (u : V) (x : Graph V) :
    mark (fun y e => flag (incident u) e * singletonHit u (e ::ₘ y)) x ≤ 1 := by
  rw [mark_flag,singletonHit]
  split
  · rename_i h
    simp [h]
  simp

lemma ends_loss (x : Graph V) (f e : Pair V) :
    leaf x e - leaf (f ::ₘ x) e ≤
    flag (incident f.val.1) e * singletonHit f.val.1 (e ::ₘ x) +
    flag (incident f.val.2) e * singletonHit f.val.2 (e ::ₘ x) := by
  rw [leaf,leaf,untouched_step,sub_sub_cancel]
  have hn (u : V) : 0 ≤ flag (incident u) e * singletonHit u (e ::ₘ x) :=
    mul_nonneg (flag_nn _ _) (by unfold singletonHit; split <;> simp)
  by_cases he : incident e.val.1 f = true
  · have ht : flag (incident e.val.1) f * untouched x e.val.1 ≤
        flag (incident e.val.1) e * singletonHit e.val.1 (e ::ₘ x) := by
      have hi : incident e.val.1 e = true := by simp [incident]
      simp [flag,hi,he,singletonHit,(incident_step _ hi x).1,untouched]
    refine ht.trans ?_
    rcases (incident_iff _ _).mp he with hh|hh
    · rw [hh]
      exact le_add_of_nonneg_right (hn _)
    · rw [hh]
      exact le_add_of_nonneg_left (hn _)
  rw [flag,ite_eq_right he,zero_mul]
  exact add_nonneg (hn _) (hn _)

lemma leaves_lip (x : Graph V) (f : Pair V) :
    |leaves (f ::ₘ x) - leaves x| ≤ 2 := by
  have hh := mark_le x (T:=fun y e => leaf y e - leaf (f ::ₘ y) e)
    (U:=fun y e =>
      flag (incident f.val.1) e * singletonHit f.val.1 (e ::ₘ y) +
      flag (incident f.val.2) e * singletonHit f.val.2 (e ::ₘ y))
    (fun y e _ => ends_loss y f e)
  rw [mark_sub,mark_add] at hh
  have hl := hh.trans (add_le_add (singleton_bound _ _) (singleton_bound _ _))
  have hr := mark_le (T:=fun y e => leaf (f ::ₘ y) e) (U:=leaf) x (fun y e _ => leaf_anti y f e)
  unfold leaves
  rw [mark_cons,abs_le]
  exact ⟨by linarith only [hl,show 0 ≤ leaf x f from untouched_nn _ _],
    by linarith only [hr,show leaf x f ≤ 1 from untouched_le _ _]⟩

def isolateFlux (x : Graph V) := (x.card+1:ℝ)*emptyShare x

def fluct (β : ℝ) (x : Graph V) :=
  |isolateFlux x-β| + |leaves x-β|

def lip (Γ : ℕ) : ℝ := 2*Γ+5

lemma isolate_bounds (hn : 2 ≤ Fintype.card V) (x : Graph V) :
    0 ≤ emptyShare x ∧ emptyShare x ≤ 1 := by
  have := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  exact ⟨avg_nonneg (untouched_nn x),(avg_le (untouched_le x)).trans_eq (avg_const _)⟩

lemma isolate_lip (hn : 2 ≤ Fintype.card V) (h : x.card ≤ Γ*Fintype.card V)
    (f : Pair V) :
    |isolateFlux (f ::ₘ x) - isolateFlux x| ≤ 2*(Γ:ℝ)+3 := by
  have hc : (x.card:ℝ) ≤ (Γ:ℝ)*Fintype.card V := by exact_mod_cast h
  have hh := mul_le_mul_of_nonneg_left (drop_share x f).2 (Nat.cast_nonneg x.card)
  have ht : (x.card:ℝ) * (2/Fintype.card V) ≤ 2*Γ := by
    rw [← mul_div_assoc,div_le_iff₀ (cast_pos hn)]
    linarith only [hc]
  unfold isolateFlux
  rw [Multiset.card_cons,Nat.cast_succ,abs_le]
  have h₁ := isolate_bounds hn (f ::ₘ x)
  have h₂ := isolate_bounds hn x
  constructor
  · linarith only [h₁.1,h₂.2,hh,ht]
  · linarith only [h₁.2,h₂.1,Nat.cast_nonneg (α:=ℝ) Γ,
      mul_nonneg (Nat.cast_nonneg x.card) (drop_share x f).1]


lemma fluct_lip (hn : 2 ≤ Fintype.card V) (h : x.card ≤ Γ*Fintype.card V)
    (f : Pair V) (β : ℝ) : |fluct β (f ::ₘ x) - fluct β x| ≤ lip Γ := by
  have hh (a b : ℝ) : abs (|a-β| - |b-β|) ≤ |a-b| :=
    (abs_abs_sub_abs_le _ _).trans_eq (by rw [sub_sub_sub_cancel_right])
  unfold fluct
  rw [add_sub_add_comm]
  refine (abs_add_le _ _).trans ?_
  exact (add_le_add ((hh _ _).trans (isolate_lip hn h f))
    ((hh _ _).trans (leaves_lip x f))).trans_eq (by unfold lip; ring)

lemma by_length {E : Type} [Fintype E] {F G : Multiset E → ℝ} (m : ℕ)
    (h : ∀ x, x.card = m → F x ≤ G x) : draws F m 0 ≤ draws G m 0 := by
  let H := fun x : Multiset E => if x.card = m then F x else G x
  have he : draws F m 0 = draws H m 0 :=
    draws_congr _ _ (fun y hy => by simp [H,hy])
  rw [he]
  exact draws_le (fun y => by unfold H; split; exact h _ (by assumption); exact le_rfl) _ _

def refFlux (V : Type) [Fintype V] (m : ℕ) := (m+1:ℝ)*decay V ^ m

lemma isolate_error (hn : 2 ≤ Fintype.card V) (m : ℕ) :
    draws (fun x : Graph V => |isolateFlux x - refFlux V m|) m 0 ≤
      (m+1:ℝ)*(3/sqrt (Fintype.card V)) := by
  have hv := (share_second hn m).trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (by norm_num : (2:ℝ) ≤ 8) (by positivity)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mean_error hn m (share_first hn m) hv)
    (by positivity : 0 ≤ (m+1:ℝ)))
  rw [← draws_mul]
  apply by_length
  intro x hx
  rw [isolateFlux,hx,refFlux,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (m+1:ℝ))]

lemma leaves_error (hn : 2 ≤ Fintype.card V) (m : ℕ) :
    draws (fun x : Graph V => |leaves x - refFlux V m|) (m+1) 0 ≤
      (m+1:ℝ)*(3/sqrt (Fintype.card V)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mean_error hn _ (leafShare_first hn m) (leafShare_second hn m))
    (by positivity : 0 ≤ (m+1:ℝ)))
  rw [← draws_mul]
  apply draws_le
  intro x
  rw [← abs_of_nonneg (show 0 ≤ (m+1:ℝ) by positivity),← abs_mul,leafShare,
    mul_sub,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul,refFlux]


def fluctSize (Γ : ℕ) : ℝ := 6*Γ+8

lemma fluct_mean (hn : 2 ≤ Fintype.card V) (hm : m ≤ Γ*Fintype.card V) :
    draws (fluct (refFlux V m)) m (0 : Graph V) ≤ fluctSize Γ * sqrt (Fintype.card V) := by
  have := pair_nonempty hn
  let β := refFlux V m
  let F := fun x : Graph V => |leaves x-β|
  have he : draws F m 0 ≤ 2 + draws F (m+1) 0 := by
    rw [draws_succ,← draws_const (E:=Pair V) 2 m 0,← draws_add]
    apply draws_le
    intro x
    rw [← avg_const (A:=Pair V) 2,← avg_add,← avg_const (A:=Pair V) (F x)]
    refine avg_le fun e => ?_
    exact (abs_sub_le _ (leaves (e ::ₘ x)) _).trans
      (add_le_add (by rw [abs_sub_comm]; exact leaves_lip x e) le_rfl)
  have ht := he.trans (add_le_add le_rfl (leaves_error hn m))
  unfold fluct
  rw [draws_add]
  refine (add_le_add (isolate_error hn m) ht).trans ?_
  have hs := sqrtn_one (show 1 ≤ Fintype.card V by omega)
  have hp := Real.sqrt_pos.mpr (cast_pos hn)
  have hu : (m:ℝ)+1 ≤ ((Γ:ℝ)+1)*Fintype.card V := by
    have hh : (m:ℝ) ≤ (Γ:ℝ)*Fintype.card V := by exact_mod_cast hm
    have hh' : 2 ≤ (Fintype.card V:ℝ) := by exact_mod_cast hn
    linarith
  have h : (m+1:ℝ)*(3/sqrt (Fintype.card V)) ≤
      3*((Γ:ℝ)+1)*sqrt (Fintype.card V) := by
    rw [← mul_div_assoc,div_le_iff₀ hp,mul_assoc (3*((Γ:ℝ)+1)),← sq,
      Real.sq_sqrt (by positivity)]
    linarith only [hu]
  unfold fluctSize
  linarith only [h,hs]

end SparseColours.Occ
