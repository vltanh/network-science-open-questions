module

public import SparseColours.PaletteLimit

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V] {q : ℕ} [NeZero q] {r m Γ : ℕ}
open Real (sqrt exp)

open Filter Topology

def witness (q : ℕ) [NeZero q] (r : ℕ) (x : Graph V) (e : Pair V) :=
  if ((e ::ₘ x).map key).Nodup then charged q r x e else 0

def risk (q : ℕ) [NeZero q] (r : ℕ) (x : Graph V) := avg (witness q r x)

lemma witness_nn (x : Graph V) (e : Pair V) : 0 ≤ witness q r x e := by
  unfold witness
  split
  · exact charged_nonneg _ _ _ _
  exact le_rfl

lemma risk_nn (x : Graph V) : 0 ≤ risk q r x := avg_nonneg (witness_nn _)

lemma small_degree (hq : 3 ≤ q) (x : Graph V) (u : V) (e : Pair V)
    (he : incident u e = true) (hd : degree (incident u) x ≤ 1) :
    opt q (e ::ₘ x) = opt q x := by
  have hh := incident_step _ he x
  have he' : degree (incident u) (e ::ₘ x) < q := by omega
  have hd' : degree (incident u) x < q := by omega
  rw [peel_one q (e ::ₘ x) u he',peel_one q x u hd']
  exact congrArg _ hh.2.1

lemma leaf_witness (hq : 3 ≤ q) (r : ℕ) (x : Graph V) (f : Pair V)
    (hf : degree (incident f.val.1) x = 0) (e : Pair V) :
    witness q r (f ::ₘ x) e = witness q r x e := by
  by_cases he : incident f.val.1 e = true
  · have hi : incident f.val.1 f = true := by simp [incident]
    have hh : degree (incident f.val.1) (f ::ₘ x) ≤ 1 := by
      rw [(incident_step _ hi _).1,hf]
    have h₀ := small_degree hq _ _ e he (le_trans hf.le zero_le_one)
    have h₁ := small_degree hq _ _ e he hh
    simp [witness,charged,fatal,h₀,h₁]
  have hd : degree (incident f.val.1) (e ::ₘ x) = 0 := ((absent_step _ he x).1).trans hf
  have hh : ((f ::ₘ e ::ₘ x).map key).Nodup ↔ ((e ::ₘ x).map key).Nodup := by
    rw [Multiset.map_cons,Multiset.nodup_cons,and_iff_right (unused_key hd)]
  rw [witness,witness,← charged_difference,← charged_difference,Multiset.cons_swap e f]
  simp only [hh,feasible,leaf_opt hq x f hf,
    leaf_opt hq _ f hd]

lemma leaf_risk (hq : 3 ≤ q) (r : ℕ) (x : Graph V) (f : Pair V)
    (hf : degree (incident f.val.1) x = 0) : risk q r (f ::ₘ x) = risk q r x :=
  congrArg avg (funext (leaf_witness hq r x f hf))

lemma risk_drop (hn : 2 ≤ Fintype.card V) (x : Graph V) :
    risk q r x ≤ success q r x - avg (fun e => success q r (e ::ₘ x)) := by
  have := pair_nonempty hn
  refine le_trans (avg_le (g:=fun e => success q r x - success q r (e ::ₘ x)) ?_)
    (by rw [avg_sub,avg_const])
  intro e
  unfold witness
  rw [← charged_difference]
  split
  · rename_i hh
    have hd := (Multiset.nodup_cons.mp (by rw [Multiset.map_cons] at hh; exact hh)).2
    simp only [success,ite_eq_left hh,ite_eq_left hd,le_refl]
  · rename_i hh
    rw [show success q r (e ::ₘ x) = 0 by simp only [success,ite_eq_right hh],sub_zero]
    exact success_nn r _


lemma restrict_iid (hm : m ≤ lengthAll V) (F : (Fin m → Pair V) → ℝ) :
    avg (fun ω => if Function.Injective (fun i => key (ω i)) then F ω else 0) =
      proportion V m * avg (fun ω : Fresh V m => F ω.val) := by
  have hs : (∑ ω, if Function.Injective (fun i => key (ω i)) then F ω else 0) =
      ∑ ω : Fresh V m, F ω.val := by
    rw [← sum_filter]
    exact sum_subtype _ (by intro x; exact mem_filter.trans (and_iff_right (mem_univ _))) _
  rw [avg,hs,proportion,avg]
  have ha : 0 < (Fintype.card (Fresh V m):ℝ) := allowed_pos hm
  unfold allowed words
  field_simp

lemma avg_snoc {E : Type} [Fintype E] (F : (Fin m → E) → E → ℝ) :
    avg (fun ω : Fin (m+1) → E => F (Fin.init ω) (ω (Fin.last m))) =
      avg (fun ω => avg (F ω)) := by
  rw [avg_equiv _ (Fin.snocEquiv (fun _ : Fin (m+1) => E))]
  simp only [Fin.snocEquiv_apply,Fin.init_snoc,Fin.snoc_last,avg,Fintype.card_prod,Nat.cast_mul,
    Fintype.sum_prod_type,← mul_sum,mul_inv_rev]
  rw [sum_comm]
  ring

lemma risk_prob (q : ℕ) [NeZero q] (r : ℕ) (hm : m < lengthAll V) :
    draws (risk q r) m (0 : Graph V) =
      proportion V (m+1) * (failureProb V q r (m+1) - failureProb V q r m) := by
  let F := fun ω : Fin (m+1) → Pair V =>
    feasible q r (lastGraph 0 (Fin.init ω)) - feasible q r (lastGraph 0 ω)
  have he (ω : Fin (m+1) → Pair V) :
      witness q r (lastGraph 0 (Fin.init ω)) (ω (Fin.last m)) =
        if Function.Injective (fun i => key (ω i)) then F ω else 0 := by
    rw [witness,← charged_difference,← last_snoc]
    simp only [last_distinct,F]
  rw [← last_avg]
  unfold risk
  rw [← avg_snoc (fun ω : Fin m → Pair V => witness q r (lastGraph 0 ω))]
  simp only [he]
  rw [restrict_iid hm F,failure_formula q r hm,failure_formula q r hm.le]
  congr 1
  unfold F
  rw [avg_sub]
  have hl : avg (fun ω : Fresh V (m+1) => feasible q r (lastGraph 0 (Fin.init ω.val))) =
      survivesAt V q r m :=
    avg_shorten hm (fun ω => feasible q r (lastGraph 0 ω.val))
  rw [hl]
  unfold survivesAt
  ring

end SparseColours.Occ
