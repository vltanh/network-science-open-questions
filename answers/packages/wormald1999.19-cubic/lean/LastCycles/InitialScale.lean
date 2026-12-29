module

public import LastCycles.FlowScale

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {A : Type} {E F : Finset (A × A)} {a b i : ℕ} {e : A × A} {v : A}
variable [Fintype A] {q : A → ℕ} {R : Profile A} {x : ℝ} {d l j m : ℕ}
open Filter Topology

def weightAt (E : Finset (A × A)) (q : A → ℕ) (a : ℕ) : ℝ :=
  if minimal E q then a else 0

lemma baseline_limit (hd : 2 ≤ d) (h : full ∅ q) :
    Tendsto (fun x => baseline d q x / poisson (d-1) x ^ Fintype.card A) atTop
      (𝓝 (weightAt ∅ q 1)) := by
  have hq (v : A) : 2 ≤ q v := by simpa [loadAt] using h v
  have hp (v : A) : Tendsto (fun x => poisson (d+1-q v) x / poisson (d-1) x)
      atTop (𝓝 (if q v = 2 then (1:ℝ) else 0)) := by
    have := hq v
    have hh := ratio_below (by omega : 1 ≤ d-1) (show d+1-q v ≤ d-1 by omega)
    simpa only [show d+1-q v = d-1 ↔ q v = 2 by omega] using hh
  have ht := tendsto_finsetProd univ (fun v _ => hp v)
  have he : (∏ v, if q v = 2 then (1:ℝ) else 0) = weightAt ∅ q 1 := by
    rw [prod_ite_zero,weightAt]
    simp [minimal,loadAt]
  rw [he] at ht
  refine ht.congr' (.of_forall fun x => ?_)
  simp only [prod_div_distrib,prod_const,card_univ,baseline]

lemma blank_limit (hd : 2 ≤ d) (hr : flow d R) (h : full ∅ q) :
    Tendsto (normalizedFlow d R ∅ q) atTop (𝓝 (weightAt ∅ q 1)) := by
  refine (baseline_limit hd h).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  have hh (v : A) : 2 ≤ q v := by simpa [loadAt] using h v
  rw [normalizedFlow,rescale,blank_profile hr (fun v => Nat.zero_lt_of_lt (hh v)) hx,
    card_empty,pow_zero]
  ring

lemma Forest.decay_pos (f : Forest E a b) (he : E.Nonempty) (h : full E q) :
    0 < decay E q := by
  have ha : Fintype.card A < #(charged q)+#E := by
    have := f.components_pos he
    have := f.charge_lower h
    omega
  exact sub_pos.mpr (by exact_mod_cast ha)

lemma Forest.weighted_sum (f : Forest E a b) {g : A × A → ℕ}
    (hs : ∑ e ∈ E, g e = b*a) (q : A → ℕ) :
    ∑ e ∈ E, weightAt (E.erase e) (reserve q e) (g e) =
      decay E q * weightAt E q a := by
  by_cases h : minimal E q
  · have hh (e) (he : e ∈ E) :
        weightAt (E.erase e) (reserve q e) (g e) = g e := by
      rw [weightAt,ite_eq_left ((minimal_delete he).mpr h)]
    have hc : (Fintype.card A:ℝ) + b = (#(charged q):ℝ) + #E :=
      by exact_mod_cast f.charge_eq h
    rw [sum_congr rfl hh,← Nat.cast_sum,hs,weightAt,ite_eq_left h,decay,← hc,Nat.cast_mul]
    ring
  have hh (e) (he : e ∈ E) :
      weightAt (E.erase e) (reserve q e) (g e) = 0 := by
    rw [weightAt,ite_eq_right (fun t => h ((minimal_delete he).mp t))]
  rw [sum_eq_zero hh,weightAt,ite_eq_right h,mul_zero]

end LastCycles
