module

public import LastCycles.Lists

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {V : Type} [Fintype V] {n d l r t i I y : ℕ} {G J : Graph V}
  {x h : ℝ} {v w : V}
variable {L : List ℕ} {S : ℝ} {p : Fin l ↪ V}
open Filter Topology

lemma runTo_time {P : Graph V → ℝ} (hp : increasing P)
    (d t : ℕ) (G : Graph V) {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    runTo d P a t G x ≤ runTo d P b t G x := by
  induction t generalizing x G with
  | zero => exact le_rfl
  | succ t ih =>
    rw [runTo]
    split
    · rename_i h
      rw [runTo,ite_eq_left ⟨h.1,h.2.trans_le hab⟩]
      exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => ih _ _) (by positivity)
    exact runTo_lower hp _ _ _ _ _

lemma perimeter_placed (l : ℕ) (G : Graph V) :
    cycles l G = placed (perimeter l) G / rootFactor l := by
  have he : placements (perimeter l) G = roots l G := by
    ext p
    simp only [placements,mem_filter,mem_univ,true_and,on_perimeter]
  rw [cycles,placed,he,rootFactor]

lemma cycle_limit (hd : 2 ≤ d) (hl : 3 ≤ l) (hs : 0 ≤ S) :
    Tendsto (fun n => earlyMoment d l 1 n S) atTop (𝓝 (rateAt d S l)) := by
  have h := embedding_limit hd hs (perimeter_oriented hl)
    ((Fintype.card_fin l).trans (perimeter_size l).symm)
  apply (h.div_const (rootFactor l)).congr'
  refine .of_forall fun n => ?_
  simp only [earlyMoment,perimeter_placed,pow_one,prefixAvg,div_eq_inv_mul]
  exact (runTo_scale d (d*n/2) _ (placed (perimeter l)) _ _ _).symm

def ceilingRate (d l : ℕ) := fun x => rateAt d (max 0 x) l

def intensity (d l : ℕ) := ⨆ x : ℝ, ceilingRate d l x

lemma rate_monotone (hd : 2 ≤ d) (hl : 3 ≤ l) : Monotone (ceilingRate d l) := by
  intro x y hxy
  refine le_of_tendsto_of_tendsto
    (cycle_limit hd hl (le_max_left 0 x)) (cycle_limit hd hl (le_max_left 0 y)) ?_
  exact .of_forall fun _ => runTo_time (cycles_increasing l 1) _ _ _
    (max_le_max le_rfl hxy) _

lemma rate_bounded (hd : 2 ≤ d) (hl : 3 ≤ l) : BddAbove (Set.range (ceilingRate d l)) := by
  obtain ⟨C,_,hC⟩ := boundedMoments d l 1 hd hl
  refine ⟨C,?_⟩
  rintro _ ⟨x,rfl⟩
  exact le_of_tendsto (cycle_limit hd hl (le_max_left 0 x))
    (.of_forall fun n => (early_le _ _ _ _ _).trans (hC n))

lemma intensity_pos (hd : 2 ≤ d) (hl : 3 ≤ l) : 0 < intensity d l :=
  lt_of_lt_of_le (rate_pos hd hl (show 0 < max 0 (1:ℝ) by norm_num))
    (le_ciSup (rate_bounded hd hl) 1)

lemma intensity_limit (hd : 2 ≤ d) (hl : 3 ≤ l)
    (R : Profile (Fin l)) (hr : flow d R) :
    Tendsto (cycleRate l R) atTop (𝓝 (intensity d l)) := by
  apply (tendsto_atTop_ciSup (rate_monotone hd hl) (rate_bounded hd hl)).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  rw [ceilingRate,max_eq_right hx,rateAt,cycleRate,cycleRate]
  exact congrArg (· / rootFactor l)
    ((profile_flow (by omega : 1 ≤ d)).unique hr _ _ hx)

lemma plant_series (hd : 2 ≤ d) (hl : validList L) :
    Tendsto (fun S : ℕ => (L.map (rateAt d S)).prod)
      atTop (𝓝 (L.map (intensity d)).prod) := by
  induction L with
  | nil => simp
  | cons l L ih =>
    have hh := intensity_limit hd (valid_cons.mp hl).1 (profile d) (profile_flow (by omega))
    simp only [List.map_cons,List.prod_cons]
    exact (hh.comp tendsto_natCast_atTop_atTop).mul (ih (valid_cons.mp hl).2)

end LastCycles
