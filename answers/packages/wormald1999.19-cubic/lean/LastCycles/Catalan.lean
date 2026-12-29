module

public import LastCycles.IntegrateTail
public import LastCycles.PoissonMoments

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

open Filter Topology

variable {d l : ℕ} {R : Profile (Fin l)}

lemma catalan_local (hd : 2 ≤ d) (hl : 3 ≤ l) (hr : flow d R) :
    Tendsto (fun x : ℝ => x^l * deriv (cycleRate l R) x) atTop
      (𝓝 (((d:ℝ)-1)^l * catalan (l-1) / 2)) := by
  have hs : #(perimeter l) = Fintype.card (Fin l) :=
    (perimeter_size l).trans (Fintype.card_fin l).symm
  have ht := jump_limit (a:=catalan (l-1)) hd hr hs (full_perimeter l)
    (minimal_perimeter l) (by
      intro e he
      convert opened_forest hl he using 2)
  rw [perimeter_size] at ht
  have hh := ht.div_const (((2:ℕ)*l:ℕ):ℝ)
  have he : ((d:ℝ)-1)^l * ((l:ℝ)*catalan (l-1)) / (((2:ℕ)*l:ℕ):ℝ) =
      ((d:ℝ)-1)^l * catalan (l-1) / 2 := by
    push_cast
    have : 0 < l := by omega
    field_simp
  rw [he] at hh
  apply hh.congr' (.of_forall ?_)
  intro x
  unfold cycleRate
  rw [deriv_div_const,mul_div_assoc]

lemma catalan_area (hd : 2 ≤ d) (hl : 3 ≤ l) (hr : flow d R) :
    Tendsto (fun x : ℝ => x^(l-1) * (intensity d l - cycleRate l R x)) atTop
      (𝓝 (((d:ℝ)-1)^l * catalan (l-1) / (2*((l:ℝ)-1)))) := by
  have hd' : ∀ᶠ x in atTop, DifferentiableAt ℝ (cycleRate l R) x := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    exact ((zero_charge_diff hr (perimeter l) hx).div_const _).differentiableAt
  have ht := tail_integrated (show 0 < l-1 by omega) (intensity_limit hd hl R hr) hd'
    (c:=((d:ℝ)-1)^l * catalan (l-1) / 2)
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ l)]; exact catalan_local hd hl hr)
  rw [div_div,Nat.cast_sub (by omega : 1 ≤ l),Nat.cast_one] at ht
  exact ht

/-- Catalan limits for the fixed-exposure profile derivative and integrated tail. See `thm:catalan`. -/
theorem catalanTail (d l : ℕ) (hd : 2 ≤ d) (hl : 3 ≤ l) :
    ∃ μ : ℝ, 0 < μ ∧
      Filter.Tendsto (finalMoment d l 1) Filter.atTop (nhds μ) ∧
      Filter.Tendsto (regularMoment d l 1) (evenOrders d) (nhds μ) ∧
      ∀ R : Profile (Fin l), flow d R →
        (∀ x : ℝ, 0 ≤ x → Filter.Tendsto (fun n => earlyMoment d l 1 n x)
          Filter.atTop (nhds (cycleRate l R x))) ∧
        Filter.Tendsto (fun x : ℝ => x^l * deriv (cycleRate l R) x) Filter.atTop
          (nhds (((d:ℝ)-1)^l * catalan (l-1) / 2)) ∧
        Filter.Tendsto (fun x : ℝ => x^(l-1) * (μ - cycleRate l R x)) Filter.atTop
          (nhds (((d:ℝ)-1)^l * catalan (l-1) / (2*((l:ℝ)-1)))) := by
  have hp : validList [l] := by simpa [validList] using hl
  have hm : Tendsto (finalMoment d l 1) atTop (𝓝 (intensity d l)) := by
    have hh := mixed_limit hd hp
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at hh
    refine hh.congr' (.of_forall fun n => ?_)
    simp [mixed,factorialProduct,finalMoment]
  have hr := (conditionedMoments d l 1 hd hl).add (hm.mono_left (evenOrders_le d))
  simp only [sub_add_cancel,zero_add] at hr
  refine ⟨intensity d l,intensity_pos hd hl,hm,hr,fun R hR =>
    ⟨?_,catalan_local hd hl hR,catalan_area hd hl hR⟩⟩
  intro x hx
  have hh := cycle_limit hd hl hx
  rw [rateAt,cycleRate,(profile_flow (by omega : 1 ≤ d)).unique hR _ _ hx] at hh
  exact hh

end LastCycles
