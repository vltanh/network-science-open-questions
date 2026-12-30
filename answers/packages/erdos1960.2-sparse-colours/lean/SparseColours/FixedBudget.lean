module

public import SparseColours.FixedCompare
public import SparseColours.FixedCount
public import SparseColours.FixedScale
public import SparseColours.FixedCore

/-! Fixed error budgets and the polynomial from minimum-excess graphs. -/

@[expose] public section
open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Fixed
open Occ

private lemma minimum (q : ℕ) [NeZero q] (hq : 3 ≤ q) (u : ℕ) (hu : 1 ≤ u) :
    IsLeast (excesses q u) (leastExcess q u) := by
  obtain ⟨n,m,ω,hx⟩ := some_graph hq hu
  obtain ⟨a,k,hk,w,hw⟩ := extract_witness hq hu ω hx
  exact isLeast_csInf ⟨a,in_excesses (count_words q u) hk w hw⟩

theorem fixed_budget : FixedBudget where
  minimum := minimum
  positive q _ hq u hu _ hd := coefficient_pos _ _ _ (minimum q hq u hu).1 hd
  asymptotic q _ hq u hu := by
    let a := leastExcess q u
    obtain ⟨B,hB,hb⟩ := large_marks q a
    obtain ⟨C,hC,hc⟩ := approximation q u a
    refine ⟨B+C,by positivity,?_⟩
    filter_upwards [hc,eventually_ge_atTop 4,eventually_ge_atTop (2*a)] with n hs hn ha
    intro m hm
    have hL : m ≤ n.choose 2 := by
      have := many_edges (Γ:=1) (n:=n) (by omega)
      omega
    have h (ω : Fresh (Fin n) m) :=
      deterministic (a:=a) hq hu
        (fun _ _ w => bound_excess (count_words q u) hq w) ω
    have hi := compare_failure hL h (copies_mean q u a ha hL)
    have hn' : 0 ≤ avg (fun ω : Fresh (Fin n) m => exceptional q u a (edgeBag ω)) :=
      avg_nonneg (fun _ => by unfold exceptional; split <;> norm_num)
    exact normalize (by omega) hC hn' (hi.trans (hb hn hm)) (hs m hm)

end SparseColours.Fixed
