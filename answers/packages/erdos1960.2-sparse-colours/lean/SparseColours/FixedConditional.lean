module

public import SparseColours.FixedClique
public import SparseColours.FixedPowerBounds
public import SparseColours.FixedBudget

/-! Conversion of the joint exception estimate to conditional probability. -/

@[expose] public section
open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Fixed

open Occ

private lemma ratio {n a : ℕ} {p b c C : ℝ} (hn : 0 < n) (hc : 0 < c) (hC : 0 < C)
    (hp : c/(n:ℝ)^a ≤ p) (hb : b ≤ C/(n:ℝ)^(a+1)) :
    0 < p ∧ b/p ≤ C/c/n := by
  have hp' := lt_of_lt_of_le (by positivity) hp
  refine ⟨hp',(div_le_iff₀ hp').mpr (hb.trans ?_)⟩
  calc
    _ = C/c/n * (c/(n:ℝ)^a) := by rw [pow_succ]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

theorem conditional
    (hp : ∀ (q : ℕ) [NeZero q], 3 ≤ q → leastExcess q 1 = paletteExcess q)
    (ht : ∀ u : ℕ, 1 ≤ u → leastExcess 3 u = 2*u)
    (q : ℕ) [NeZero q] (hq : 3 ≤ q) (u : ℕ) (hu : 1 ≤ u) {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, d*n ≤ m → 8*m ≤ n →
      let P := failureProb (Fin n) q (u-1) m
      let bad := avg (fun ω : Fresh (Fin n) m =>
        if u ≤ opt q (edgeBag ω) ∧ ¬ typicalCore q u (edgeBag ω) then (1:ℝ) else 0)
      0 < P ∧ bad / P ≤ C/n := by
  obtain ⟨c,_,hc,_,h⟩ := power_bounds fixed_budget q hq u hu hd
  obtain ⟨C,hC,he⟩ := fixed_budget.asymptotic q hq u hu
  refine ⟨C/c,by positivity,?_⟩
  filter_upwards [h,he,eventually_ge_atTop 1] with n hn he' hn'
  intro m hl hm
  apply ratio hn' hc hC (hn m hl hm).1
  refine le_trans (avg_le ?_) (he' m hm).2
  intro ω
  have hs : ((edgeBag ω).map key).Nodup := by
    have hh := (last_distinct ω.val).mpr ω.property
    simpa [last_list,edgeBag] using hh
  unfold exceptional
  split
  · next hh =>
    have hx : coreExcess q (edgeBag ω) ≠ leastExcess q u :=
      fun h₀ => hh.2 ⟨h₀,fun h₁ => classify hp ht q hq u hu h₁ _ hs hh.1 h₀⟩
    rw [ite_eq_left ⟨hh.1,hx⟩]
  · split <;> norm_num

end SparseColours.Fixed
