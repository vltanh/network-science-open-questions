module

public import CliqueSubdivisions.BareAdjacentLaw
public import CliqueSubdivisions.ForestFull

@[expose] public section

namespace CliqueSubdivisions.Bare

open Finset Filter Topology
open scoped Classical BigOperators

/-- The maximum clique subdivision order is asymptotically a cutoff plus a Bernoulli variable. -/
theorem adjacent (z : ℕ → ℝ) (w : ∀ n, EdgeSet n → ℝ)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop)
    (hw : ∀ᶠ n in atTop, AtParameter n (z n) (w n)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ a : ℕ,
      IsLeast {d : ℕ | 4 ≤ d ∧ Λ n (z n) d / (d+1:ℕ) ≤ (Real.sqrt (z n))⁻¹} a ∧
      ∀ E : ℕ → Prop, |prob (w n) (fun S => E (tcl S)) -
        (let p := tail (Λ n (z n) a) (a+1)
         (if E a then 1-p else 0) + (if E (a+1) then p else 0))| ≤ ε := by
  intro ε hε
  have he : 0 < ε/5 := by positivity
  have hr := hs.sqrt
  rw [Real.sqrt_zero] at hr
  have hu := uniform_tcl z w hz hs hg hw (profiles z w hz hs hg hw)
  filter_upwards [hz,hs.eventually_le_const zero_lt_one,hw,band_eventually hz hs hg,
    hu _ he,hr.eventually_le_const he,
    (poisson_three z hz hs hg).eventually_const_le (sub_lt_self 1 he)]
    with n h₀ h₁ hp hb ht hr h₃
  obtain ⟨a,ha⟩ := adjacent_exists n h₀ h₁
  refine ⟨a,ha,?_⟩
  intro E
  have h := hp.law hb
  have hd : 4 ≤ a := ha.1.1
  have hl : 1-tail (Λ n (z n) (a-1)) a ≤ ε/5 := by
    rcases hd.eq_or_lt with rfl|hd'
    · exact sub_le_comm.mp h₃
    exact (adjacent_left h₀ hd' ha).trans hr
  have hh := (adjacent_right h₀ ha.1.2).trans hr
  have hlow := ht (a-1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hlow
  have hhigh := ht (a+1) (by omega)
  have hmid := ht a (by omega)
  refine (adjacent_event h.nonneg h.total tcl a (tail (Λ n (z n) a) (a+1)) E).trans ?_
  linarith only [hl,hh,(abs_sub_lt_iff.mp hlow).2,(abs_sub_lt_iff.mp hhigh).1,hmid]

end CliqueSubdivisions.Bare
