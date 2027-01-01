module

public import CliqueSubdivisions.ArrivalClock
public import CliqueSubdivisions.J1Base

@[expose] public section

namespace CliqueSubdivisions.Arrival

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

variable {r n : ℕ}

/-- Degree counts at every point of the rescaled clock. -/
def graphPath (D : Fin r → ℕ) (π : Ordering n) (t : ℝ) (a : Fin r) :=
  supply (host (reveal π (clockStep n (D a) t))) (D a)

theorem graph_regular (D : Fin r → ℕ) (π : Ordering n) : RegularCount (graphPath D π) := by
  have hm (a : Fin r) : Monotone (clockStep n (D a)) := by
    intro u v huv
    have hw : 0 ≤ width n (D a) := by unfold width; positivity
    exact Nat.floor_mono (div_le_div_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right huv hw)) (by norm_num))
  refine ⟨fun u v huv a => supply_mono (host_mono (reveal_mono π (hm a huv))) _,?_⟩
  intro t
  have he : ∀ᶠ u in 𝓝 t, ∀ a, clockStep n (D a) u ≤ clockStep n (D a) t := by
    apply eventually_all.mpr
    intro a
    let w (s : ℝ) := ((n:ℝ) + s * width n (D a)) / 2
    have hc : Continuous w := by unfold w; fun_prop
    filter_upwards [(hc.tendsto t) (Iio_mem_nhds (Nat.lt_floor_add_one (w t)))] with u hu
    exact Nat.le_of_lt_succ ((Nat.floor_lt' (Nat.succ_ne_zero _)).mpr
      (by rw [Nat.cast_succ]; exact hu))
  obtain ⟨l,s,⟨hlt,hts⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
  refine ⟨s,hts,fun u hu => ?_⟩
  funext a
  have h : clockStep n (D a) u = clockStep n (D a) t :=
    le_antisymm (hs ⟨hlt.trans_le hu.1,hu.2⟩ a) (hm a hu.1)
  rw [graphPath,graphPath,h]

end

end CliqueSubdivisions.Arrival
