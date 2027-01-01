module

public import CliqueSubdivisions.J1Sync

@[expose] public section

namespace CliqueSubdivisions.Arrival

open Finset TimeChange
open scoped BigOperators

/-- Match the jump times detected by a common grid with unit total increments. -/
theorem match_grid {r k : ℕ} {T ε : ℝ} {x y : ℝ → Fin r → ℕ} (t : Fin (k+1) → ℝ)
    (ht : StrictMono t) (h₀ : 0 < t 0) (hT : t (Fin.last k) = T) (hε : t 0 ≤ ε)
    (hm : ∀ i : Fin k, t i.succ - t i.castSucc ≤ ε)
    (hx : RegularCount x) (hy : RegularCount y)
    (he : ∀ i, x (t i) = y (t i)) (hz : y (t 0) = 0)
    (hf : ∃ j, t j < T ∧ y (t j) = y T)
    (hj : ∀ i : Fin k, (∑ a, y (t i.succ) a) ≤ (∑ a, y (t i.castSucc) a) + 1) :
    Matches T ε x y := by
  have hxj : ∀ i : Fin k, (∑ a, x (t i.succ) a) ≤ (∑ a, x (t i.castSucc) a) + 1 := by
    intro i
    rw [he,he]
    exact hj i
  have hxf : ∃ j, t j < T ∧ x (t j) = x T := by
    obtain ⟨j,hj,hh⟩ := hf
    exact ⟨j,hj,(he j).trans (hh.trans (by rw [← hT,he]))⟩
  obtain ⟨p,hp⟩ := knots hx ht hxj
  obtain ⟨q,hq⟩ := knots hy ht hj
  have hε' := h₀.le.trans hε
  obtain ⟨φ,hl,hv,hb⟩ := interpolate (Fin.strictMono_iff_lt_succ.mpr hp.strict)
    (Fin.strictMono_iff_lt_succ.mpr hq.strict) (hp.start.trans hq.start.symm)
    hε' (hp.close hq hε' hm)
  have hpT := hp.terminal hx ht hT hxf
  have hqT := hq.terminal hy ht hT hf
  refine ⟨φ,hl 0 (h₀.le.trans_eq hp.start.symm),?_,?_⟩
  · exact (congrArg φ hpT.symm).trans ((hv _).trans hqT)
  intro u hu
  have h₁ := hu.2.trans_eq hpT.symm
  exact ⟨hb u h₁,synchronized hx hy hp hq he hz hv _ _ h₁⟩

end CliqueSubdivisions.Arrival
