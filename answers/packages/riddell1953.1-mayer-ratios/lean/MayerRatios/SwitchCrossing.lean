module

public import MayerRatios.SwitchFlow

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier

variable {y b : ℝ} {w : ℂ}

lemma admissible.sub {t : ℝ} (hb : admissible y b) (ht : 0 ≤ t) (htb : t ≤ b) :
    admissible y t := by
  refine ⟨ht,?_⟩
  rcases le_total 0 (c y) with h|h
  · exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by positivity) h)
  exact hb.2.trans_le (add_le_add le_rfl
    (mul_le_mul_of_nonpos_right (by linarith) h))

def good (y b : ℝ) : Set ℝ := {r | 0 ≤ r ∧ r ≤ b ∧ ahead y r}

lemma above (hy : 0 < y) (hp : y < Real.pi) (hb : admissible y b)
    (hs : (good y b).Nonempty) : ahead y b := by
  let t := sSup (good y b)
  have hm : BddAbove (good y b) := ⟨b,fun _ h => h.2.1⟩
  have h₁ : 0 ≤ t := hs.elim fun _ hr => hr.1.trans (le_csSup hm hr)
  have h₂ : t ≤ b := csSup_le hs (fun _ hr => hr.2.1)
  have ht := hb.sub h₁ h₂
  have he : ahead y t := by
    by_contra hn
    obtain ⟨x,hx,h⟩ := ((mem_closure_iff_frequently.mp (csSup_mem_closure hs hm)).and_eventually
      (backwardClosed hy hp ht hn)).exists
    exact (h hx.2.2).2.not_ge (le_csSup hm hx)
  rcases h₂.eq_or_lt with h|h
  · exact h ▸ he
  have h₃ : ∀ᶠ x in 𝓝[>] t, ahead y x ∧ x < b :=
    ((forwardOpen hy hp ht he).and (eventually_lt_nhds h)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,⟨hr,hb⟩,ht'⟩ := (h₃.and self_mem_nhdsWithin).exists
  exact (not_lt_of_ge (le_csSup hm (show r ∈ good y b from
    ⟨h₁.trans (le_of_lt ht'),hb.le,hr⟩)) ht').elim

/-- A competing root exists exactly after a crossing. -/
theorem crossing (hy : 0 < y) (hp : y < Real.pi) (hb : admissible y b) :
    ahead y b ↔ ∃ r, enters y r ∧ r < b := by
  constructor
  · intro h
    let t := sInf (good y b)
    have hg : b ∈ good y b := ⟨hb.1,le_rfl,h⟩
    have hs : (good y b).Nonempty := ⟨b,hg⟩
    have hm : BddBelow (good y b) := ⟨0,fun _ h => h.1⟩
    have h₁ : 0 ≤ t := le_csInf hs fun _ hr => hr.1
    have h₂ : t ≤ b := csInf_le hm hg
    have ht := hb.sub h₁ h₂
    have hn : ¬ ahead y t := by
      intro he
      have h₃ : 0 < t := h₁.lt_of_ne fun h₀ => initial hy hp (h₀.symm ▸ he)
      have h₄ : ∀ᶠ x in 𝓝[<] t, ahead y x ∧ 0 < x :=
        ((forwardOpen hy hp ht he).and (eventually_gt_nhds h₃)).filter_mono nhdsWithin_le_nhds
      obtain ⟨r,⟨hr,hb⟩,ht'⟩ := (h₄.and self_mem_nhdsWithin).exists
      exact not_lt_of_ge (csInf_le hm (show r ∈ good y b from
        ⟨hb.le,(le_of_lt ht').trans h₂,hr⟩)) ht'
    obtain ⟨r,hr,h'⟩ := ((mem_closure_iff_frequently.mp (csInf_mem_closure hs hm)).and_eventually
      (backwardClosed hy hp ht hn)).exists
    exact ⟨t,(h' hr.2.2).1,(h' hr.2.2).2.trans_le hr.2.1⟩
  rintro ⟨r,he,hr⟩
  have hu : ∀ᶠ t in 𝓝[>] r, t < b := (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,ht',ht''⟩ := ((atCrossing hy hp he).and (hu.and self_mem_nhdsWithin)).exists
  exact above hy hp hb ⟨t,(he.2.1.trans ht'').le,ht'.le,ht⟩

end
end MayerRatios.Switch
