module

public import PercolationEndpoint.Cycles

@[expose] public section

open Relation

namespace PercolationEndpoint

/-- Replacements use bonds bearing a low mark, which cannot themselves be erased. -/
theorem reachability {V E : Type*}
    (arc : E → V → V → Prop) (U H : E → Prop)
    (Z : E → Finset E) (eligible : E → Prop)
    (alt : ∀ e, eligible e → ∀ x y, arc e x y →
      ReflTransGen (steps arc (fun f ↦ f ∈ Z e)) x y) (x y : V) :
    ReflTransGen (steps arc (kept U H Z eligible)) x y ↔
      ReflTransGen (steps arc U) x y := by
  constructor
  · have inc : steps arc (kept U H Z eligible) ≤ steps arc U :=
      fun _ _ ⟨e, he, h⟩ ↦ ⟨e, he.1, h⟩
    exact ReflTransGen.mono inc x y
  · intro path
    induction path with
    | refl => exact .refl
    | @tail v w _ hw ih =>
      obtain ⟨e, he, harc⟩ := hw
      by_cases h : kept U H Z eligible e
      · exact ih.tail ⟨e,h,harc⟩
      have herase : eligible e ∧ H e ∧ ∀ f ∈ Z e, U f ∧ ¬ H f := by
        by_contra hg
        exact h ⟨he,hg⟩
      apply ih.trans
      have inc : steps arc (fun f ↦ f ∈ Z e) ≤ steps arc (kept U H Z eligible) := by
        rintro a b ⟨f, hf, step⟩
        obtain ⟨hU,hH⟩ := herase.2.2 f hf
        exact ⟨f, ⟨hU, fun hdel ↦ hH hdel.2.1⟩, step⟩
      exact ReflTransGen.mono inc v w (alt e herase.1 v w harc)

theorem bridge_series {r f g u v : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (h : f = u + r*v) (h' : g = v + r*u) :
    u = (f-r*g)/(1-r^2) := by
  have hx : 0 < 1-r^2 := sub_pos.mpr (pow_lt_one₀ hr.1 hr.2 (by decide))
  rw [eq_div_iff hx.ne', h, h']
  ring

end PercolationEndpoint
