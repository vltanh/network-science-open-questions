module

public import FactorObstructions.Blend
public import FactorObstructions.Rounding

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

variable {d B k : ℝ} {h : ℕ} {y : E → ℝ} {A : Finset E}

omit [Fintype V] in
lemma Relax.zero (G : Graph V E) (h : ℕ) : G.Relax 1 h (fun _ => 0) := by
  refine ⟨fun _ => le_rfl,fun _ => zero_le_one,fun _ => by simp,?_⟩
  intro S _ A ha ho
  simp only [blossom,sub_zero,sum_ite_mem,inter_eq_right.mpr ha,sum_const,nsmul_eq_mul,
    mul_one]
  rw [Nat.odd_iff] at ho
  exact_mod_cast (show 1 ≤ A.card by omega)

/-- A maximum packing can be compared with every feasible point of
the truncated relaxation, with arbitrary real edge costs. -/
theorem interpolation (gl : G.Loopless) (hg : G.Bridgeless) (hd : G.DegreeCap d)
    (p : Params d B k h) (w : E → ℝ) :
    ∃ M, G.Packing M ∧ ∀ y, G.Relax B h y →
      2 * B * (∑ e, w e) + k * weight w y ≤ (d * B + k) * ∑ e ∈ M, w e := by
  obtain ⟨M,hm,hb⟩ := packing_max gl w
  refine ⟨M,hm,fun y hy => ?_⟩
  rw [← blend_weight p.den]
  exact mul_le_mul_of_nonneg_left (hb _ (hy.blended p hg hd)) p.den.le

theorem baseline (gl : G.Loopless) (hg : G.Bridgeless) (hd : G.DegreeCap d)
    (h₄ : 4 ≤ d) (w : E → ℝ) :
    ∃ M, G.Packing M ∧ 2 * (∑ e, w e) ≤ d * ∑ e ∈ M, w e := by
  have p : Params d 1 0 3 := ⟨h₄,le_rfl,le_rfl,by norm_num,by linarith⟩
  obtain ⟨M,hm,hb⟩ := interpolation gl hg hd p w
  exact ⟨M,hm,by simpa using hb _ (Relax.zero G 3)⟩

omit [Fintype V] in
lemma Packing.relax (m : G.Packing M) (gl : G.Loopless) (h : ℕ) : G.Relax 1 h (mark M) := by
  have f := m.feasible gl
  exact ⟨f.nonneg,f.bound,f.degree,fun S _ => f.valid S⟩

def BaselineOptimal (G : Graph V E) (d : ℝ) (w : E → ℝ) : Prop :=
  ∀ M, G.Packing M → d * (∑ e ∈ M, w e) ≤ 2 * ∑ e, w e

theorem rigidity (gl : G.Loopless) (hg : G.Bridgeless) (hd : G.DegreeCap d)
    (h₄ : 4 ≤ d) (w : E → ℝ) :
    G.BaselineOptimal d w ↔ ∀ y, G.Relax 1 3 y → d * weight w y ≤ 2 * ∑ e, w e := by
  constructor
  · intro hb y hy
    have p : Params d 1 2 3 := ⟨h₄,le_rfl,by norm_num,by norm_num,by linarith⟩
    obtain ⟨M,hm,hu⟩ := interpolation gl hg hd p w
    have hh := mul_le_mul_of_nonneg_left (hb M hm) (show 0 ≤ d + 2 by linarith)
    have ht := mul_le_mul_of_nonneg_left (hu y hy) (show 0 ≤ d by linarith)
    linarith
  intro hb M hm
  simpa [mark_weight] using hb _ (hm.relax gl 3)

end FactorObstructions.Graph
