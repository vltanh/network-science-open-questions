module

public import MayerRatios.GapDeriv
public import MayerRatios.GapHankel
public import MayerRatios.GapBounds
public import MayerRatios.RodGram

@[expose] public section

namespace MayerRatios.Jacobi

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

abbrev ShellRange := Set.Icc (4:ℝ) 6

def jet (b : ShellRange) (n : ℕ) := (n.factorial : ℝ) * moment (shell b) n

lemma continuous_shell
    (hp : ∀ b : ShellRange, ∀ t : ℝ, let P := physicalPressure (shell b) t
      P = Real.exp t * (Real.exp (-3*P) + Real.exp (-6*P) - Real.exp (-b.val*P)))
    (n : ℕ) : Continuous (fun b : ShellRange => moment (shell b) n) := by
  have h (b : ShellRange) := gap_derivatives b (gas_shell _) (hp b)
  dsimp only at h
  choose D h₀ hd hu using h
  have hall (i : ℕ) : Continuous (fun b => jet b i) ∧
      ∀ r : ShellRange → ℝ, Continuous r → Continuous (fun b => D b (r b) i) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      suffices hg : ∀ r : ShellRange → ℝ, Continuous r → Continuous (fun b => D b (r b) i) by
        refine ⟨?_,hg⟩
        unfold jet
        simp_rw [hu]
        exact continuous_const.mul (((hg (fun _ => 3) continuous_const).add
          (hg (fun _ => 6) continuous_const)).sub (hg (fun b => b.val) continuous_subtypeVal))
      intro r hr
      cases i with
      | zero => simp only [h₀]; exact continuous_const
      | succ i =>
        simp_rw [hd]
        refine hr.mul (continuous_finsetSum _ fun j hj => ?_)
        have hj' := mem_range.mp hj
        exact (continuous_const.mul (ih j hj').1).mul ((ih (i-j) (by omega)).2 r hr)
  have he : (fun b : ShellRange => moment (shell b) n) =
      fun b : ShellRange => jet b n / n.factorial := by
    funext b
    unfold jet
    field_simp
  rw [he]
  exact (hall n).1.div_const _

lemma endpoint_pos : allSquares (moment (shell 6)) := by
  have he : shell 6 = (fun x : Space 1 => if |x 0| < 3 then (1:ℝ) else 0) := by
    ext x
    have hc : ¬(6 ≤ |x 0| ∧ |x 0| < 6) := fun a => a.2.not_ge a.1
    simp only [shell,hc,or_false]
  obtain ⟨hf,hm,hr,_⟩ := hardRods (a := 3) (by norm_num)
  rw [he]
  let f := fun x : Space 1 => if |x 0| < 3 then (1:ℝ) else 0
  have h : moment f = fun n : ℕ => (3:ℝ)^n * (n+1:ℝ)^n / n.factorial := by
    funext n
    rw [moment,graphMayer_eq_mayer hf,mayer,hm,hr]
    field_simp
    rw [← mul_pow,← mul_pow]
    norm_num
  rw [h]
  exact rod_hankel

end
end MayerRatios.Jacobi
