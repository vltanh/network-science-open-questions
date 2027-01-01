module

public import ReceiverTest.CubicMoments

@[expose] public section

namespace ReceiverTest.Cubic

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

noncomputable section

variable {E S : Type} [Fintype E] [Fintype S]

/-- A weighted projection with a mean-zero row on each state block. -/
structure Design (E S : Type) [Fintype E] [Fintype S] extends Law E S where
  H : E × S → E × S → ℝ
  a : ℝ
  symm : ∀ i j, H i j = H j i
  centered : ∀ i e, ∑ s, p e s * H i (e,s) = 0
  reproduces : ∀ i k, (∑ j : E × S, p j.1 j.2 * H i j * H k j) = H i k
  pos : 0 < a
  small : a ≤ 1
  bound : ∀ i j, |H i j| ≤ a

namespace Design

variable (D : Design E S)

def w (i : E × S) : ℝ := D.p i.1 i.2
def v (i : E × S) : ℝ := D.H i i
def trace : ℝ := avg D.w D.v
def proj (f : E × S → ℝ) (j : E × S) : ℝ := avg D.w (fun i => f i * D.H i j)
def row (i : E × S) (e : E) (s : S) : ℝ := D.H i (e,s)
def q (e : E) (i : E × S) : ℝ := avg (D.p e) (fun s => D.H i (e,s)^2)

lemma w_nonneg (i) : 0 ≤ D.w i := D.nonneg _ _

lemma blocks (g : E × S → ℝ) :
    avg D.w g = ∑ e, avg (D.p e) (fun s => g (e,s)) := by
  rw [avg,Fintype.sum_prod_type]
  rfl

lemma one_block (e : E) {g : E × S → ℝ} (hg : ∀ j, 0 ≤ g j) :
    avg (D.p e) (fun s => g (e,s)) ≤ avg D.w g := by
  rw [D.blocks]
  exact single_le_sum (fun i _ => avg_nonneg (D.nonneg i) fun s => hg (i,s)) (mem_univ _)

lemma row_norm (i : E × S) : avg D.w (fun j => D.H i j ^ 2) = D.v i := by
  simp only [avg,pow_two,← mul_assoc,w,v,D.reproduces]

lemma column_norm (j : E × S) : avg D.w (fun i => D.H i j ^ 2) = D.v j := by
  rw [← D.row_norm]
  exact avg_congr (fun i => congrArg (· ^ 2) (D.symm i j))

lemma v_nonneg (i) : 0 ≤ D.v i := by
  rw [← D.row_norm]
  exact avg_nonneg D.w_nonneg (fun _ => sq_nonneg _)

lemma v_upper (i) : D.v i ≤ D.a := (le_abs_self _).trans (D.bound i i)

lemma trace_nonneg : 0 ≤ D.trace := avg_nonneg D.w_nonneg D.v_nonneg

lemma q_nonneg (e i) : 0 ≤ D.q e i :=
  avg_nonneg (D.nonneg e) (fun _ => sq_nonneg _)

lemma q_upper (e i) : D.q e i ≤ D.a^2 := by
  rw [← avg_const (D.total e) (D.a^2)]
  exact avg_mono (D.nonneg e) (fun s => by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (D.bound i (e,s)) 2)

lemma q_sum (i) : (∑ e, D.q e i) = D.v i := by
  rw [← D.row_norm,D.blocks]
  rfl

lemma row_dot (i k : E × S) :
    avg D.w (fun j => D.H i j * D.H k j) = D.H i k := by
  simp only [avg,← mul_assoc,w,D.reproduces]

lemma projected_row (f : E × S → ℝ) (i : E × S) :
    avg D.w (fun j => D.H i j * D.proj f j) = D.proj f i := by
  calc
    _ = avg D.w (fun j => avg D.w (fun k => f k * (D.H i j * D.H k j))) := by
      apply avg_congr
      intro j
      rw [proj,← avg_left]
      exact avg_congr fun k => mul_left_comm _ _ _
    _ = avg D.w (fun k => avg D.w (fun j => f k * (D.H i j * D.H k j))) := avg_comm _ _ _
    _ = D.proj f i := by
      apply avg_congr
      intro k
      rw [avg_left,D.row_dot,D.symm i k]

lemma projection_pair (f : E × S → ℝ) :
    avg D.w (fun j => D.proj f j ^ 2) = avg D.w (fun i => f i * D.proj f i) := by
  calc
    _ = avg D.w (fun j => avg D.w (fun i => f i * (D.H i j * D.proj f j))) := by
      apply avg_congr
      intro j
      simp only [← mul_assoc,avg_right,← pow_two,proj]
    _ = avg D.w (fun i => avg D.w (fun j => f i * (D.H i j * D.proj f j))) := avg_comm _ _ _
    _ = _ := by simp only [avg_left,D.projected_row]

lemma projection_bound (f : E × S → ℝ) :
    avg D.w (fun j => D.proj f j ^ 2) ≤ avg D.w (fun i => f i ^ 2) := by
  have h : avg D.w (fun i => 2 * (f i * D.proj f i)) ≤
      avg D.w (fun i => f i ^ 2 + D.proj f i ^ 2) :=
    avg_mono D.w_nonneg fun i => by nlinarith [sq_nonneg (f i - D.proj f i)]
  rw [avg_left,avg_add,← D.projection_pair] at h
  linarith

end Design

end

end ReceiverTest.Cubic
